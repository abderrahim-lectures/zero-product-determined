// Exact finite certificate for the uniform-target separator route.
// No input files or third-party libraries are used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Mask = array<uint64_t, 4>;

static uint64_t wordKey(const array<uint8_t, 10>& p) {
  uint64_t k = 0;
  for (int i = 0; i < 10; ++i) k |= uint64_t(p[i]) << (4 * i);
  return k;
}

// Canonical runCoverBound and oddGapCount: unforced runs contribute
// floor(length/2) to the cost and length(mod 2) to the odd count.
static pair<int, int> runData(const array<uint8_t, 10>& p, int retained) {
  int cost = __builtin_popcount(unsigned(retained));
  int odd = 0, run = 0;
  for (int x : p) {
    if ((retained >> x) & 1) {
      cost += run / 2;
      odd += run % 2;
      run = 0;
    } else {
      ++run;
    }
  }
  cost += run / 2;
  odd += run % 2;
  return {cost, odd};
}

int main() {
  constexpr int N = 3628800;  // 10!
  constexpr int A = 0b0000001111;       // {0,1,2,3}
  constexpr int T = 0b0101010101;       // {0,2,4,6,8}
  constexpr int TC = 0b1111111111 ^ T;  // complement of T

  // The 210 four-subsets, represented by the unordered edges in their
  // induced subgraphs.  A subset is independent in a word iff the word's
  // adjacency path is disjoint from this edge set.
  uint64_t qmask[210][2];
  int z = 0;
  for (int a = 0; a < 10; ++a)
    for (int b = a + 1; b < 10; ++b)
      for (int c = b + 1; c < 10; ++c)
        for (int d = c + 1; d < 10; ++d) {
          int q[4] = {a, b, c, d};
          uint64_t lo = 0, hi = 0;
          for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j) {
              int e = q[i] * 10 + q[j];
              if (e < 64) lo |= 1ULL << e;
              else hi |= 1ULL << (e - 64);
            }
          qmask[z][0] = lo;
          qmask[z][1] = hi;
          ++z;
        }

  vector<array<uint8_t, 10>> perm(N);
  vector<Mask> independent(N);
  vector<uint8_t> target(N), residual(N);
  vector<int> residualWords;
  unordered_map<uint64_t, int> index;
  index.reserve(N * 1.3);

  array<int, 10> initial;
  iota(initial.begin(), initial.end(), 0);
  int i = 0;
  long long targetCount = 0;
  do {
    array<uint8_t, 10> w;
    for (int j = 0; j < 10; ++j) w[j] = uint8_t(initial[j]);
    perm[i] = w;
    index[wordKey(w)] = i;

    uint64_t elo = 0, ehi = 0;
    for (int j = 0; j < 9; ++j) {
      int a = initial[j], b = initial[j + 1];
      if (a > b) swap(a, b);
      int e = a * 10 + b;
      if (e < 64) elo |= 1ULL << e;
      else ehi |= 1ULL << (e - 64);
    }
    Mask mask{0, 0, 0, 0};
    for (int q = 0; q < 210; ++q) {
      if (!((elo & qmask[q][0]) | (ehi & qmask[q][1])))
        mask[q >> 6] |= 1ULL << (q & 63);
    }
    independent[i] = mask;

    target[i] = uint8_t(runData(w, A) == make_pair(7, 0));
    residual[i] = uint8_t(runData(w, T) == make_pair(7, 1) &&
                          runData(w, TC) == make_pair(7, 1));
    if (target[i]) ++targetCount;
    if (residual[i]) residualWords.push_back(i);
    ++i;
  } while (next_permutation(initial.begin(), initial.end()));

  // Each depth-five cube is a coset under independently reversing the five
  // position pairs (0,1), (2,3), (4,5), (6,7), (8,9).  Enumerate every base,
  // retain a cube exactly when all 32 words are in the target run class, and
  // deduplicate cosets by their sorted support.
  unordered_set<string> seen;
  vector<array<int, 32>> cubes;
  long long validBases = 0;
  for (int base = 0; base < N; ++base) {
    array<int, 32> support;
    bool ok = true;
    for (int bits = 0; bits < 32; ++bits) {
      auto w = perm[base];
      for (int j = 0; j < 5; ++j)
        if ((bits >> j) & 1) swap(w[2 * j], w[2 * j + 1]);
      int k = index.at(wordKey(w));
      if (!target[k]) {
        ok = false;
        break;
      }
      support[bits] = k;
    }
    if (!ok) continue;
    ++validBases;
    sort(support.begin(), support.end());
    string supportKey(reinterpret_cast<char*>(support.data()), sizeof(support));
    if (seen.insert(supportKey).second) cubes.push_back(support);
  }

  // In fact words 10 and 31 of each sorted cube suffice jointly: every
  // residual-pattern word has an independent four-subset in common with at
  // least one of them.  Its complement is a common six-label position cover.
  long long successfulCubes = 0;
  for (const auto& cube : cubes) {
    bool ok = true;
    Mask cover = independent[cube[10]];
    for (int w = 0; w < 4; ++w) cover[w] |= independent[cube[31]][w];
    for (int r : residualWords) {
      bool covered = (cover[0] & independent[r][0]) ||
                     (cover[1] & independent[r][1]) ||
                     (cover[2] & independent[r][2]) ||
                     (cover[3] & independent[r][3]);
      if (!covered) {
        ok = false;
        break;
      }
    }
    if (ok) ++successfulCubes;
  }

  printf("permutations=%d targetWords=%lld residualWords=%zu\n",
         N, targetCount, residualWords.size());
  printf("validBases=%lld uniqueTargetCubes=%zu successfulPairs10_31=%lld\n",
         validBases, cubes.size(), successfulCubes);
  bool ok = index.size() == size_t(N) && targetCount == 604800 &&
            residualWords.size() == 1209600 &&
            validBases == 172800 && cubes.size() == 5400 &&
            successfulCubes == 5400;
  printf("%s\n", ok ? "CUBE SEPARATOR CERTIFICATE OK" : "CERTIFICATE FAILED");
  return ok ? 0 : 1;
}
