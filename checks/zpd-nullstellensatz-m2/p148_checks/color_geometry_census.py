#!/usr/bin/env python3
"""Independent exact census for the P148 tripartite color-pattern certificate.

Enumerates all 34,650 words with four entries of each color 0,1,2.  It checks
that precisely the 16 words satisfying the candidate geometric hypotheses have
complementary zero-color gaps [1,2,2,2,1].  This is independent evidence for
the Lean kernel certificate; it is not a premise of that theorem.
"""
from itertools import combinations


def gaps(word, color):
    result, run = [], 0
    for entry in word:
        if entry == color:
            result.append(run)
            run = 0
        else:
            run += 1
    result.append(run)
    return result


def even_gaps(word, color):
    return all(run % 2 == 0 for run in gaps(word, color))


def no_adjacent(word, color):
    return all(not (word[i] == color and word[i + 1] == color)
               for i in range(len(word) - 1))


def geometry(word):
    return (even_gaps(word, 1) and even_gaps(word, 2) and
            (no_adjacent(word, 0) or
             (no_adjacent(word, 1) and no_adjacent(word, 2))))


def main():
    total = 0
    survivors = []
    for zeros in combinations(range(12), 4):
        remaining = [i for i in range(12) if i not in zeros]
        for ones in combinations(remaining, 4):
            total += 1
            word = [2] * 12
            for i in zeros:
                word[i] = 0
            for i in ones:
                word[i] = 1
            if geometry(word):
                survivors.append(word)
                assert gaps(word, 0) == [1, 2, 2, 2, 1], (word, gaps(word, 0))
    assert total == 34650, total
    assert len(survivors) == 16, len(survivors)
    canonical = [int(x) for x in "102102102102"]
    assert canonical in survivors
    print(f"P148 COLOR CENSUS OK: {total} balanced words; "
          f"{len(survivors)} survivors; all gaps [1,2,2,2,1]")
    print("nonvacuity witness: 102102102102")


if __name__ == "__main__":
    main()
