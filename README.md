# Reconstructing words from subsequences with fixed letter counts

[Read the paper](Weave.pdf) · [Text proof](Proof.md) · [Lean source](Weave.lean) · [Clean check](Lean-check.txt) · [Exact tests](counts.txt)

How much can you delete from a string and still recover it from the **set** of possible outcomes? Assume the original number of copies of each letter is known. Select an exact quota of each letter, always keeping their order. Record each outcome once.

**Keeping a strict majority of every letter suffices.** For a binary word with $k$ copies of each letter, keeping $\lfloor k/2\rfloor+1$ of each is optimal. This proves [Conjecture 24 of Day, Fleischmann, Manea and Nowotka, Section 5](https://arxiv.org/pdf/1904.09125#page=23). Their Proposition 25 treats a restricted class. The [conference paper](https://doi.org/10.1007/978-3-030-24886-4_20) appeared in DLT 2019.

For example, take `baabba` and `ababab`. Keep two copies of each letter. Both strings give `aabb`, `abba`, `baab` and `baba`. Only the second gives `abab`. If we kept just one of each letter they would both give the same set.

## Exact binary threshold

For $k,h\ge1$ original copies and $0\le m\le k$, $0\le n\le h$ retained copies, all originals are reconstructible if and only if **at least one row** applies.

| Retained copies of the first letter | Retained copies of the second letter |
|---|---|
| $2m>k$ | $2n>h$ |
| $2m\ge k$ | $n=h$ |
| $m=k$ | $2n\ge h$ |

The proof compares which indexed occurrences come first. A disagreement forces opposite answers at the same table entry after the roles of the letters and the two words are both exchanged. The proof uses only tests with at most four constant-letter runs.

## What Lean verifies

| Theorem | Scope |
|---|---|
| `Weave.day24` | Conjecture 24, with every original and test word an actual `List Bool` and subsequence membership given by `List.Sublist` |
| `Weave.recover` | Two strict majorities, including unequal multiplicities |
| `Weave.exact_threshold` | The full binary criterion above in both directions, including zero quotas |
| `Weave.obstruction` | Explicit collisions below the threshold |
| `Weave.many_letters` | Pairwise sufficiency over any alphabet with decidable equality |

`Weave.sub_to_minor` and `Weave.minor_to_sub` prove both directions of the correspondence between literal deletions and table selection. `Weave.fill` proves that any partial choice can be extended to the specified quotas. There is no bound on the word lengths. In the arbitrary-alphabet theorem, the pair condition quantifies over every distinct pair of symbols of the type. One may restrict the alphabet to the symbols present. A word with only one symbol is already specified by its counts.

The additional necessity argument for larger alphabets, the short-test corollary and the one-outcome difference family in Section 4 of the paper are written arguments. The Python checks are independent finite tests. They are separate from the Lean proofs.

## Reproduce

Lean **4.24.0**, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. The project depends only on Lean's built-in Init library. No mathlib download is needed. With the pinned toolchain and Python 3.10 or later, run

```sh
lean -j1 -M 1500 -o Weave.olean Weave.lean
python3 -B check.py > recount.txt
diff -u counts.txt recount.txt
shasum -a 256 -c SHA256SUMS
```

The source ends with declaration inspections and 55 axiom reports. Only subsets of `propext`, `Classical.choice` and `Quot.sound` are allowed. The checked build used the stock release executable. The paper builds with two passes of `pdflatex -no-shell-escape Weave.tex`.

@Fierthraix · [MIT](LICENSE). OpenAI Codex developed the proof, Lean formalization, tests and exposition. No independent human peer review. Priority remains unverified.
