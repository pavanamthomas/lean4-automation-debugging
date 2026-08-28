# Roadmap

Search tactics (`exact?`, `apply?`, `simp?`) stay diagnostic. The next cases should be failures where the diagnostic finds a lemma that is *almost* right — wrong carrier, missing `NeZero`, or a deprecated alias — and the repair is to read the `#check` output, not to leave the search tactic in the proof.

`aesop` and `grind` comparisons are documented but not default closers. A follow-up module would record one or two proofs where automation closes a goal that a human reader still cannot audit, then the structured repair.

Coercion traps between `Nat`, `Int`, and `Real` are not exhausted. Any new case needs the defective attempt in a comment and a compiling repair, not a `sorry`.
