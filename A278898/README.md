# OEIS A278898 (lefttosolve `oeis-a278898`): solved

Statement (platform, `statements/oeis-a278898.lean`): for the x-axis of the two-dimensional Rule 107
(5-cell von Neumann neighbourhood, one ON cell at the origin), Barker's recurrence
a(n) = 101 a(n-2) - 10100 a(n-6) + 10000 a(n-8) for n >= 16 and his generating function.

Proof: `oeis-a278898.lean` (425 lines), accepted by `tools/check.sh` (axioms propext,
Classical.choice, Quot.sound). Branch `oma/oeis-a278898` on adanthar/open-math-agents, one file on
top of lefttosolve2/open-math-agents main.

Key fact: from stage 8 on, with r = t/2 and the background (OFF at even t, ON at odd t) factored out,
* stage 2r: ON cells = box |i|,|j| <= r, i + j even, minus the origin;
* stage 2r+1: OFF cells = box |i|,|j| <= r+1, i + j odd, minus the ring max(|i|,|j|) = r and the
  four neighbours of the origin.
Induction steps by case analysis (omega); stage 8 from a light-cone lemma and kernel-checked tables
of stages 0..8. Axis closed forms by n mod 4 give the recurrence; the g.f. follows with a(0..15).
