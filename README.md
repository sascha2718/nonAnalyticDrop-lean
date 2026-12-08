# Arbitrary dimension drop of self-conformal attractors on the line

Lean 4 formalisation of *Arbitrary dimension drop of self-conformal attractors on the line* by Sascha Troscheit,
[arXiv:2612.09661v1](https://arxiv.org/abs/2612.09661v1). Numbering follows arXiv v1.

## Formalised results

**Theorem 1.2.** Let $\Phi'=\{f_1,\dots,f_N\}$ be an IFS of strict $C^{1+\alpha}$ contractions
on $[0,1]$ with nowhere vanishing derivatives. Suppose that $\Phi'$ satisfies the strong separation
condition and its attractor $K'$ has Hausdorff dimension $s\in(0,1)$. For every $t_0>s$ and
$\varepsilon>0$, there is a finite self-conformal IFS $\Phi\supset\Phi'$ on $[0,1]$ with
attractor $K$ and the following properties.

1. $K'\subset K$ and $\Phi$ has no exact overlaps on $K$.
2. The Hausdorff dimension $t$ of $K$ satisfies $s<t<\min\{s+\varepsilon,1,t_0\}$ and
   $\mathcal{H}^t(K)=0$.
3. The zero of $P_\Phi$ lies in $(t_0,t_0+\varepsilon)$.
4. The added maps are smooth perturbations of a single concatenation of maps of $\Phi'$.

**Corollary 1.3.** Let $0<s<1$, $t_0>s$. For any $\varepsilon>0$ there exists a self-conformal
IFS $\Phi$ of contractions on $[0,1]$ with no exact overlaps such that its attractor $K$ has
dimension $\dim_{\mathrm H} K\in(s, s+\varepsilon)$ and the zero of $P_\Phi$ lies in
$(t_0,t_0+\varepsilon)$. The maps can be taken of any smoothness at least $C^{1+\alpha}$ and up to
$C^\infty$, but not analytic.

**Remark 1.6.** Given $s\in(0,1)$ and $t_0>s$, one can construct a smooth self-conformal IFS
with no exact overlaps whose attractor has Hausdorff dimension exactly $s$ and whose pressure
vanishes at $t_0$.

## Differences from the paper

The Lean statement of Theorem 1.2 makes the Hölder range $0<\alpha\leq 1$ explicit and bounds
both the smooth perturbation and its first derivative by $\varepsilon$ on the whole line.
Corollary 1.3 proves smoothness of every map in the IFS. The paper also describes the constructed
example as non-analytic, a property omitted from the Lean conclusion.

In Lemma 2.1 the pressure sum counts each added copy with its own label, even when the maps
coincide, as required by the paper's lower bound. In Lemma 3.1 the Lean statement fixes the
repeated word $v$ before asserting the existence of $L$. The proof gives an explicit $L$
independent of $v$, as asserted in the paper.

In the bump construction, Lean cancels common prefixes and can treat the pairs of words in
any order. At step $n$ (in the paper's numbering) it bounds the $C^n$ increments by $e^{-n^2}$,
where the paper uses $e^{-n^3}$. Both bounds give summable tails for every derivative order.
The covering proof weights words by their number of new letters and obtains the same bound as
the paper's count of blocks.

## Statements and proofs

[Challenge.lean](Challenge.lean) states the three results independently over Mathlib.
[Solution.lean](Solution.lean) proves them from the [SmoothDimensionDrop](SmoothDimensionDrop/)
library. No literature result is assumed as an axiom. The library proves the part of Falconer's
implicit theorem used for positive Hausdorff measure and the implication of Angelevska,
Käenmäki and Troscheit's Theorem 4.3 used for interval systems. Only the standard axioms
`propext`, `Classical.choice` and `Quot.sound` are permitted.
[Comparator configuration](comparator-config.json) · [Paper correspondence](paper-correspondence.yaml)

The formalisation was developed with AI assistance.

## Build and verification

Lean and Mathlib are pinned to `v4.35.0-rc2`.

```sh
lake build SmoothDimensionDrop Challenge Solution
python3 -B scripts/check_module_headers.py
python3 -B scripts/check_challenge_vocabulary.py
python3 -B scripts/check_proofs.py
```

The three `sorry` warnings in `Challenge.lean` mark the statements supplied to Comparator.
On Linux, `./comparator-audit.sh` compares them with the proofs in `Solution.lean`.
On macOS the local command is
`./comparator-audit.sh --local-unsandboxed`.

With `smooth_dimension_drop.tex` in the parent directory, `python3 -B scripts/check_paper_correspondence.py`
checks the manuscript fingerprint and the correspondence with the Lean declarations.
