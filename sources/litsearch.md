# Prior work

The searches were run on 2026-12-23 in arXiv, DataCite, OEIS and the open web. Google Scholar and CORE
were not available. Paywalled monographs, unindexed seminar notes and private repositories were not searched, and only
the first ten DataCite records were read.

## Closest works

| id | source | title | passage |
|---|---|---|---|
| C1 | https://arxiv.org/pdf/2408.07871 | Monotonicity in Quadratically Regularized Linear Programs | Theorem 3.2. A polytope P is monotone (Definition 3.1) if and only if (H1) proj_P(0) ∈ ri P and (H2) proj_aff F(0) ∈ F for each face ∅ ≠ F ⊂ P. |
| C2 | https://hastie.su.domains/public/Papers/monotonelasso.pdf | Forward stagewise regression and the monotone lasso | for all subsets of predictors and sign changes of those predictors, the inverse covariance matrix must be diagonally dominant |
| C3 | https://arxiv.org/abs/2609.25704v3 | The Critical Line Algorithm and the Constrained LASSO: One Curve, Two Literatures | the gross-exposure-constrained mean--variance program and the constrained LASSO trace the same piecewise-linear curve |
| C4 | https://arxiv.org/abs/2612.22982v2 | cvxcla: an operator-based critical line algorithm for the exact mean-variance frontier | For a positive-definite covariance the walk therefore terminates in exact arithmetic whenever the active constraints are linearly independent |
| C5 | https://doi.org/10.5281/zenodo.22209208 | cvxcla | computes the entire efficient frontier of a portfolio-optimization problem exactly, as a finite list of turning points |
| C6 | https://cse.lab.imtlucca.it/~bemporad/publications/papers/cdc03-mpqp-further.pdf | Further Results on Multiparametric Quadratic Programming | We give a fairly complete description of the mpQP solver, focusing on implementational issues such as degeneracy handling. |

## Comparison

- **C1** (Lemma 2.3, Definition 3.1 and Theorem 3.2, read in full) is due to Gonzalez-Sanz, Nutz and Riveros
  Valdevenito. For one fixed polytope it characterizes when the solution path never leaves a face it has reached. Apply
  it to the image of the capped simplex under a matrix A with AᵀA = S. Its criterion then gives a sufficient test for a
  given covariance matrix, and much of the sufficiency half of the present theorem follows from it. A failure of the
  criterion may come from leaving an upper face, or a face occupied from time zero, and neither alone is a re-entry. The
  theorem has no uniform bound over all correlation matrices, no constants that depend on the limit c, and no
  exceptional pair.
- **C2** (equation (36), read in full) tests monotonicity of the coefficients of every lasso path through signed inverse
  Gram matrices. It has neither the budget constraint nor the common upper bound.
- **C3** (abstract) relates constrained paths by reparametrization. It does not transfer the test of C2 to this problem.
- **C4** and **C5** (abstract and software description) trace individual frontiers.
- **C6** (abstract) concerns computation and degeneracy in general parametric programs.

That an asset can leave the frontier and return is known. None of these works states a uniform shrinkage threshold.
