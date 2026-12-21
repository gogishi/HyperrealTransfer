# HyperrealTransfer: The Transfer Principle and Nonstandard Analysis over $\mathbb{R}^*$ in Lean 4

Formal verification of the Transfer Principle (Łoś's theorem) for the complete single-sorted first-order language of the real line (`Hyperreal.FullLanguage`) and formalization of foundational nonstandard analysis theorems (following Robinson [2] and Vereshchagin–Shen, *Lectures on Mathematical Logic and the Theory of Algorithms, Part 2*, § 5.7) in **Lean 4** with `mathlib4`.

The project compiles with zero `sorry`s and zero linter warnings, relying solely on standard classical axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Motivation & Goal

In `mathlib4`, the hyperreal field $\mathbb{R}^*$ (`Mathlib.Analysis.Real.Hyperreal`, constructed via sequence germs along a non-principal ultrafilter `Filter.Germ (hyperfilter ℕ) ℝ`) and the general model theory of ultraproducts (`Mathlib.ModelTheory.Ultraproducts`, Łoś's theorem) are developed independently. `Mathlib/Analysis/Real/Hyperreal.lean` explicitly leaves the following open `TODO`:

> *Use Łoś's Theorem `FirstOrder.Language.Ultraproduct.sentence_realize` to formalize the transfer principle on `Hyperreal`.*

**Goal:** Bridge `Filter.Germ` and `FirstOrder.Language.Ultraproduct`, define the complete first-order language `FullLanguage` on $\mathbb{R}$ and $\mathbb{R}^*$, encapsulate all sequence-level and ultrafilter definitions inside the transfer kernel, and prove classical real analysis theorems purely via the Transfer Principle.

---

## 2. Architecture & Module Overview

The library is organized into three strictly layered modules:

### 2.1. `HyperrealTransfer/Germ.lean` — Isomorphism between `Filter.Germ` and `Ultraproduct`
A general model-theoretic bridge for an arbitrary carrier type `M`, ultrafilter `U : Ultrafilter α`, and first-order language `L : Language`:

* `FirstOrder.Language.germEquivProduct` & `germIsoProduct`: Canonical equivalence and `L`-isomorphism `Germ (U : Filter α) M ≃[L] (U : Filter α).Product (fun _ => M)`.
* `FirstOrder.Language.germStructure`: Induced `L`-structure on `Germ U M` transferred from `M`.
* `FirstOrder.Language.germ_realize_sentence`: **Łoś's theorem** for closed sentences in `Germ U M`.
* `FirstOrder.Language.germ_funMap_unary`: Compatibility of unary function symbol interpretation with `Filter.Germ.map`.

### 2.2. `HyperrealTransfer/Transfer.lean` — Complete Language `FullLanguage` and the Transfer Principle
The core nonstandard extension $\mathbb{R} \hookrightarrow \mathbb{R}^*$, completely encapsulating `ofSeq`, `hyperfilter ℕ`, and `Germ`:

* **Language & Nonstandard Extensions:**
  * `Hyperreal.FullLanguage`: Single-sorted signature containing a symbol for every $n$-ary function `(Fin n → ℝ) → ℝ` and every $n$-ary relation `(Fin n → ℝ) → Prop`, with `Structure` instances on `ℝ` and `ℝ*`.
  * `Hyperreal.transfer_sentence` & `transfer_of_real`: The Transfer Principle for closed sentences between `ℝ` and `ℝ*`.
  * `Hyperreal.hyperSet` (${}^*M$), `hyperExt` ($^*f$), `hyperRel`, and `hyperFun`: Nonstandard extensions of subsets, unary functions, and arbitrary $n$-ary relations and functions.
* **Homomorphism Lemmas & Automation:**
  * `@[simp]` lemmas commuting `hyperRel` and `hyperFun` with logical connectives (`∧`, `∨`, `¬`, `→`, `↔`), order and equality (`<`, `≤`, `=`), arithmetic operations (`+`, `-`, `*`, `/`, `⁻¹`, `^`, `|·|`, `max`, `min`), set membership, and function composition.
  * The **`simp_transfer`** tactic macro, automatically simplifying transferred predicates and `Fin n` tuple projections.
* **Formula Transfer Principles:**
  * General arbitrary-arity principles: `transfer_all` ($\forall$), `transfer_all_ex` ($\forall\exists$), and `transfer_all_ex₂` ($\forall\exists\exists$).
  * Specialized 1- and 2-variable helpers: `transfer_forall₁`, `transfer_forall_exists`, `transfer_forall_exists₂`, `transfer_forall_imp_exists`, `transfer_forall_imp_exists₂`, and direct infinitesimal instantiation at $\varepsilon$: `transfer_pos_exists` and `transfer_pos_exists₂`.

### 2.3. `HyperrealTransfer/Topology.lean` — Nonstandard Real Analysis
Formal proofs of topological and analytic characterizations on $\mathbb{R}$ built **purely on the Transfer Principle** (without unfolding hyperreals into sequences or ultrafilters):

* **Monad Arithmetic & Standard Part:**
  * `IsFinite`, `Infinitesimal`, the infinitely close relation `≈ₕ` (`InfClose`), and `monad`.
  * Equivalence properties of `≈ₕ` (`InfClose.refl`, `InfClose.symm`, `InfClose.trans`), uniqueness of standard parts (`std_eq_of_infClose`), and **Existence of Standard Part** (`exists_stdPart`, constructed via the supremum `sSup` of the lower cut $\{r \in \mathbb{R} \mid r \le x\}$).
  * Nonstandard set identities: `hyperSet_univ`, `hyperSet_compl`, and `hyperSet_image : hyperSet (f '' M) = hyperExt f '' hyperSet M`.
* **Topological Characterizations:**
  * `isBounded_iff_forall_isFinite`: $M \subseteq \mathbb{R}$ is bounded iff every element of ${}^*M$ is finite (via transfer to the infinite hyperreal $\omega$).
  * `isOpen_iff_monad`: $M \subseteq \mathbb{R}$ is open iff ${}^*M$ contains the monad of every $m \in M$ (via `transfer_pos_exists` at $\varepsilon$).
  * `isClosed_iff_infClose`: $M \subseteq \mathbb{R}$ is closed iff every standard real infinitely close to an element of ${}^*M$ lies in $M$.
  * `isCompact_iff_nearstandard`: $M \subseteq \mathbb{R}$ is compact iff every element of ${}^*M$ is infinitely close to some $y \in M$.
* **Continuity & Classical Theorems:**
  * `continuousWithinAt_iff_infClose` & `continuousAt_iff_infClose`: Nonstandard characterizations of continuity.
  * `uniformContinuousOn_iff_infClose`: Nonstandard characterization of uniform continuity ($x \approx_h y \implies {}^*f(x) \approx_h {}^*f(y)$ on ${}^*M$).
  * `uniformContinuousOn_of_compact`: **Heine–Cantor theorem** via nonstandard analysis.
  * `exists_zero_of_continuousOn_Icc`: **Bolzano's Intermediate Value Theorem** via transfer of finite interval partitions (`exists_grid_part` $\to$ `exists_infinitesimal_sign_change`).
  * `isBounded_image_of_compact`: **Extreme Value Boundedness Theorem** (continuous images of compact subsets of $\mathbb{R}$ are bounded).

---

## 3. Key Design Decisions & Formalization Notes

1. **Strict Encapsulation of Model Dependence (`ofSeq` vs. Pure Transfer):**
   In textbook presentations (e.g., [1, 2]), ${}^*\mathbb{R}$ is treated as an arbitrary elementary extension of $\mathbb{R}$, whereas `mathlib4` defines `Hyperreal` concretely as `Germ (hyperfilter ℕ) ℝ`. To keep downstream analysis proofs model-independent, sequence unfolding (`ofSeq_surjective`) is strictly isolated inside `Transfer.lean` to prove the homomorphism lemmas `hyperRel_*` and `hyperFun_*`. Every proof in `Topology.lean` uses only `transfer_*` and `simp_transfer`.
2. **Arbitrary-Arity Formula Closure (`closeAll` + `Fin.snoc`):**
   To support predicates of arbitrary arity without per-arity boilerplate, `Transfer.lean` defines inductive universal closure `closeAll` over de Bruijn indices alongside `Fin.init` / `Fin.snoc` tuple decomposition, yielding uniform `transfer_all`, `transfer_all_ex`, and `transfer_all_ex₂` theorems.
3. **Transfer Automation (`simp_transfer`):**
   Unfolding `BoundedFormula.Realize` and `Fin` vector projections manually at every transfer step is verbose. The `simp_transfer` macro bundles all `hyperRel` / `hyperFun` homomorphisms with `Matrix.cons_val_*` reductions, collapsing typical transfer steps into a single tactic call.
4. **Quotient Opacity & Arithmetic Tactics:**
   Inside `Transfer.lean`, operations on `ℝ*` unfold into beta-unreduced `Quotient.liftOn₂` and `Quotient.finChoice` terms, requiring explicit `change` and `Quotient.finChoice_eq` steps before rewriting. Additionally, `exists_stdPart` constructs the standard part directly via `sSup` since `mathlib3`'s `Hyperreal.st` is not present in `mathlib4`.

---

## 4. Building & Verification

```bash
lake exe cache get
lake build
```

To check individual modules in isolation:

```bash
lake env lean HyperrealTransfer/Germ.lean
lake env lean HyperrealTransfer/Transfer.lean
lake env lean HyperrealTransfer/Topology.lean
```

---

## References

1. **N. K. Vereshchagin, A. Shen.** *Lectures on Mathematical Logic and the Theory of Algorithms. Part 2. Languages and Calculi.* — 4th ed. — MCCME, Moscow, 2012 (§ 5.6 "Ultrafilters and Compactness", § 5.7 "Nonstandard Analysis").
2. **A. Robinson.** *Non-standard Analysis.* — North-Holland Publishing Co., Amsterdam, 1966.
3. **mathlib4**: `Mathlib.Analysis.Real.Hyperreal`, `Mathlib.ModelTheory.Ultraproducts`.

---

*This formalization originated as a final project for the [Formal Verification in Mathematics](https://github.com/smirnov-in/lean-ium-fall-2026) course at the Independent University of Moscow (IUM), Fall 2026.*
