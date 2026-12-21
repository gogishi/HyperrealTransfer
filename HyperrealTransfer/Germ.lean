/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: [Your Name]
-/
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Tactic.FinCases

/-!
# First-Order Structures on Filter Germs

This file establishes the canonical isomorphism between the filter germ `Filter.Germ U M`
along an ultrafilter `U` and the ultraproduct `(U : Filter α).Product (fun _ => M)`, yielding
Łoś's theorem for `Filter.Germ U M`.

## Main definitions

* `FirstOrder.Language.germEquivProduct`: The canonical equivalence between `Filter.Germ U M` and
  the ultraproduct `(U : Filter α).Product (fun _ => M)`.
* `FirstOrder.Language.germStructure`: The induced `L`-structure on `Filter.Germ U M`.
* `FirstOrder.Language.germIsoProduct`: The `L`-isomorphism between `Filter.Germ U M` and the
  ultraproduct.

## Main statements

* `FirstOrder.Language.germ_realize_sentence`: Łoś's theorem for closed sentences on
  `Filter.Germ U M`.
* `FirstOrder.Language.germ_funMap_unary`: Compatibility of unary function interpretation on
  germs with `Filter.Germ.map`.

## References

* [A. Shen, *Theories and Models*][shen_theories]
* [A. Robinson, *Non-standard Analysis*][robinson1966]
-/

open Filter

namespace FirstOrder.Language

section GermUltraproduct

variable {α : Type*} (U : Ultrafilter α) (M : Type*)

/-- The canonical equivalence between filter germs along an ultrafilter `U` and the
ultraproduct `(U : Filter α).Product (fun _ => M)`. -/
def germEquivProduct : Germ (U : Filter α) M ≃ (U : Filter α).Product (fun _ => M) :=
  Quotient.congrRight fun _ _ => Iff.rfl

/-- The induced `L`-structure on `Filter.Germ U M` transferred from `M` via the ultraproduct. -/
@[instance_reducible]
def germStructure (L : Language) [L.Structure M] : L.Structure (Germ (U : Filter α) M) where
  funMap f v := (germEquivProduct U M).symm (Structure.funMap f (germEquivProduct U M ∘ v))
  RelMap R v := Structure.RelMap R (germEquivProduct U M ∘ v)

/-- The canonical `L`-isomorphism between `Filter.Germ U M` and the ultraproduct
`(U : Filter α).Product (fun _ => M)`. -/
def germIsoProduct (L : Language) [L.Structure M] :
    letI := germStructure U M L
    Germ (U : Filter α) M ≃[L] (U : Filter α).Product (fun _ => M) :=
  letI := germStructure U M L
  { toEquiv := germEquivProduct U M
    map_fun' := fun _ _ => (germEquivProduct U M).apply_symm_apply _
    map_rel' := fun _ _ => Iff.rfl }

/-- **Łoś's theorem** for sentences in `Filter.Germ U M`. -/
theorem germ_realize_sentence [Nonempty M] (L : Language) [L.Structure M] (φ : L.Sentence) :
    letI := germStructure U M L
    Germ (U : Filter α) M ⊨ φ ↔ M ⊨ φ := by
  let := germStructure U M L
  rw [StrongHomClass.realize_sentence (germIsoProduct U M L), Ultraproduct.sentence_realize]
  exact eventually_const

/-- Compatibility of unary function interpretation on germs with `Germ.map`. -/
lemma germ_funMap_unary (L : Language) [L.Structure M] (f : L.Functions 1) (g : M → M)
    (hg : ∀ x : M, Structure.funMap f ![x] = g x) (x : Germ (U : Filter α) M) :
    letI := germStructure U M L
    Structure.funMap f ![x] = Germ.map g x := by
  let := germStructure U M L
  induction x using Quotient.inductionOn with
  | h a =>
    refine Germ.coe_eq.mpr (Eventually.of_forall fun i => ?_)
    dsimp [germStructure, germEquivProduct, Germ.map]
    rw [← hg (a i)]
    exact congr_arg (Structure.funMap f) (funext fun j => by fin_cases j; rfl)

end GermUltraproduct

end FirstOrder.Language
