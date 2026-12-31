module
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
public import Mathlib.Analysis.Complex.Basic
public section
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.DiagonalizableGroup
namespace HodgeAtoms
set_option quotPrecheck false
local notation "T" => SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "ch" => SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "A" => (ULift.{0} (Fin 1) →₀ ℤ)

/-- Every signed central weight on the refined torus lies in the image of
the embedding, since taking a power commutes with pulling back a character. -/
theorem bigJFixed_central_miss (τ : T ⟶ T) (χ ζ : A) (h : τ ≫ ch χ = ch ζ)
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) :
    let wt := fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    (∀ i, τ ≫ ch (wt i) = ch (wt (emb i))) →
    ∀ n : ℤ, emb (Finsupp.embDomain Equiv.ulift.toEmbedding (-(n • χ))) =
      Finsupp.embDomain Equiv.ulift.toEmbedding (-(n • ζ)) := by
  intro wt hw n
  have power (a : A) : ch a ≫ powEndGroupSchemeMap (R := ℂ) n = ch (n • a) := by
    erw [SplitTorus.characterGroupSchemeMap_def, SplitTorus.characterGroupSchemeMap_def,
      powEndGroupSchemeMap_def, characterGroupSchemeMap_def, characterGroupSchemeMap_def,
      characterGroupSchemeMap_def, ← groupSchemeMap_comp]
    congr 1
    apply FGCommGrpCat.hom_ext
    simp only [FGCommGrpCat.hom_hom_comp, FGCommGrpCat.hom_hom_ofHom]
    apply (uliftZPowersMulEquiv (SplitTorus.characterGroup (ULift.{0} (Fin 1)))).symm.injective
    rw [uliftZPowersMulEquiv_symm_apply, uliftZPowersMulEquiv_symm_apply]
    simp only [MonoidHom.comp_apply, uliftZPowersMulEquiv_apply, toAdd_ofAdd, zpow_one]
    erw [uliftZPowersMulEquiv_apply, uliftZPowersMulEquiv_apply, toAdd_ofAdd, toAdd_ofAdd, zpow_one]
    rfl
  have back (a : A) : wt (Finsupp.embDomain Equiv.ulift.toEmbedding (-a)) = a := by
    apply Finsupp.ext
    intro i
    change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding i.down) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply]
    change -Finsupp.embDomain _ _ (Equiv.ulift.toEmbedding i) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply, neg_neg]
  have inj : Function.Injective (fun i => ch (wt i)) := by
    intro a b e
    dsimp only at e
    rw [SplitTorus.characterGroupSchemeMap_def, SplitTorus.characterGroupSchemeMap_def] at e
    have e' : Multiplicative.ofAdd (wt a) = Multiplicative.ofAdd (wt b) :=
      characterGroupSchemeMap_injective (R := ℂ) (SplitTorus.characterGroup (ULift.{0} (Fin 1)))
        (a₁ := Multiplicative.ofAdd (wt a)) (a₂ := Multiplicative.ofAdd (wt b)) e
    exact neg_injective (Finsupp.embDomain_injective _ (Multiplicative.ofAdd.injective e'))
  apply inj
  dsimp only
  rw [← hw, back, back, ← power, ← Category.assoc, h, power]

end HodgeAtoms
