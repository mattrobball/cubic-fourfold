module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_absent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_zero
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


local notation "wt" => TauCeti.SplitTorus.characterGroup (Fin 1)
local notation "T₁" S:max => (splitTorusOver S (ULift.{0} (Fin 1)))
open scoped ZeroObject

/-- Transport a split weight family through the embedding, extending it
by zero at every missing character on the test stack. -/
theorem bigJFixed_series_absent {S : Scheme.{0}} (F : FppfSliceStack S)
    (hF : IsDeligneMumford (OnBase F).X) {N : D[(OnBase F).X]}
    {e : EquivariantActionGroupoidDescent S (T₁ S).X hF (trivialDmStackGroupAction (T₁ S) F)
        N (groupSchemeActionProduct_isDeligneMumford (T₁ S) (OnBase F) hF) (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (T₁ S) (OnBase F) hF) (smallEtaleHasDerivedCategory _)}
    (W : SplitTorusWeightSummandsObjData 1 F hF N e)
    {Q : StackOver S} (hQ : IsDeligneMumford Q.X)
    (w : StackOver.Hom Q (OnBase F)) {Y : D[Q.X]}
    (cmp : (dmStackDerivedPullback w.left hF hQ).obj N ≅ Y) (A : Y ⟶ Y)
    (t z : Over.mk (𝟙 S) ⟶ (T₁ S).X)
    (hz : ∀ χ : wt, χ ≠ 1 → IsUnit ((Scheme.Γ.map z.left.op) (splitTorusMonomial S χ) - 1))
    (φ : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) (hφ : ∀ χ : Fin 1 →₀ ℤ, (Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) =
      (Scheme.Γ.map z.left.op) (splitTorusMonomial S (φ χ))) :
    let J := dmStackDerivedPullback w.left hF hQ
    let g₁ := w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap t.left))
    let Z (χ : Fin 1 →₀ ℤ) := derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) χ) Y
    let P (χ : wt) := ((W.split χ).map J).trans cmp.retract
    (∀ χ : wt, bigJFixed_spectral_retract (A - derivedUnitAction (Z := Q.X) (dmMonomialEndo g₁ χ) Y) (P χ)) →
    ∀ i : Fin 1 →₀ ℤ, ∃ (D₀ : D[Q.X]) (R : Retract D₀ Y),
      bigJFixed_spectral_retract (A - Z i) R ∧
      (∀ j, φ j = i → Nonempty (J.obj (W.summand (Multiplicative.ofAdd j)) ≅ D₀)) ∧
      (i ∉ Set.range φ → IsZero D₀) := by
  intro J g₁ Z P H i
  let f : wt → wt := fun j => Multiplicative.ofAdd (φ j.toAdd)
  obtain ⟨hp,ha⟩ := bigJFixed_arm_absent F hF W hQ w.left cmp A t z hz f (fun j => hφ j.toAdd) H
  have hw : w.left.vcomp (OnBase F).toBase = Q.toBase := Over.w w
  erw [hw] at hp ha
  by_cases hi : i ∈ Set.range φ
  · obtain ⟨j,rfl⟩ := hi
    refine ⟨_,P (Multiplicative.ofAdd j),hp (Multiplicative.ofAdd j),?_,fun h => (h ⟨j,rfl⟩).elim⟩
    intro k hk
    rw [φ.injective hk]
    exact ⟨Iso.refl _⟩
  · have h : Multiplicative.ofAdd i ∉ Set.range f := by
      rintro ⟨j,hj⟩
      exact hi ⟨j.toAdd,congrArg Multiplicative.toAdd hj⟩
    obtain ⟨R,hr⟩ := bigJFixed_spectral_zero _ (ha _ h)
    exact ⟨_,R,hr,fun j hj => (hi ⟨j,hj⟩).elim,fun _ => isZero_zero _⟩

end HodgeAtoms.Stack
