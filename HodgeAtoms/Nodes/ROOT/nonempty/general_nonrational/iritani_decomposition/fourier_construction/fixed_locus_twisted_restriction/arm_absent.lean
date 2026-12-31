module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_action.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comp
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.monomial_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.separating_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_absent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_reindex
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.restricted_summand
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

/-- Relabel the transported spectral retracts at a new separating point.
For any missing weight the corresponding difference is an isomorphism. -/
theorem bigJFixed_arm_absent {S : Scheme.{0}} (F : FppfSliceStack S)
    (hF : IsDeligneMumford (OnBase F).X) {N : D[(OnBase F).X]}
    {e : EquivariantActionGroupoidDescent S (T₁ S).X hF (trivialDmStackGroupAction (T₁ S) F)
        N (groupSchemeActionProduct_isDeligneMumford (T₁ S) (OnBase F) hF) (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (T₁ S) (OnBase F) hF) (smallEtaleHasDerivedCategory _)}
    (W : SplitTorusWeightSummandsObjData 1 F hF N e)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (w : StackInGroupoids.Hom Q (OnBase F).X) {Y : D[Q]}
    (cmp : (dmStackDerivedPullback w hF hQ).obj N ≅ Y) (A : Y ⟶ Y)
    (t z : Over.mk (𝟙 S) ⟶ (T₁ S).X)
    (hz : ∀ χ : wt, χ ≠ 1 → IsUnit ((Scheme.Γ.map z.left.op) (splitTorusMonomial S χ) - 1))
    (φ : wt → wt) (hφ : ∀ χ : wt, (Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) =
      (Scheme.Γ.map z.left.op) (splitTorusMonomial S (φ χ))) :
    let J := dmStackDerivedPullback w hF hQ
    let p := w.vcomp (OnBase F).toBase
    let g₁ := w.vcomp ((OnBase F).toBase.vcomp (schemeStackMap t.left))
    let Z (χ : wt) := derivedUnitAction (Z := Q) (dmMonomialEndo (p.vcomp (schemeStackMap z.left)) χ) Y
    let P (χ : wt) := ((W.split χ).map J).trans cmp.retract
    (∀ χ : wt, bigJFixed_spectral_retract (A - derivedUnitAction (Z := Q) (dmMonomialEndo g₁ χ) Y) (P χ)) →
    (∀ χ : wt, bigJFixed_spectral_retract (A - Z (φ χ)) (P χ)) ∧
    ∀ κ : wt, κ ∉ Set.range φ → IsIso (A - Z κ) := by
  intro J p g₁ Z P H
  have ht : g₁ = p.vcomp (schemeStackMap t.left) :=
    (Category.assoc (obj := StackInGroupoids.{0}) w (OnBase F).toBase (schemeStackMap t.left)).symm
  have hr (χ : wt) : bigJFixed_spectral_retract (A - Z (φ χ)) (P χ) := by
    have h := H χ
    rw [ht, bigJFixed_point_reindex p t z χ (φ χ) (hφ χ)] at h
    exact h
  refine ⟨hr, ?_⟩
  intro κ hk
  let := dmSmallHasCoproducts (OnBase F).X
  let := dmSmallHasCoproducts Q
  let : J.IsLeftAdjoint := dmStackDerivedPullback_isLeftAdjoint w hF hQ
  refine bigJFixed_point_absent (I := ULift.{1} wt) J cmp (fun j => W.summand j.down)
    (fun j => W.split j.down) W.directSum_isIso A (Z κ) (fun j => Z (φ j.down))
    (fun j => hr j.down) ?_ ?_
  · intro j
    exact bigJFixed_point_scalar (⟨Q,p⟩ : StackOver S) hQ z (φ j.down) κ
      (bigJFixed_separating_pair z hz _ _ (fun h => hk ⟨j.down,h⟩)) Y
  · intro i f
    rw [Preadditive.comp_sub, Preadditive.sub_comp]
    exact congrArg₂ (· - ·) (derivedUnitAction_naturality f).symm (derivedUnitAction_naturality f).symm

end HodgeAtoms.Stack
