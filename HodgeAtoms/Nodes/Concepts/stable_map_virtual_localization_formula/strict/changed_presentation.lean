module

public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.EquivariantPerfectObstructionTheory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_product
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_restriction
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.of_cells.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.resolution_linearization
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.resolution

/-!
# Restricting an equivariant obstruction complex along a change of groups

The descent of the obstruction complex and its presentation by vector bundles restrict along an
equivariant map with coherent cells from a stack with trivial action.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}} {G T : Grp (Over S)} {ρ : G.X ⟶ T.X} {F X : FppfSliceStack S}
  {i : StackOver.Hom (OnBase F) (OnBase X)}
  {act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase}
  {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
  {fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap T.X i).left.vcomp aX)}
  {θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; aX, act.smul)}
  {hX : IsDeligneMumford (OnBase X).X} {hF : IsDeligneMumford (OnBase F).X}
  {hTX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X}
  {hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X}

/-- A restriction along a change of groups is a restriction over the map of groups. -/
theorem IsChangeGroupDescent.isRestricted {K : DerivedCategory (DifferentialStackModules (OnBase X).X)}
    {δ} {δ'} (h : IsChangeGroupDescent ρ F X i act fix θ hX hF hTX hGF K δ δ')
    (coord : StackInGroupoids.Hom (schemeStack G.X.left) (schemeStack T.X.left))
    (hcoord : coord = schemeStackMap ρ.left) :
    IsRestrictedActionGroupoidIso i.left coord (actFst (G := T.X) (OnBase X).toBase)
      (actFst (G := G.X) (OnBase F).toBase)
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) act.smul
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (trivialDmStackGroupAction G F).smul hX hF hTX hGF K δ δ' :=
  isRestrictedActionGroupoidIso_of_eq _ (changeGroup_product_fst ρ F X i coord hcoord) _ _
    ((isChangeGroupDescent_iff ..).mp h)

/-- With coherent cells, the descent of an obstruction complex restricts along the change of groups,
and the restricted complex has an equivariant presentation by two vector bundles. -/
theorem HasChangeGroupCells.exists_presentation (C : HasChangeGroupCells ρ i act fix θ)
    {B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom (OnBase X).X B} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory f hX hB)
    (hGGF : IsDeligneMumford (tripDom (G := G.X) (OnBase F).toBase))
    (L : EquivariantTwoTermLinearization S T.X hX act (DerivedCategory.Q.obj E.resolution)
      E.twoTermPresentation hTX)
    (desc : EquivariantActionGroupoidDescent S T.X hX act (DerivedCategory.Q.obj E.resolution)
      hTX (smallEtaleHasDerivedCategory _) L.hTriple (smallEtaleHasDerivedCategory _))
    (hs : EquivariantTwoTermLinearization.PresentationSquare S T.X hX L
      (smallEtaleHasDerivedCategory _) desc) :
    ∃ desc' : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        ((dmStackDerivedPullback i.left hX hF).obj (DerivedCategory.Q.obj E.resolution)) hGF
        (smallEtaleHasDerivedCategory _) hGGF (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent ρ F X i act fix θ hX hF hTX hGF (DerivedCategory.Q.obj E.resolution)
        desc.descentIso desc'.descentIso ∧
      ∃ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
          (hDerivedTriple := smallEtaleHasDerivedCategory _) hF (trivialDmStackGroupAction G F)
          hGF hGGF _ desc',
        ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l) := by
  obtain ⟨hh, cu, c₀, c₁, c₂, _, _, _, _, _, _, _, _, _, _, C⟩ :=
    (hasChangeGroupCells_iff ρ i act fix θ).mp C
  have hadd := dmModulePullback_additive i.left hX hF
  obtain ⟨desc', hd⟩ := exists_restrictedDerivedDescent hF hX (trivialDmStackGroupAction G F) act
    hGF hTX hGGF L.hTriple i.left _ hh _ _ cu c₀ c₁ c₂ C _ desc
  obtain ⟨l, -, -, hdL, hc⟩ := exists_resolutionLinearization E L desc hs
  obtain ⟨W, hW, -, -⟩ := exists_restrictedPresentation hF hX (trivialDmStackGroupAction G F) act
    hGF hTX hGGF L.hTriple (trivialDmStackGroupAction_smul_eq_proj G F) i.left _ hh _ _ cu c₀ c₁ c₂ C
    E.resolution (-1) 0 (obstructionResolution_isZero E)
    (obstructionResolution_isFiniteLocallyFree E) desc l hdL hc desc' hd
  refine ⟨desc', (isChangeGroupDescent_iff ..).mpr hd, W, fun l h₁ h₀ => ?_⟩
  rw [hW]
  exact (dmModulePullback i.left hX hF).map_isZero (obstructionResolution_isZero E l (by omega))

end HodgeAtoms
