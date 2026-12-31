module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_diff_bc
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_id_cart
import HodgeAtoms.Nodes.Concepts.cech_ringed_split_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
/-- The relative differentials of the map of nerves are the restriction
along the diagonal of the relative differentials of the first projection. -/
theorem smoothAtlasRelativeDifferentials_diagonalIso {X : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (a b : SmoothAtlas X.toSchPseudofunctor) (j : b.U ⟶ a.U)
    (c : ofPresheafHom (yoneda.map j) ≫ a.map ≅ b.map ≫ 𝟙 X.toSchPseudofunctor) :
    let U := representedSmoothCech X hX b
    let t := smoothAtlasCechMap (𝟙 X.toSchPseudofunctor) hX hX a b j c
    let D := smoothAtlasSplitPair (𝟙 X.toSchPseudofunctor) hX hX a b j c
    Nonempty ((sheafDifferentialPair (Ringed t).structureMap).1 ≅
      (modulePullback _ _ (Ringed (𝟙 U))).obj ((modulePullback _ _ (Ringed D.d)).obj
        (sheafDifferentialPair (Ringed D.p₁).structureMap).1)) := by
  intro U t D
  let Ω := (sheafDifferentialPair (Ringed t).structureMap).1
  let N := (modulePullback _ _ (Ringed D.d)).obj
    (sheafDifferentialPair (Ringed D.p₁).structureMap).1
  obtain ⟨bc⟩ := simplicialDifferentials_self_baseChange t D.p₁ D.p₂ D.ht
    (smoothAtlasSplitPair_identity_cartesian hX a b j c)
  obtain ⟨_, r, _⟩ := cechRingedSplitPair t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht
  let ρ := (modulePullbackCompIso (Ringed D.p₂) (Ringed D.d)).symm.app Ω ≪≫
    (modulePullbackTwoIso r).app Ω ≪≫
    (modulePullbackIdIso (SimplicialSpaceEtaleSite.structureSheaf U)).app Ω
  obtain ⟨e, _⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso
    (𝟙 U) (𝟙 U) (𝟙 U) (Category.id_comp _).symm
  let P := cechRingedSplitPair (𝟙 U) (𝟙 U) (𝟙 U) (𝟙 U)
    (Category.id_comp _) (Category.id_comp _) rfl
  let ι := (modulePullbackTwoIso (e.trans P.choose)).app N ≪≫
    (modulePullbackIdIso (SimplicialSpaceEtaleSite.structureSheaf U)).app N
  exact ⟨ρ.symm ≪≫ (modulePullback _ _ (Ringed D.d)).mapIso bc ≪≫ ι.symm⟩

end HodgeAtoms.Stack
