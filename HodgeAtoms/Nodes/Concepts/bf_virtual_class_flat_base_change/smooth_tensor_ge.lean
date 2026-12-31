module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_reflect_ge
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_tensor_ge
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.augmentation_pullback
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cech_tensor_ge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.relativeCotangentAugmentation_homology_totalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.relativeCotangentAugmentation_totalLeftPullback_isGE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeDmCotangentModulePullback_faithful

public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.levelwise_smooth
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

attribute [local instance] cechSiteHasDerivedCategory

attribute [local instance] smallEtaleHasDerivedCategory
open CategoryTheory.MonoidalCategory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
/-- Positive cohomological degrees of a tensor product can be tested on a smooth atlas. -/
theorem augmentationTensorGE {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (a : SmoothAtlas X.toSchPseudofunctor)
    (A N : DerivedCategory (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :
    let S := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX.isAlgebraicStack a)
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a hX
    let L := Sheaf.ringedToposTotalLeftPullback _ S ε
    letI := derived_monoidal_structure (structureSheafCommRing X.toSchPseudofunctor)
    letI := derived_monoidal_structure S
    (L.obj A ⊗ L.obj N).IsGE 1 → (A ⊗ N).IsGE 1 := by
  intro S ε L h
  let R := structureSheafCommRing X.toSchPseudofunctor
  let := derived_monoidal_structure R
  let := derived_monoidal_structure S
  let _ := derived_symmetric_monoidal_tensor R
  let _ := derived_symmetric_monoidal_tensor S
  let _ : L.Braided := Sheaf.pullback_symmetric_monoidal R S ε
  apply augmentationReflectsGE hX a (A ⊗ N) 1
  exact @CategoryTheory.Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _
      (Functor.Monoidal.μIso L A N) 1 h

set_option backward.isDefEq.respectTransparency false in
/-- The pulled-back cotangent complex of a smooth algebraic stack
preserves positive cohomological degrees under tensor product. -/
theorem smoothCotangentTensorGE
    {X B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S₀)) (hSm : IsSmoothOver ⟨B, h⟩)
    (pG : RelativeDmCotangentPresentation g)
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (k : pG.base.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ pG.base.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS pG.base k comm)
    (N : DerivedCategory (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) (hN : N.IsGE 1) :
    letI := derived_monoidal_structure (structureSheafCommRing X.toSchPseudofunctor)
    (smoothRelativeCotangentPullbackToDm g h hX hB hS pG aS k comm hlift ⊗ N).IsGE 1 := by
  let R := structureSheafCommRing X.toSchPseudofunctor
  let S := SimplicialSpaceEtaleSite.structureSheaf
    (representedSmoothCech X hX.isAlgebraicStack pG.source)
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) pG.source hX
  let L := Sheaf.ringedToposTotalLeftPullback R S ε
  let := derived_monoidal_structure R
  let := derived_monoidal_structure S
  let A := smoothRelativeCotangentPullbackToDm g h hX hB hS pG aS k comm hlift
  have hn : (L.obj N).IsGE 1 := relativeCotangentAugmentation_totalLeftPullback_isGE hX pG.source N hN
  obtain ⟨e⟩ := smoothRelativeCotangentPullbackToDm_augmentation_pullback_iso
    g h hX hB hS hSm pG aS k comm hlift
  rw [smoothRelativeCotangentOnCech_eq] at e
  let D := smoothAtlasSplitPair h hB hS aS pG.base k comm
  let t := smoothAtlasCechMap h hB hS aS pG.base k comm
  obtain ⟨hAug, hΩt⟩ := simplicial_smooth_cotangent_comparison t
    (smoothAtlasCechMap_smooth h hB hSm aS pG.base k comm hlift)
  obtain ⟨_, hΩp₁⟩ := simplicial_smooth_cotangent_comparison D.p₁
    (smoothAtlasSplitPair_p1_smooth h hB hS aS pG.base k comm hlift)
  let d := presentationCechMap hX hB pG
  let φd := SimplicialSpaceEtaleSite.ringedToposMorphism d
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)

  have ht := cechCotangentTensorGE t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht φd hAug hΩt hΩp₁ (L.obj N) 1
  apply augmentationTensorGE hX pG.source A N
  exact @CategoryTheory.Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _
    ((tensorRight (L.obj N)).mapIso e.symm) 1 ht

end HodgeAtoms.Stack
