module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_recovery.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

/-- Pulling the dual of an evaluation along a map of curves gives the
dual of the transported evaluation, with both triangle cells retained. -/
theorem bigJFixed_kernel_pull
    {M U P Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; l.vcomp π, ϖ))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (K : D[Y]) (W : D[M])
    (v : (dmStackDerivedPullback π hM hU).obj W ⟶ (dmStackDerivedPullback F hY hU).obj (complexDual K))
    (k : (dmStackDerivedPullback F hY hU).obj K ⟶ (dmStackDerivedPullback π hM hU).obj (complexDual W))
    (hk : k ≫ dualPullback hM hU π W = pullbackToDual hU hY F K ≫ complexDualMap v) :
    let a := (dmDerivedPullbackCompIso π l hM hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hM hP c
    let b := (dmDerivedPullbackCompIso F l hY hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hY hP ε
    let L := dmStackDerivedPullback l hU hP
    b.inv.app K ≫ L.map k ≫ a.hom.app (complexDual W) ≫ dualPullback hM hP ϖ W =
      pullbackToDual hP hY G K ≫ complexDualMap
        (a.inv.app W ≫ L.map v ≫ b.hom.app (complexDual K)) := by
  intro a b L
  have ha := bigJFixed_kernel_comp hU hP hM l π c W
  have hb := pullbackToDual_comp hU hP hY l F ε K
  have hb' : L.map (pullbackToDual hU hY F K) ≫ dualPullback hU hP l _ =
      b.hom.app K ≫ pullbackToDual hP hY G K ≫ complexDualMap (b.hom.app (complexDual K)) := hb
  have ha' : a.hom.app (complexDual W) ≫ dualPullback hM hP ϖ W =
      L.map (dualPullback hM hU π W) ≫ dualPullback hU hP l _ ≫ complexDualMap (a.inv.app W) := by
    rw [← Category.assoc, ha, Category.assoc, Category.assoc, ← complexDualMap_comp,
      Iso.inv_hom_id_app, complexDualMap_id, Category.comp_id]
  rw [ha', ← L.map_comp_assoc, hk, L.map_comp, Category.assoc, ← Category.assoc (L.map (complexDualMap v)), dualPullback_naturality,
    Category.assoc (dualPullback _ _ _ _), ← Category.assoc (L.map _) (dualPullback _ _ _ _), hb']
  simp only [complexDualMap_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl


end HodgeAtoms.Stack
