module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_coefficient
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The cotangent map of a coordinate is transpose to its specified
tangent projection after evaluation on a test stack. -/
theorem bigJFixed_coordinate_dual {X F Q : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hQ : IsDeligneMumford Q)
    (u : StackInGroupoids.Hom Q F) (i : StackInGroupoids.Hom F X)
    {K : D[X]} {J : D[F]}
    (l : (dmStackDerivedPullback i hX hF).obj K ⟶ J)
    (v : complexDual J ⟶ (dmStackDerivedPullback i hX hF).obj (complexDual K))
    (hv : v ≫ dualPullback hX hF i K = complexDualMap l) :
    let L := dmStackDerivedPullback u hF hQ
    let c := dmDerivedPullbackCompIso i u hX hF hQ
    (c.hom.app K ≫ L.map l) ≫ pullbackToDual hQ hF u J =
      pullbackToDual hQ hX (u.vcomp i) K ≫ complexDualMap (L.map v ≫ c.inv.app (complexDual K)) := by
  intro L c
  let : MonoidalClosed D[F] := derivedSheafMonoidalClosedData Ret[F]
  let : MonoidalClosed D[Q] := derivedSheafMonoidalClosedData Ret[Q]
  let : (dmStackDerivedPullback u hF hQ).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism u hF hQ)
  have hn : l ≫ TauCeti.doubleDualMap J = pullbackToDual hF hX i K ≫ complexDualMap v := by
    rw [bigJFixed_arm_transpose hF hX i K, Category.assoc, ← complexDualMap_comp, hv]
    exact TauCeti.doubleDualMap_naturality l
  have h₁ : pullbackToDual hQ hF u J =
      L.map (TauCeti.doubleDualMap J) ≫ dualPullback hF hQ u (complexDual J) := by
    rw [dualPullback_eq, pullbackToDual_eq]
    exact pullbackToDualMap_eq_map_doubleDualMap L J
  have h₃ := pullbackToDual_comp hF hQ hX u i
    (Iso.refl (show Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor from u.vcomp i)) K
  dsimp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app] at h₃
  rw [dmEtaleDerivedTwoMorphism_refl_app hX hQ (u.vcomp i) K,
    dmEtaleDerivedTwoMorphism_refl_app hX hQ (u.vcomp i) (complexDual K),
    Category.comp_id (c.inv.app K), Category.comp_id (c.inv.app (complexDual K))] at h₃
  rw [Category.assoc,h₁,← Category.assoc (L.map l),← Functor.map_comp,hn,Functor.map_comp,
    Category.assoc (L.map _),dualPullback_naturality hF hQ u v,← Category.assoc (L.map _),h₃]
  simp only [Category.assoc,L,c,Iso.hom_inv_id_app_assoc,complexDualMap_comp]
end HodgeAtoms.Stack
