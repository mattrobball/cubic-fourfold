module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_pullback_iso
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

/-- The action on pulled-back cotangents determines a reverse action on
tangents compatible with the transposed evaluation on both pullbacks. -/
theorem bigJFixed_arm_coefficient {X Y T : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (p a : StackInGroupoids.Hom Y X) (F : StackInGroupoids.Hom X T) (K : D[T])
    {A : D[X]} (j : A ≅ (dmStackDerivedPullback F hT hX).obj K)
    (α : (dmStackDerivedPullback p hX hY).obj A ≅ (dmStackDerivedPullback a hX hY).obj A)
    (hK : IsBundleComplex K) :
    let L := dmStackDerivedPullback F hT hX
    let P := dmStackDerivedPullback p hX hY
    let Q := dmStackDerivedPullback a hX hY
    let V := L.obj (complexDual K)
    let d := P.map j.inv ≫ α.hom ≫ Q.map j.hom
    let b := j.hom ≫ pullbackToDual hX hT F K
    ∃ χ : Q.obj V ≅ P.obj V,
      χ.hom ≫ P.map (dualPullback hT hX F K) ≫ dualPullback hX hY p (L.obj K) =
        Q.map (dualPullback hT hX F K) ≫ dualPullback hX hY a (L.obj K) ≫ complexDualMap d ∧
      α.hom ≫ Q.map b ≫ dualPullback hX hY a V ≫ complexDualMap χ.inv =
        P.map b ≫ dualPullback hX hY p V := by
  intro L P Q V d b
  let _ := derivedSheafMonoidalClosedData Ret[Y]
  let u := P.map (dualPullback hT hX F K) ≫ dualPullback hX hY p (L.obj K)
  let v := Q.map (dualPullback hT hX F K) ≫ dualPullback hX hY a (L.obj K)
  have := bigJFixed_dualPullback_isIso hX hT F hK
  have hp := bigJFixed_dualPullback_isIso hY hX p (isBundleComplex_pullback hX hT F hK)
  have ha := bigJFixed_dualPullback_isIso hY hX a (isBundleComplex_pullback hX hT F hK)
  have iu : IsIso u := by unfold u L; infer_instance
  have iv : IsIso v := by unfold v L; infer_instance
  have id' : IsIso d := by unfold d; infer_instance
  have dd : IsIso (complexDualMap d) := by
    refine ⟨complexDualMap (inv d), ?_, ?_⟩
    · rw [← complexDualMap_comp, IsIso.inv_hom_id, complexDualMap_id]
    · rw [← complexDualMap_comp, IsIso.hom_inv_id, complexDualMap_id]
  let χ := asIso (v ≫ complexDualMap d ≫ inv u)
  have hc : χ.hom ≫ u = v ≫ complexDualMap d := by
    change (v ≫ complexDualMap d ≫ inv u) ≫ u = _
    rw [Category.assoc v,Category.assoc (complexDualMap d),IsIso.inv_hom_id,Category.comp_id]
  refine ⟨χ,hc.trans (Category.assoc _ _ _),?_⟩
  have hd : α.hom ≫ Q.map j.hom = P.map j.hom ≫ d := by
    unfold d
    rw [← Category.assoc,← Functor.map_comp,j.hom_inv_id,P.map_id,Category.id_comp]
  have hn : d ≫ TauCeti.doubleDualMap (Q.obj (L.obj K)) =
      TauCeti.doubleDualMap (P.obj (L.obj K)) ≫ complexDualMap (complexDualMap d) :=
    TauCeti.doubleDualMap_naturality d
  have hχ : χ.inv ≫ v ≫ complexDualMap d = u := by rw [← hc,χ.inv_hom_id_assoc]
  unfold b
  rw [Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,← Category.assoc α.hom,
    hd,Category.assoc,← Category.assoc (Q.map (pullbackToDual hX hT F K)),
    bigJFixed_arm_pairing hX hY hT a F K,bigJFixed_arm_pairing hX hY hT p F K]
  change P.map j.hom ≫ d ≫ (TauCeti.doubleDualMap (Q.obj (L.obj K)) ≫ complexDualMap v) ≫
    complexDualMap χ.inv = P.map j.hom ≫ TauCeti.doubleDualMap (P.obj (L.obj K)) ≫ complexDualMap u
  rw [Category.assoc (TauCeti.doubleDualMap (Q.obj (L.obj K))),← Category.assoc d,hn,Category.assoc (TauCeti.doubleDualMap (P.obj (L.obj K))),← complexDualMap_comp,
    ← complexDualMap_comp,Category.assoc χ.inv,hχ]

end HodgeAtoms.Stack
