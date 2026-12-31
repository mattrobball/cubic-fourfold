module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_dual_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Transport the dual of the relative fixed retract to the sections. -/
theorem bigJFixed_arm_split {X : StackInGroupoids.{0}} {R R₀ W : D[X]}
    (u : W ≅ complexDual R) (P : Retract R₀ R) (a : R ⟶ R) (b : W ⟶ W)
    (hl : P.i ≫ (a - 𝟙 R) = 0) (hr : (a - 𝟙 R) ≫ P.r = 0)
    (iv : IsIso (a - 𝟙 R + P.r ≫ P.i)) (h : b ≫ u.hom = u.hom ≫ complexDualMap a) :
    ∃ B : Retract (complexDual R₀) W,
      (B.r ≫ B.i) ≫ b = B.r ≫ B.i ∧ b ≫ B.r ≫ B.i = B.r ≫ B.i ∧
      IsIso (b - 𝟙 W + B.r ≫ B.i) := by
  let B : Retract (complexDual R₀) W := {
    i := complexDualMap P.r ≫ u.inv
    r := u.hom ≫ complexDualMap P.i
    retract := by rw [Category.assoc, u.inv_hom_id_assoc, ← complexDualMap_comp,
      P.retract, complexDualMap_id] }
  let t := u.hom ≫ complexDualMap a ≫ u.inv
  let q := P.r ≫ P.i
  have eq : B.r ≫ B.i = u.hom ≫ complexDualMap q ≫ u.inv := by
    simp only [B,q,complexDualMap_comp,Category.assoc]
  have di (f : R ⟶ R) (i : IsIso f) : IsIso (complexDualMap f) := by
    refine ⟨complexDualMap (inv f), ?_, ?_⟩
    · rw [← complexDualMap_comp, IsIso.inv_hom_id, complexDualMap_id]
    · rw [← complexDualMap_comp, IsIso.hom_inv_id, complexDualMap_id]
  have he : b = t := by
    apply (cancel_mono u.hom).mp
    unfold t
    rw [Category.assoc,Category.assoc,u.inv_hom_id,Category.comp_id,h]
  rw [he]
  refine ⟨B,?_,?_,?_⟩
  · rw [Preadditive.sub_comp,Category.id_comp,sub_eq_zero] at hr
    rw [eq]
    unfold t
    rw [Category.assoc,Category.assoc,u.inv_hom_id_assoc,← Category.assoc _ (complexDualMap a),
      ← complexDualMap_comp,show a ≫ q = q by unfold q; rw [← Category.assoc,hr]]
  · rw [Preadditive.comp_sub,Category.comp_id,sub_eq_zero] at hl
    rw [eq]
    unfold t
    rw [Category.assoc,Category.assoc,u.inv_hom_id_assoc,← Category.assoc _ (complexDualMap q),
      ← complexDualMap_comp,show q ≫ a = q by unfold q; rw [Category.assoc,hl]]
  · have hd := di (a - (𝟙 R - q)) (by rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact iv)
    rw [bigJFixed_dual_sub,bigJFixed_dual_sub,complexDualMap_id,sub_sub_eq_add_sub,
      add_sub_right_comm] at hd
    have hc : IsIso (u.hom ≫ (complexDualMap a - 𝟙 _ + complexDualMap q) ≫ u.inv) :=
      inferInstance
    rw [Preadditive.add_comp,Preadditive.sub_comp,Category.id_comp,Preadditive.comp_add,
      Preadditive.comp_sub,u.hom_inv_id] at hc
    rw [eq]
    exact hc

end HodgeAtoms.Stack
