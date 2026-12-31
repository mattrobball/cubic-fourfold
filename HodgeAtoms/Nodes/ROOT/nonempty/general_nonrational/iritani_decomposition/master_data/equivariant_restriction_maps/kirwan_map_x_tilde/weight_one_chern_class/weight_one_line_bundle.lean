module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-! The weight-one associated line bundle is glued with the quotient coordinates z/v_j.
Thus the change j → k is multiplication by v_j/v_k. This constructs O(1), the dual
of the tautological line, on TC's projective space. Reference: Hatcher, Vector Bundles
and K-Theory, §1.1 (associated bundles) and §3.1 (Chern classes). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle"]
def weightOneLineBundle (n : ℕ) :
    VectorBundleCore ℂ (TauCeti.ComplexProjectiveSpace n) ℂ (Fin (n + 1)) where
  baseSet := TauCeti.ComplexProjectiveSpace.affineOpen
  isOpen_baseSet := TauCeti.ComplexProjectiveSpace.isOpen_affineOpen
  indexAt p := (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p).choose
  mem_baseSet_at p := (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p).choose_spec
  coordChange j k p := TauCeti.ComplexProjectiveSpace.ratio k j p • ContinuousLinearMap.id ℂ ℂ
  coordChange_self := by
    intro j p hp z
    simp [TauCeti.ComplexProjectiveSpace.ratio_self_eq_one j hp]
  continuousOn_coordChange := by
    intro j k
    exact (TauCeti.ComplexProjectiveSpace.continuousOn_ratio k j).smul
      continuousOn_const |>.mono Set.inter_subset_right
  coordChange_comp := by
    intro i j k p hp z
    obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n p
    have hi : v.val i ≠ 0 := by simpa using hp.1.1
    have hj : v.val j ≠ 0 := by simpa using hp.1.2
    have hk : v.val k ≠ 0 := by simpa using hp.2
    simp only [TauCeti.ComplexProjectiveSpace.ratio_mk, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    field_simp


end HodgeAtoms
