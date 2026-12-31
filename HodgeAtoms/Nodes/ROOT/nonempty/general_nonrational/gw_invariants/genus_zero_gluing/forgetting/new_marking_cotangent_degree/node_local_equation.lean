module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.nodal_stalk
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionComponentStalks
import StacksFrontier.AlgebraicGeometry.Curves.NodeNodalAlgebraAscent
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- At a nonsmooth point `c` of a genus-zero pointed prestable curve over `ℂ`, `c` lies on
exactly two irreducible components `v` and `w`, which meet only at `c`. -/
@[blueprint "HodgeAtoms.Stack.node_irreducibleComponents_eq_pair"]
theorem node_irreducibleComponents_eq_pair {n : ℕ}
    (P : PointedPrestableFamily (Spec (.of ℂ)) n) (hP : GenusZero P.toBase)
    {v : Set P.total} (hv : v ∈ irreducibleComponents P.total)
    {c : P.total} (hcv : c ∈ v) (hc : c ∉ P.toBase.smoothLocus) :
    ∃ w ∈ irreducibleComponents P.total, w ≠ v ∧ c ∈ w ∧
      v ∩ w = {c} ∧
      ∀ z ∈ irreducibleComponents P.total, c ∈ z → z = v ∨ z = w := by
  letI : P.total.Over (Spec (.of ℂ)) := ⟨P.toBase⟩
  have hPF : PrestableFamily (P.total ↘ Spec (.of ℂ)) := by
    change PrestableFamily P.toBase
    infer_instance
  obtain ⟨w, hw, hwv, hcw⟩ :=
    A2_exists_other_irreducibleComponent hP hv hcv hc
  have hsub : (v ∩ w).Subsingleton :=
    A1_inter_irreducibleComponents_subsingleton hP hv hw hwv.symm
  have hinter : v ∩ w = {c} := by
    apply Set.Subset.antisymm
    · intro x hx
      exact Set.mem_singleton_iff.mpr (hsub hx ⟨hcv, hcw⟩)
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hcv, hcw⟩
  have hdim : topologicalKrullDim P.total = 1 :=
    (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily P.toBase).1
  have hnode : Stacks.Curves.IsNode ℂ P.total c := by
    letI : Algebra ℂ (P.total.presheaf.stalk c) :=
      (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (P.total ↘ Spec (.of ℂ)).appTop ≫
        P.total.presheaf.germ ⊤ c trivial).hom).toAlgebra
    have hNA : Stacks.Curves.IsNodalAlgebra ℂ (P.total.presheaf.stalk c) :=
      isNodalAlgebra_stalk_of_notMem_smoothLocus hc
    exact Stacks.Curves.isNode_of_isNodalAlgebra_stalk ℂ P.total hdim c hNA
  refine ⟨w, hw, hwv, hcw, hinter, ?_⟩
  intro z hz hcz
  exact Stacks.Curves.eq_or_eq_of_mem_irreducibleComponents_of_isNode
    ℂ P.total hdim hnode hv hw hwv.symm hcv hcw hz hcz

end HodgeAtoms.Stack
