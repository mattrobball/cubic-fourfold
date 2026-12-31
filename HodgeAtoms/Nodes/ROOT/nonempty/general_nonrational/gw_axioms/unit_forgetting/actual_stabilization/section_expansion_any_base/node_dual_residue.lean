module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_relation_residue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module_node
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module.api

public section


namespace HodgeAtoms.Stack

universe u

open TauCeti

/-- The dual of the nodal section ideal modulo the inclusion is the coordinate
module of the section. -/
theorem nodeSectionDual_residueEquiv (A : Type u) [CommRing A] (a b : A)
    (I : Ideal (NodeAlgebra A (a * b)))
    (hI : I = RingHom.ker (NodeAlgebra.lift (a * b) a b (by simp)).toRingHom) :
    let R := NodeAlgebra A (a * b)
    Nonempty (((I →ₗ[R] R) ⧸ Submodule.span R {I.subtype}) ≃ₗ[R] R ⧸ I) := by
  rw [nodeAlgebra_ker_section] at hI
  subst I
  intro R
  let x : R := NodeAlgebra.coord (a * b) 0
  let y : R := NodeAlgebra.coord (a * b) 1
  let u : R := algebraMap A R a
  let v : R := algebraMap A R b
  let J : Ideal R := Ideal.span {x - u, y - v}
  obtain ⟨e, he⟩ := nodeExpansionModule_presentation A a b
  let T := expansionModule_top_equiv R J
  apply nodeRelation_residueEquiv x y u v (T.symm.trans e) J.subtype
  obtain ⟨α, h₀, h₁, hα⟩ := he 1 1
  let z : J := ⟨x - u, Submodule.subset_span (Set.mem_insert _ _)⟩
  let w : J := ⟨y - v, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hz : α z = x - u := by simpa only [one_mul] using h₀
  have hw : α w = y - v := by simpa only [one_mul, neg_mul, neg_add_eq_sub] using h₁
  have ha : α = J.subtype := by
    apply LinearMap.ext
    intro t
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp
      (show t.val ∈ Submodule.span R {x - u, y - v} from t.property)
    have ht : r • z + s • w = t := Subtype.ext hrs
    rw [← ht, map_add, map_smul, map_smul, hz, hw]
    rfl
  have hT : T.symm J.subtype = expansionModuleE1 R J ⊤ α := by
    apply T.injective
    rw [T.apply_symm_apply]
    exact ha.symm.trans (expansionModule_top_equiv_e1_apply R J α).symm
  exact (congrArg e hT).trans hα

end HodgeAtoms.Stack
