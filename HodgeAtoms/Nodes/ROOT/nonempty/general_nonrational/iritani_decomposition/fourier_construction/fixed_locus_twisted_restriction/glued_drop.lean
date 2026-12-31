module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_drop
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleClassFacet
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_ranges
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- In a gluing along two marked points the first branch has fewer
components. The ranges cover the curve and meet precisely at the node. -/
theorem bigJFixed_glued_drop {n m k : ℕ}
    (P : PointedPrestableFamily S n) (Q : PointedPrestableFamily S m)
    (C : PointedPrestableFamily S k) (a : Fin n) (b : Fin m)
    (l : P.total ⟶ C.total) (r : Q.total ⟶ C.total)
    (po : IsPushout (P.marking a) (Q.marking b) l r)
    (hl : l ≫ C.toBase = P.toBase) :
    Nat.card (irreducibleComponents P.total) < Nat.card (irreducibleComponents C.total) ∧
      Set.range l ∩ Set.range r = Set.range (P.marking a ≫ l) ∧
      Set.range l ∪ Set.range r = Set.univ := by
  have ci : IsClosedImmersion (P.marking a) :=
    (P.marking a).isClosedImmersion_of_comp_eq_id (P.marking_comp_toBase _)
  have cj : IsClosedImmersion (Q.marking b) :=
    (Q.marking b).isClosedImmersion_of_comp_eq_id (Q.marking_comp_toBase _)
  obtain ⟨cl,cr,pb,cov⟩ := Stack.pushoutBasic_A4 («S» := S) po
  have al := Stacks.Chow.range_eq_preimage_range_of_isPullback pb
  have ar := Stacks.Chow.range_eq_preimage_range_of_isPullback pb.flip
  have inter : Set.range l ∩ Set.range r = Set.range (P.marking a ≫ l) := by
    change _ = Set.range (l ∘ P.marking a)
    rw [Set.range_comp,al,Set.image_preimage_eq_inter_range,Set.inter_comm]
  have cover : Set.range l ∪ Set.range r = Set.univ := Set.eq_univ_of_forall cov
  refine ⟨?_,inter,cover⟩
  let U : C.total.Opens := ⟨(Set.range r)ᶜ,r.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let V : C.total.Opens := ⟨(Set.range l)ᶜ,l.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have : PrestableFamily (l ≫ C.toBase) := by rw [hl]; infer_instance
  apply bigJFixed_cut_drop C.toBase l (P.marking a ≫ l)
    (by rw [Category.assoc,hl,P.marking_comp_toBase]) U V
  · exact Set.disjoint_left.mpr fun x hx hy => (cov x).elim hy hx
  · rw [← inter,Set.compl_inter,Set.union_comm]
    rfl
  · have h := (qrrBranchPuncture P a l _ al.symm).2
    have ne : (Set.range l).Nonempty := ⟨_,P.marking a (IsLocalRing.closedPoint ℂ),rfl⟩
    rw [← h] at ne
    obtain ⟨x,_,hx⟩ := closure_nonempty_iff.mp ne
    exact ⟨x,hx⟩
  · have h := (qrrBranchPuncture Q b r _ ar.symm).2
    have ne : (Set.range r).Nonempty := ⟨_,Q.marking b (IsLocalRing.closedPoint ℂ),rfl⟩
    rw [← h] at ne
    obtain ⟨x,_,hx⟩ := closure_nonempty_iff.mp ne
    exact ⟨x,hx⟩
  · rw [← inter]
    change Set.range l = (Set.range r)ᶜ ∪ _
    ext x
    specialize cov x
    simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_inter_iff]
    tauto
end HodgeAtoms
