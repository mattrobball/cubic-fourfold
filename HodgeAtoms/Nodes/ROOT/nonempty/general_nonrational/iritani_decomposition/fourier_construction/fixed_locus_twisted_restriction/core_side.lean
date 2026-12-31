module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_drop
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleClassFacet
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_ranges
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_orient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_drop
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- An open separation away from the node agrees with the glued
branches as soon as one marked point fixes their order. -/
theorem bigJFixed_core_side {n m k : ℕ}
    (P : PointedPrestableFamily S n) (Q : PointedPrestableFamily S m)
    (C : PointedPrestableFamily S k) (a : Fin n) (b : Fin m)
    (l : P.total ⟶ C.total) (r : Q.total ⟶ C.total)
    (po : IsPushout (P.marking a) (Q.marking b) l r)
    (hl : l ≫ C.toBase = P.toBase)
    (U : Fin 2 → C.total.Opens) (hne : ∀ w, (U w : Set C.total).Nonempty)
    (hd : Disjoint (U 0 : Set C.total) (U 1))
    (hc : (U 0 : Set C.total) ∪ U 1 = (Set.range (P.marking a ≫ l))ᶜ)
    (p : C.total) (hp : p ∈ U 0) (hlp : p ∈ Set.range l) :
    Set.range l = (U 0 : Set C.total) ∪ Set.range (P.marking a ≫ l) ∧
    Set.range r = (U 1 : Set C.total) ∪ Set.range (P.marking a ≫ l) := by
  obtain ⟨_,inter,cover⟩ := bigJFixed_glued_drop P Q C a b l r po hl
  have ci : IsClosedImmersion (P.marking a) :=
    (P.marking a).isClosedImmersion_of_comp_eq_id (P.marking_comp_toBase _)
  have cj : IsClosedImmersion (Q.marking b) :=
    (Q.marking b).isClosedImmersion_of_comp_eq_id (Q.marking_comp_toBase _)
  obtain ⟨cl,cr,pb,_⟩ := Stack.pushoutBasic_A4 («S» := S) po
  have al := Stacks.Chow.range_eq_preimage_range_of_isPullback pb
  have ar := Stacks.Chow.range_eq_preimage_range_of_isPullback pb.flip
  let D : Fin 2 → Set C.total := ![Set.range l \ Set.range r, Set.range r \ Set.range l]
  have con (w) : _root_.IsPreconnected (D w) := by
    fin_cases w
    · exact (qrrBranchPuncture P a l _ al.symm).1
    · exact (qrrBranchPuncture Q b r _ ar.symm).1
  have eq : (U 0 : Set C.total) ∪ U 1 = D 0 ∪ D 1 := by
    rw [hc,← inter]
    change _ = (Set.range l \ Set.range r) ∪ (Set.range r \ Set.range l)
    ext x
    have hx : x ∈ Set.range l ∪ Set.range r := by rw [cover]; trivial
    simp only [Set.mem_union,Set.mem_sdiff,Set.mem_compl_iff,Set.mem_inter_iff] at hx ⊢
    tauto
  have side : ∀ w, (U w : Set C.total) = D w := by
    rcases bigJFixed_cut_sides (fun w => (U w : Set C.total)) D (fun w => (U w).isOpen)
      hne hd eq con with h|h
    · exact h
    · have h1 : (U 0 : Set C.total) = D 1 := h 1
      have bad : p ∈ Set.range r \ Set.range l := by
        change p ∈ D 1
        rw [← h1]
        exact hp
      exact (bad.2 hlp).elim
  rw [side 0,side 1,← inter]
  change Set.range l = Set.range l \ Set.range r ∪ _ ∧
    Set.range r = Set.range r \ Set.range l ∪ _
  constructor <;> ext x <;> simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff] <;> tauto
end HodgeAtoms
