module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fiber_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Away from the glued marking, a point of the first curve lies on a marking exactly when
its image in the glued curve lies on a marking. -/
theorem qrrGluingMarkMembership
    {K : Type} [Field K] [IsAlgClosed K] {n m k : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    {D : PointedPrestableFamily (Spec (.of K)) k}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total}
    (c : QrrFibreCut P Q D a b e l r)
    (hl : l ⁻¹' Set.range r = Set.range (P.marking a))
    (x : P.total) (hx : x ∉ Set.range (P.marking a)) :
    (∃ j, x ∈ Set.range (P.marking j)) ↔ ∃ j, l x ∈ Set.range (D.marking j) := by
  constructor
  · rintro ⟨j, s, hs⟩
    have hj : j ≠ a := by
      rintro rfl
      exact hx ⟨s, hs⟩
    refine ⟨e (.inl ⟨j, hj⟩), s, ?_⟩
    have h1 : (P.marking j ≫ l) s = D.marking (e (.inl ⟨j, hj⟩)) s := by
      rw [c.lm ⟨j, hj⟩]
    rw [Scheme.Hom.comp_apply, hs] at h1
    exact h1.symm
  · rintro ⟨j, s, hs⟩
    obtain ⟨t, ht⟩ := e.surjective j
    haveI : IsClosedImmersion l := (Stack.pushoutBasic_A4 (S := Spec (.of K)) c.po).1
    have hinj : Function.Injective l :=
      (inferInstance : IsClosedImmersion l).isClosedEmbedding.1.injective
    rcases t with t | t
    · refine ⟨t.val, s, ?_⟩
      have h1 : (P.marking t.val ≫ l) s = D.marking (e (.inl t)) s := by
        rw [c.lm t]
      rw [Scheme.Hom.comp_apply] at h1
      have h2 : l (P.marking t.val s) = l x := by
        rw [h1, ht]
        exact hs
      exact hinj h2
    · exfalso
      apply hx
      have h1 : (Q.marking t.val ≫ r) s = D.marking (e (.inr t)) s := by
        rw [c.rm t]
      rw [Scheme.Hom.comp_apply] at h1
      have hmem : l x ∈ Set.range r := by
        refine ⟨Q.marking t.val s, ?_⟩
        rw [h1, ht]
        exact hs
      have hpre : x ∈ l ⁻¹' Set.range r := hmem
      rw [hl] at hpre
      exact hpre

end HodgeAtoms
