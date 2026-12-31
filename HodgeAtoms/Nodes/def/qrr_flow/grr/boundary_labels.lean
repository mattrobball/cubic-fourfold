module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fiber_cut

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Retained markings of an ordered fibre cut lie in the range of their own piece and
outside the range of the other piece. -/
theorem qrrFibreCutLabel
    {K : Type} [Field K] [IsAlgClosed K] {n m k : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    {D : PointedPrestableFamily (Spec (.of K)) k}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total}
    (c : QrrFibreCut P Q D a b e l r)
    (hl : l ⁻¹' Set.range r = Set.range (P.marking a))
    (hr : r ⁻¹' Set.range l = Set.range (Q.marking b))
    (t : {i // i ≠ a}) (v : {i // i ≠ b}) (s : Spec (.of K)) :
    D.marking (e (.inl t)) s ∈ Set.range l \ Set.range r ∧
    D.marking (e (.inr v)) s ∈ Set.range r \ Set.range l := by
  have hlt : D.marking (e (.inl t)) s = l (P.marking t.val s) := by
    rw [← c.lm t, Scheme.Hom.comp_apply]
  have hrv : D.marking (e (.inr v)) s = r (Q.marking v.val s) := by
    rw [← c.rm v, Scheme.Hom.comp_apply]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hlt]
    exact ⟨P.marking t.val s, rfl⟩
  · rw [hlt]
    rintro ⟨q, hq⟩
    have hmem : P.marking t.val s ∈ l ⁻¹' Set.range r := ⟨q, hq⟩
    rw [hl] at hmem
    exact Set.disjoint_left.mp (P.pairwise_disjoint_range t.property) ⟨s, rfl⟩ hmem
  · rw [hrv]
    exact ⟨Q.marking v.val s, rfl⟩
  · rw [hrv]
    rintro ⟨p, hp⟩
    have hmem : Q.marking v.val s ∈ r ⁻¹' Set.range l := ⟨p, hp⟩
    rw [hr] at hmem
    exact Set.disjoint_left.mp (Q.pairwise_disjoint_range v.property) ⟨s, rfl⟩ hmem

end HodgeAtoms
