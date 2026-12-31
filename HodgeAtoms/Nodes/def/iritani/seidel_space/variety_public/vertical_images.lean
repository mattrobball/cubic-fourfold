module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.fibre_points

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory

/-- The involution negating the second coordinate fixes just the two
coordinate points on the base. -/
theorem seidelProjection_eq_of_neg (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] (z : SeidelSpace k Y)
    (he : seidelProjection k Y ((fun _ : Bool => (-1 : ℂˣ)) • z) =
      seidelProjection k Y z) :
    seidelProjection k Y z = Projectivization.mk' ℂ seidelZeroVector ∨
    seidelProjection k Y z = Projectivization.mk' ℂ seidelInfinityVector := by
  have rep : ∃ (v : SeidelVector) (y : Y), seidelMk k v y = z := by
    let _ := cocharacterTwistAction k Y
    obtain ⟨p, hp⟩ := Quotient.exists_rep z
    exact ⟨p.1, p.2, hp⟩
  obtain ⟨v, y, rfl⟩ := rep
  rw [seidelSpaceAction_mk, seidelProjection_mk, seidelProjection_mk] at he
  rw [seidelProjection_mk]
  obtain ⟨s, hs⟩ := (Projectivization.mk'_eq_mk'_iff ℂ _ _).mp he
  have h0 : (s : ℂ) * v.val 0 = v.val 0 := congrArg (fun a : SeidelVector => a.val 0) hs
  have h1 : (s : ℂ) * v.val 1 = (-1 : ℂ) * v.val 1 :=
    congrArg (fun a : SeidelVector => a.val 1) hs
  by_cases hz : v.val 0 = 0
  · have hn : v.val 1 ≠ 0 := by
      intro h
      apply v.property
      funext i
      fin_cases i
      · exact hz
      · exact h
    right
    apply (Projectivization.mk'_eq_mk'_iff ℂ v seidelInfinityVector).mpr
    refine ⟨Units.mk0 (v.val 1) hn, Subtype.ext ?_⟩
    funext i
    change v.val 1 * seidelInfinityVector.val i = v.val i
    fin_cases i
    · exact (congrArg (fun z : ℂ => v.val 1 * z) seidelInfinityVector_val_zero).trans ((mul_zero _).trans hz.symm)
    · exact (congrArg (fun z : ℂ => v.val 1 * z) seidelInfinityVector_val_one).trans (mul_one _)
  · have hone : (s : ℂ) = 1 := mul_right_cancel₀ hz (h0.trans (one_mul _).symm)
    have hz' : v.val 1 = 0 := by
      by_contra hn
      have hbad : (1 : ℂ) = -1 := hone.symm.trans (mul_right_cancel₀ hn h1)
      norm_num at hbad
    left
    apply (Projectivization.mk'_eq_mk'_iff ℂ v seidelZeroVector).mpr
    refine ⟨Units.mk0 (v.val 0) hz, Subtype.ext ?_⟩
    funext i
    change v.val 0 * seidelZeroVector.val i = v.val i
    fin_cases i
    · exact (congrArg (fun z : ℂ => v.val 0 * z) seidelZeroVector_val_zero).trans (mul_one _)
    · exact (congrArg (fun z : ℂ => v.val 0 * z) seidelZeroVector_val_one).trans ((mul_zero _).trans hz'.symm)

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)

/-- An invariant vertical image lies wholly in one of the two end fibres. -/
theorem seidelVerticalImage_subset_end (D : Set (ComplexPoint E.variety.over))
    (ht : letI := E.pointsAction
          ∀ t : Bool → ℂˣ, ∀ z ∈ D, t • z ∈ D)
    (hv : ∀ x ∈ D, ∀ y ∈ D, seidelProjection k (ComplexPoint Y.over) (E.points.symm x) =
      seidelProjection k (ComplexPoint Y.over) (E.points.symm y)) :
    D ⊆ Set.range (fun w => E.points (seidelFibreZero k (ComplexPoint Y.over) w)) ∨
    D ⊆ Set.range (fun w => E.points (seidelFibreInfinity k (ComplexPoint Y.over) w)) := by
  let _ := E.pointsAction
  rcases D.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Or.inl (Set.empty_subset _)
  have he := hv _ (ht (fun _ => -1) z hz) z hz
  change seidelProjection k (ComplexPoint Y.over)
    (E.points.symm (E.points ((fun _ : Bool => (-1 : ℂˣ)) • E.points.symm z))) = _ at he
  rw [E.points.symm_apply_apply] at he
  rcases seidelProjection_eq_of_neg k (ComplexPoint Y.over) _ he with h | h
  · exact Or.inl fun x hx => (mem_range_points_seidelFibreZero_iff E x).mpr
      ((hv x hx z hz).trans h)
  · exact Or.inr fun x hx => (mem_range_points_seidelFibreInfinity_iff E x).mpr
      ((hv x hx z hz).trans h)

end HodgeAtoms
