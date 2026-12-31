module

public import TauCeti.RingTheory.NovikovSeries.Map
import Mathlib.Algebra.DirectSum.Decomposition
public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion
import all HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion
public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion_public.totalDegreeNovikovPiece
import all HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion_public.totalDegreeNovikovPiece

public noncomputable section

namespace HodgeAtoms.totalDegreeNovikovCompletion

variable {K R M : Type*} [CommRing K] [Ring R] [Algebra K R] [AddCommMonoid M]
variable {energy : M →+ ℝ} {grading : ℤ → Submodule K R} {curveDegree : M →+ ℤ}

/-- The component in the inserted degree recovers the input series. -/
@[simp] theorem component_of (d : ℤ) (f : totalDegreeNovikovPiece energy grading curveDegree d) :
    DirectSum.component K ℤ (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) d
      (DirectSum.of (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) d f) = f :=
  DirectSum.of_eq_same (β := fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) d f

/-- The homogeneous components determine an element of the completion. -/
@[ext] theorem ext {f g : totalDegreeNovikovCompletion energy grading curveDegree}
    (h : ∀ d, DirectSum.component K ℤ (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) d f =
      DirectSum.component K ℤ (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) d g) : f = g :=
  DirectSum.ext_component K h

/-- Summing a single homogeneous insertion yields the underlying Novikov series. -/
@[simp] theorem toSeries_of [SetLike.GradedMonoid grading] (d : ℤ)
    (f : totalDegreeNovikovPiece energy grading curveDegree d) :
    totalDegreeNovikovToSeries energy grading curveDegree
      (DirectSum.of (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) d f) = f.val :=
  DirectSum.coeRingHom_of (totalDegreeNovikovPiece energy grading curveDegree) d f

/-- The component in any degree of zero is zero. -/
@[simp] theorem component_zero [SetLike.GradedMonoid grading] (d : ℤ) :
    DirectSum.component K ℤ (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) d
      (0 : totalDegreeNovikovCompletion energy grading curveDegree) = 0 :=
  map_zero _

open Classical in
/-- An element of the completion maps to the sum of the underlying series of
its homogeneous components over its finite support. -/
theorem toSeries_eq_sum_support [SetLike.GradedMonoid grading]
    (x : totalDegreeNovikovCompletion energy grading curveDegree) :
    totalDegreeNovikovToSeries energy grading curveDegree x =
      ∑ w' ∈ DFinsupp.support x, ((DirectSum.component K ℤ
        (fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) w' x).1) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of x]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun w' _ => toSeries_of w' _)

/-- Summing homogeneous insertions in varying degrees maps to the sum of the
underlying series. -/
theorem toSeries_sum_of [SetLike.GradedMonoid grading] {ι : Type*} (S : Finset ι) (d : ι → ℤ)
    (t : ∀ i, totalDegreeNovikovPiece energy grading curveDegree (d i)) :
    totalDegreeNovikovToSeries energy grading curveDegree
        (∑ i ∈ S, DirectSum.of (fun j => ↥(totalDegreeNovikovPiece energy grading curveDegree j))
          (d i) (t i)) =
      ∑ i ∈ S, (t i).1 := by
  classical
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => toSeries_of (d i) (t i))

/-- Applying `totalDegreeNovikovRestrict f` factors through `totalDegreeNovikovToSeries`. -/
@[simp] theorem restrict_apply {S : Type*} [Ring S] [SetLike.GradedMonoid grading]
    (f : TauCeti.NovikovSeries R M energy →+* S)
    (x : totalDegreeNovikovCompletion energy grading curveDegree) :
    totalDegreeNovikovRestrict energy grading curveDegree f x =
      f (totalDegreeNovikovToSeries energy grading curveDegree x) := by
  rfl

open TauCeti

/-- Mapping coefficients additively within each degree preserves finite total-degree support. -/
theorem map_mem_range {S : Type*} [Ring S] [Algebra K S]
    [SetLike.GradedMonoid grading] (G : ℤ → Submodule K S) [SetLike.GradedMonoid G]
    (φ : R →+ S) (hφ : ∀ d x, x ∈ grading d → φ x ∈ G d)
    (h : ∃ c > (0 : ℝ), ∀ q, energy (AddMonoidHom.id M q) = c * energy q)
    {f : NovikovSeries R M energy}
    (hf : f ∈ (totalDegreeNovikovToSeries energy grading curveDegree).range) :
    NovikovSeries.map (N' := energy) φ (AddMonoidHom.id M) h f ∈
      (totalDegreeNovikovToSeries energy G curveDegree).range := by
  let out := totalDegreeNovikovToSeries energy G curveDegree
  obtain ⟨u, rfl⟩ := RingHom.mem_range.mp hf
  clear hf
  induction u using DirectSum.induction_on with
  | zero => erw [map_zero (totalDegreeNovikovToSeries energy grading curveDegree), map_zero]; exact out.range.zero_mem
  | add a b ha hb =>
    erw [map_add (totalDegreeNovikovToSeries energy grading curveDegree) a b, map_add]
    exact out.range.add_mem ha hb
  | of d a =>
    erw [toSeries_of d a]
    let b := NovikovSeries.map (N' := energy) φ (AddMonoidHom.id M) h a.val
    have hb : b ∈ totalDegreeNovikovPiece energy G curveDegree d := by
      intro q
      have eq : b.coeff q = φ (a.val.coeff q) :=
        NovikovSeries.coeff_map_of_injective φ (AddMonoidHom.id M) h
          (fun _ _ e => e) a.val q
      rw [eq]
      exact hφ _ _ (a.property q)
    exact RingHom.mem_range.mpr ⟨_, toSeries_of (grading := G) (curveDegree := curveDegree) d ⟨b, hb⟩⟩

/-- Shifting all degrees of one coefficient by the degree of a monomial preserves finiteness. -/
theorem single_mem_range [SetLike.GradedMonoid grading] (hG : DirectSum.IsInternal grading)
    (energy : M →+ ℝ) (curveDegree : M →+ ℤ) (q : M) (x : R) :
    NovikovSeries.single q x ∈ (totalDegreeNovikovToSeries energy grading curveDegree).range := by
  let := DirectSum.IsInternal.chooseDecomposition grading hG
  let out := totalDegreeNovikovToSeries energy grading curveDegree
  induction x using DirectSum.Decomposition.inductionOn grading with
  | zero => rw [NovikovSeries.single_zero]; exact out.range.zero_mem
  | add a b ha hb =>
    rw [NovikovSeries.single_add]
    exact out.range.add_mem ha hb
  | @homogeneous d a =>
    have ha : NovikovSeries.single q a.val ∈
        totalDegreeNovikovPiece energy grading curveDegree (d + curveDegree q) := by
      intro t
      by_cases ht : t = q
      · subst t
        rw [NovikovSeries.coeff_single_same, add_sub_cancel_right]
        exact a.property
      · rw [NovikovSeries.coeff_single_of_ne ht]
        exact (grading _).zero_mem
    exact RingHom.mem_range.mpr ⟨_, toSeries_of (grading := grading) (curveDegree := curveDegree) (d + curveDegree q) ⟨_, ha⟩⟩

end HodgeAtoms.totalDegreeNovikovCompletion
