module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import Mathlib.Tactic.Abel
import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Real.Basic

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- A translated effective cone bound gives a single clearing denominator for every
section input. The correction by A handles distinct effective lifts of one numerical
class. Proper energy sublevels then bound the possible input classes. -/
theorem SeidelVariety.exists_denominator_of_section_support
    {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) {H : Type*} [AddCommGroup H] (M : AddSubmonoid H)
    (ord : M →+ EquivariantNumericalCurveGroup Y.over)
    (β σ : EquivariantNumericalCurveGroup Y.over)
    (hdiff : ∃ a b : M, β + σ = ord a - ord b)
    (habs : ∃ A : M, ∀ x y : M, ord x = ord y → A.val + (x.val - y.val) ∈ M)
    (hs : ∀ (q δ t : M) ε, E.IsSectionClass ε (-β + ord q - ord δ - ord t) →
      ∃ d : M, -β + ord q - ord δ - ord t = σ + ord d)
    (wt : M →+ ℝ) (hw : ∀ t, 0 ≤ wt t) (hf : ∀ B, {t | wt t < B}.Finite) :
    ∃ Δ : M, (∀ (q δ t : M) ε, E.IsSectionClass ε (-β + ord q - ord δ - ord t) →
      ∃ p : M, q + Δ = p + δ + t) ∧
      ∀ q δ : M, {t : M | ∃ ε, E.IsSectionClass ε (-β + ord q - ord δ - ord t)}.Finite := by
  obtain ⟨a, b, hab⟩ := hdiff
  obtain ⟨A, hA⟩ := habs
  have clearDen (q δ t : M) ε (he : E.IsSectionClass ε (-β + ord q - ord δ - ord t)) :
      ∃ p : M, q + (b + A) = p + δ + t := by
    obtain ⟨d, hd⟩ := hs q δ t ε he
    have eq : ord (q + b) = ord (a + d + δ + t) := by
      simp only [map_add]
      calc
        ord q + ord b =
            (-β + ord q - ord δ - ord t) + β + ord b + ord δ + ord t := by abel
        _ = (β + σ) + ord b + ord d + ord δ + ord t := by rw [hd]; abel
        _ = _ := by rw [hab]; abel
    let c : M := ⟨_, hA _ _ eq⟩
    refine ⟨a + d + c, Subtype.ext ?_⟩
    simp only [AddSubmonoid.coe_add, c]
    abel
  refine ⟨b + A, clearDen, fun q δ => (hf (wt (q + (b + A)) + 1)).subset ?_⟩
  rintro t ⟨ε, he⟩
  obtain ⟨p, hp⟩ := clearDen q δ t ε he
  change wt t < wt (q + (b + A)) + 1
  rw [hp, map_add wt (p + δ)]
  exact lt_of_le_of_lt (le_add_of_nonneg_left (hw (p + δ))) (lt_add_one _)

end HodgeAtoms
