module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.char_unit
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finsupp.Single
public section

open CategoryTheory AlgebraicGeometry TauCeti HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

/-- A single complex torus point detects every nonzero character even
after taking a nonzero natural power. -/
theorem bigJFixed_infinite_label :
    let σ := ULift.{0} (Fin 1)
    let S := Spec (CommRingCat.of ℂ)
    let G := SplitTorus.groupScheme ℂ σ
    let split := (splitTorusOverSpecIso ℂ σ).symm
    ∃ g : Over.mk (𝟙 S) ⟶ G.X, ∀ χ : σ →₀ ℤ, ∀ m : ℕ, m ≠ 0 →
      (Stack.charUnit split χ g).val ^ m = 1 → χ = 0 := by
  intro σ S G split
  let e := Scheme.ΓSpecIso (.of ℂ)
  let u : ℂˣ := Units.mk0 2 (by norm_num)
  obtain ⟨sur, hp⟩ := bigJFixed_charUnit ℂ (Over.mk (𝟙 S))
  obtain ⟨g, hg⟩ := sur.surjective (Units.map e.inv.hom.toMonoidHom u)
  refine ⟨g, fun χ m hm h => ?_⟩
  let n := χ (⟨0⟩ : σ)
  have eq : χ = Finsupp.single (⟨0⟩ : σ) n := by
    apply Finsupp.ext
    intro a
    rw [Subsingleton.elim a (⟨0⟩ : σ), Finsupp.single_eq_same]
  dsimp only at hg
  rw [eq, hp g n, hg, ← map_zpow] at h
  have h' : e.inv.hom ((u ^ n).val ^ m) = e.inv.hom 1 := by
    rw [map_pow, map_one]
    exact h
  have he : ((2 : ℂ) ^ n) ^ m = 1 := by
    have hu := (ConcreteCategory.bijective_of_isIso e.inv).injective h'
    rw [Units.val_zpow_eq_zpow_val] at hu
    exact hu
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_pow, norm_zpow, norm_one, Complex.norm_ofNat, ← zpow_natCast, ← zpow_mul] at hn
  have hz := (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).mp hn
  have hzero := (mul_eq_zero.mp hz).resolve_right (Int.natCast_ne_zero.mpr hm)
  rw [eq, hzero, Finsupp.single_zero]
end HodgeAtoms
