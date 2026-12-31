module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.finsum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.monomial
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.low_loop_powers
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.basis_column

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- A primary solution is the signed convolution of its zeroth loop mode
with the columns of the fundamental solution. -/
theorem ordinaryFourierSolutionValue_primary_convolution
    (Y : SmoothProjectiveComplexVariety)
    {L J K : Type} [AddCommGroup L] [LinearOrder J] [Fintype K] [Nonempty K]
    (θ : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (ch : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (col : K → L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hc : ∀ i, OrdinaryFourierSolutionValue Y θ exponent ch τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b i) else 0) (col i))
    (δ : K → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (δ i) x)
    (hex : exponent 0 = 0) (hch : ch 0 = 1)
    (v : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hv : ∀ l m, v l m ≠ 0 → ∀ j, Odd (θ j) → m j ≤ 1)
    (hfin : ∀ l m, {s : L × (J →₀ ℕ) | ∃ (d : effectiveNumericalCurveClasses Y.structureMap)
      (ps : List (L × (J →₀ ℕ))), v s.1 s.2 ≠ 0 ∧ (∀ p ∈ ps, τ p.1 p.2 ≠ 0) ∧
      exponent d + (s.1 + (ps.map Prod.fst).sum) = l ∧ s.2 + (ps.map Prod.snd).sum = m}.Finite)
    (ho : OrdinaryFourierSolutionValue Y θ exponent ch τ (fun l m => Polynomial.C (v l m)) out) :
    let sign (u m : J →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
      bulkKoszulSign θ (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    (∀ l m, out l m 0 = v l m) ∧
    ∀ l m z, out l m z = ∑ᶠ s : L × (J →₀ ℕ), sign s.2 m •
      (∑ i, b.repr (out s.1 s.2 0) i • col i (l - s.1) (m - s.2) z) := by
  intro sign
  let T := L × (J →₀ ℕ)
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let input (s : T) (l : L) (m : J →₀ ℕ) : Polynomial H :=
    if s = (l,m) then Polynomial.C (v s.1 s.2) else 0
  let image (s : T) (l : L) (m : J →₀ ℕ) (z : ℤ) : H :=
    sign s.2 m • (∑ i, b.repr (v s.1 s.2) i • col i (l - s.1) (m - s.2) z)
  have hdiag (s : T) (l : L) (m : J →₀ ℕ) :
      sign s.2 m • (if l - s.1 = 0 ∧ m - s.2 = 0 then v s.1 s.2 else 0) =
        if s = (l,m) then v s.1 s.2 else 0 := by
    by_cases hs : s = (l,m)
    · subst s
      by_cases h : v l m = 0
      · simp [h]
      have hgood := hv l m h
      have hsign : sign m m = 1 := by
        unfold sign
        rw [if_pos ⟨le_rfl, hgood⟩, tsub_self, Finsupp.toMultiset_zero, Multiset.sort_zero,
          List.append_nil, bulkKoszulSign_sort_get]
      simp only [hsign, sub_self, tsub_self, and_self, ite_true, one_smul]
    rw [if_neg hs]
    by_cases hu : s.2 ≤ m
    · have hne : ¬ (l - s.1 = 0 ∧ m - s.2 = 0) := by
        rintro ⟨hl, hm⟩
        exact hs (Prod.ext (sub_eq_zero.mp hl).symm (le_antisymm hu (tsub_eq_zero_iff_le.mp hm)))
      rw [if_neg hne, smul_zero]
    · simp [sign, hu]
  have hsol (s : T) : OrdinaryFourierSolutionValue Y θ exponent ch τ (input s) (image s) := by
    have h := ordinaryFourierSolutionValue_basis_column Y θ exponent ch τ b col hc (v s.1 s.2)
    have hm := ordinaryFourierSolutionValue_monomial_mul Y θ exponent ch τ s.2 h
    have ht := ordinaryFourierSolutionValue_shift Y θ exponent ch τ s.1 hm
    have hi : (fun l m => sign s.2 m •
        (if l - s.1 = 0 ∧ m - s.2 = 0 then Polynomial.C (v s.1 s.2) else 0)) = input s := by
      funext l m
      have he := congrArg Polynomial.C (hdiag s l m)
      simp only [input, apply_ite Polynomial.C, map_zero, map_zsmul] at he ⊢
      exact he
    rw [← hi]
    exact ht
  have hsum := ordinaryFourierSolutionValue_finsum Y θ exponent ch τ input image hsol
    (fun l m => (Set.finite_singleton (l,m)).subset (by
      intro s hs
      by_contra hn
      exact hs (if_neg hn)))
    (fun l m => (hfin l m).subset (by
      rintro s ⟨d,x,n,ps,hs,hps,hl,hm⟩
      by_cases he : s = (x,n)
      · subst s
        exact ⟨d, ps, fun h => hs (by simp [input, h]), hps, hl, hm⟩
      · exact (hs (if_neg he)).elim))
  have hi : (fun l m => ∑ᶠ s, input s l m) = (fun l m => Polynomial.C (v l m)) := by
    funext l m
    rw [finsum_eq_single _ (l,m) (fun s hs => if_neg hs)]
    simp [input]
  rw [hi] at hsum
  have hout := ordinaryFourierSolutionValue_out_unique Y θ exponent ch b δ hb τ _ ho hsum
  have hzero (l : L) (m : J →₀ ℕ) : out l m 0 = v l m := by
    have him (s : T) : image s l m 0 = if s = (l,m) then v s.1 s.2 else 0 := by
      have hz := ordinaryFourierSolutionValue_loop_zero Y θ exponent hex ch hch τ (v s.1 s.2) _
        (ordinaryFourierSolutionValue_basis_column Y θ exponent ch τ b col hc (v s.1 s.2))
        (l - s.1) (m - s.2)
      dsimp only [image]
      rw [hz, hdiag]
    rw [hout]
    simp only [him]
    rw [finsum_eq_single _ (l,m) (fun s hs => if_neg hs), if_pos rfl]
  refine ⟨hzero, fun l m z => ?_⟩
  simp only [hzero]
  exact congrFun (congrFun (congrFun hout l) m) z
end HodgeAtoms
