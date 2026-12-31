module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.def.iritani.descendant_matrix_evaluation.loop_product_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_matrix_convolution

public noncomputable section
open scoped Classical
namespace HodgeAtoms

/-- Project the polynomial convolution to any row of the target basis. The Laurent
polynomial support bound allows the coordinate map to pass through the whole sum. -/
theorem slice_source_convolution {K IX Λ HX HY : Type}
    [Fintype K] [LinearOrder K] [Fintype IX] [AddCommGroup Λ]
    [Ring HX] [Algebra ℂ HX] [Ring HY] [Algebra ℂ HY]
    (p : K → ZMod 2) (DX : AddSubmonoid Λ) (e : DX →+ ℝ)
    (deg : K → ℤ) (hp : ∀ t, Odd (deg t) ↔ p t = 1)
    (δ : K → ℕ) (pick : IX → K)
    (base : Module.Basis IX ℂ HX) (bXt : Module.Basis K ℂ HY) :
    let R := TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))) _ e
    let L := Λ × ℤ
    let coef (x : R) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let get (x : R) (l : L) (u : K →₀ ℕ) : LaurentPolynomial ℂ :=
      if h : l.1 ∈ DX then ((x.coeff ⟨l.1,h⟩).coeff u).coeff l.2 else 0
    ∀ Ψ B' : Matrix K K R,
    (∀ i j d m k z, z ≠ 0 → coef (B' i j) d m k z = 0) →
    (∀ (i : IX) (j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef (Ψ (pick i) j) d m k z ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = (δ (pick i) : ZMod 2) + (δ j : ZMod 2)) →
    let entry (i : IX) (j : K) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hd : l.1 ∈ DX then
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ (pick i)) *
          (((((Ψ (pick i) j).coeff ⟨l.1,hd⟩).coeff m).coeff l.2).coeff n) else 0
    let sign (u m : K →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
      bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    ∀ (v : K → L → (K →₀ ℕ) → Polynomial HX),
      (∀ j l m n, (v j l m).coeff n = ∑ i : IX, entry i j l m n • base i) →
    ∀ (j : K) (c : ℂ) (src : L → (K →₀ ℕ) → Polynomial HY),
    (∀ t l u, bXt.repr ((src l u).coeff 0) t =
      c * ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ t) * (get (B' t j) l u).coeff 0)) →
    ∀ (i : IX) (d : DX) (m : K →₀ ℕ) (k : ℤ) (w : ℕ), TauCeti.OddSquarefree p m →
      base.repr ((∑ᶠ t : L × (K →₀ ℕ), sign t.2 m •
        ∑ u, bXt.repr ((src t.1 t.2).coeff 0) u • v u (((d.val,k) : L) - t.1) (m - t.2)).coeff w) i =
        c *
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ (pick i)) * coef ((Ψ * B') (pick i) j) d m k w) := by
  intro R L coef get Ψ B' hloop hpar entry sign v hv j c src hs i d m k w hm
  let U := L × (K →₀ ℕ)
  let term (t : U) := sign t.2 m • ∑ u, bXt.repr ((src t.1 t.2).coeff 0) u •
    v u (((d.val,k) : L) - t.1) (m - t.2)
  have hvzero (u : K) (l : L) (n : K →₀ ℕ)
      (hh : ∀ q : IX, get (Ψ (pick q) u) l n = 0) : v u l n = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro t
    rw [hv, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hhq := hh q
    by_cases hl : l.1 ∈ DX
    · simp only [get, dite_eq_left hl] at hhq
      simp [entry,hl,hhq]
    · simp [entry,hl]
  have hfs : Function.HasFiniteSupport term := by
    refine (Set.finite_iUnion (fun q : IX => Set.finite_iUnion (fun t : K =>
      descendantLoop_product_support p DX e (Ψ (pick q) t) (B' t j) d m k))).subset ?_
    intro x hx
    change term x ≠ 0 at hx
    by_contra hout
    apply hx
    by_cases hm' : x.2 ≤ m
    · refine congrArg (fun z : Polynomial HX => sign x.2 m • z)
        (Finset.sum_eq_zero fun t _ => ?_) |>.trans (smul_zero _)
      rw [hs]
      by_cases h0 : get (B' t j) x.1 x.2 = 0
      · simp [h0]
      · rw [hvzero,smul_zero]
        intro q
        exact by_contra fun hn => hout (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨t,hm',hn,h0⟩⟩)
    · simp [term,sign,hm']
  let ev : Polynomial HX →+ ℂ :=
    { toFun := fun z => base.repr (z.coeff w) i
      map_zero' := by simp
      map_add' := by intro u v; rw [Polynomial.coeff_add,map_add,Finsupp.add_apply] }
  have hconv := loop_matrix_convolution p DX e deg hp δ Ψ B' hloop (pick i) j d m k w hm c
  dsimp only at hconv
  have hh := hconv (by
    intro u l n hn
    by_cases hl : l.1 ∈ DX
    · rw [dite_eq_left hl] at hn
      exact hpar i u _ n _ _ hn
    · simp [hl] at hn)
  rw [dite_eq_left d.property] at hh
  change ev (∑ᶠ t, term t) = _
  rw [map_finsum ev hfs]
  refine Eq.trans ?_ hh
  refine finsum_congr fun t => ?_
  unfold term
  rw [map_zsmul,zsmul_eq_mul,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  change base.repr ((_ • _ : Polynomial HX).coeff w) i = _
  rw [AddMonoidAlgebra.coeff_smul_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,hv]
  rw [Module.Basis.repr_sum_self,hs]
  simp only [get,entry]
  split <;> split <;> simp [*]
  exact Or.inl rfl

end HodgeAtoms
