module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreSum
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.ZMod.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.column_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api

public section

open scoped DirectSum

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

set_option autoImplicit false

/-- Let the coefficients of the entries `a i` be the coordinates, in linearly independent
homogeneous classes `b i`, of the values of a homogeneous member of a positive loop module of
weight `w`. Then the entry `a i` is homogeneous: its degree is `w` minus the degree of `b i`, and
its parity is that degree corrected by the parity `e` of the Laurent exponents. -/
theorem column_entry_mem_grading {F L J M B 𝓡 K : Type} [TopologicalSpace F] [Ring 𝓡]
    {allowed : L × ℤ → Prop} {weight : L × ℤ → ℤ} {bulk : J → ℤ} {w : ℤ}
    {v : (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)}
    (hv : v ∈ fourierTargetPositivePiece F L J allowed weight bulk w)
    (grading : ℤ × ZMod 2 → Submodule ℤ 𝓡) (cf : M → B → ℕ → ℤ → 𝓡 → ℂ)
    (cd : M → ℤ) (bd : B → ℤ) (bp : B → ZMod 2) (du : ℤ)
    (hgr : ∀ u x, x ∈ grading u ↔ ∀ β ν z k, cf β ν z k x ≠ 0 →
      cd β + bd ν + 2 * (z : ℤ) + k * du = u.1 ∧ bp ν = u.2)
    (hcd : ∀ β, Even (cd β)) (hbp : ∀ ν, ((bd ν : ℤ) : ZMod 2) = bp ν)
    (exponent : B → J →₀ ℕ)
    (hbd : ∀ ν, (exponent ν).sum (fun j e => (e : ℤ) * bulk j) = bd ν)
    [Fintype K] (b : K → OrdinaryCohomologyRing F ℂ) (hlin : LinearIndependent ℂ b)
    (deg : K → ℕ) (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α)
    (s : B → ℤ) (hs : ∀ ν, s ν ≠ 0) (e : ZMod 2) (a : K → 𝓡)
    (hcol : ∀ β ν z k, (∃ i, cf β ν z k (a i) ≠ 0) → ∃ l : L × ℤ,
      weight l = cd β + k * du ∧ ((k * du : ℤ) : ZMod 2) = e ∧
        (v l (exponent ν)).coeff z = s ν • ∑ i, cf β ν z k (a i) • b i) (i : K) :
    a i ∈ grading (w - deg i, ((w - deg i : ℤ) : ZMod 2) - e) := by
  refine (hgr _ _).2 fun β ν z k hne => ?_
  obtain ⟨l, hl, he, hc⟩ := hcol β ν z k ⟨i, hne⟩
  have h := weight_of_coordinate_ne_zero hv b hlin deg hb (fun i => cf β ν z k (a i)) (s ν) (hs ν)
    l (exponent ν) z hc i hne
  rw [hl, hbd] at h
  refine ⟨by dsimp only; omega, ?_⟩
  have h1 : (w - deg i : ℤ) = cd β + k * du + bd ν + 2 * (z : ℤ) := by omega
  have h2 : ((cd β : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (hcd β).two_dvd
  have h3 : ((2 * (z : ℤ) : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (dvd_mul_right _ _)
  dsimp only
  rw [h1, Int.cast_add, Int.cast_add, Int.cast_add, h2, he, hbp, h3]
  ring

/-- A sum over a fibre with at most one nonzero term is this term. -/
theorem fibreSum_eq_single {H G N : Type*} [AddCommMonoid N] (p : H → G) (f : H → N) {α : G} {x : H}
    (hx : p x = α) (h : ∀ y, p y = α → f y ≠ 0 → y = x) :
    SourceMapInjective.fibreSum p f α = f x := by
  classical
  rw [SourceMapInjective.fibreSum,
    finsum_eq_single (fun β => ∑ᶠ (_ : β ∈ {β | p β = α}), f β) x fun y hy => ?_]
  · exact finsum_eq_if.trans (ite_eq_left hx)
  · refine finsum_eq_if.trans ?_
    split_ifs with h1
    · exact by_contra fun h2 => hy (h y h1 h2)
    · rfl

/-- The columns of the blowup projection, read after the substitution of the chamber variables:
the coefficients of the entries of a column are homogeneous for the grading of the completion. -/
theorem chamber_column_entry_mem_grading {F L J M B 𝓡 K : Type} [TopologicalSpace F] [Ring 𝓡]
    {C : Set L} {chamber : L × ℤ → Prop} (hchamber : ∀ l, chamber l ↔ l.1 ∈ C ∧ l.2 = 0)
    {weight : L × ℤ → ℤ} {bulk : J → ℤ} {w : ℤ}
    {v : (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)}
    (hv : v ∈ fourierTargetPositivePiece F L J chamber weight bulk w)
    (grading : ℤ × ZMod 2 → Submodule ℤ 𝓡) (cf : M → B → ℕ → ℤ → 𝓡 → ℂ)
    (cd : M → ℤ) (bd : B → ℤ) (bp : B → ZMod 2) (du : ℤ)
    (hgr : ∀ u x, x ∈ grading u ↔ ∀ β ν z k, cf β ν z k x ≠ 0 →
      cd β + bd ν + 2 * (z : ℤ) + k * du = u.1 ∧ bp ν = u.2)
    (hcd : ∀ β, Even (cd β)) (hbp : ∀ ν, ((bd ν : ℤ) : ZMod 2) = bp ν)
    (exponent : B → J →₀ ℕ)
    (hbd : ∀ ν, (exponent ν).sum (fun j e => (e : ℤ) * bulk j) = bd ν)
    [Fintype K] (b : K → OrdinaryCohomologyRing F ℂ) (hlin : LinearIndependent ℂ b)
    (deg : K → ℕ) (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α)
    (s : B → ℤ) (hs : ∀ ν, s ν ≠ 0)
    (sub : L → L × ℤ) (hsub : Function.Injective sub) (val : M → L)
    (hweight : ∀ x β k, sub x = (val β, k) → weight (x, 0) = cd β + k * du)
    (heven : ∀ x, Even (weight (x, 0))) (a : K → 𝓡)
    (ha : ∀ aT, FourierCoefficientReindex (fun l : L × ℤ => sub l.1) v aT →
      ∀ β ν z k, (aT (val β, k) (exponent ν)).coeff z = s ν • ∑ i, cf β ν z k (a i) • b i)
    (i : K) : a i ∈ grading (w - deg i, ((w - deg i : ℤ) : ZMod 2)) := by
  obtain ⟨aT, haT, hsupp⟩ := exists_reindex_of_chamber C sub hsub v fun l m hne =>
    (hchamber l).1 (support_of_mem_fourierTargetPositivePiece hv l m hne).1
  have h := column_entry_mem_grading hv grading cf cd bd bp du hgr hcd hbp exponent hbd b hlin
    deg hb s hs 0 a (fun β ν z k ⟨i, hi⟩ => ?_) i
  · rwa [sub_zero] at h
  have hc := ha aT haT β ν z k
  have hne : aT (val β, k) (exponent ν) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hc
    rw [← Int.cast_smul_eq_zsmul ℂ] at hc
    exact hi (Fintype.linearIndependent_iff.1 hlin (fun i => cf β ν z k (a i))
      ((smul_eq_zero.1 hc.symm).resolve_left (Int.cast_ne_zero.2 (hs ν))) i)
  obtain ⟨x, -, hx, -⟩ := hsupp _ _ hne
  have hw := hweight x β k hx
  refine ⟨(x, 0), hw, ?_, ?_⟩
  · refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (Even.two_dvd ?_)
    have h1 : k * du = weight (x, 0) - cd β := by omega
    rw [h1]
    exact (heven x).sub (hcd β)
  · rw [← hc, ← hx, fourierCoefficientReindex_eq_fibreSum haT,
      fibreSum_eq_single (x := (x, (0 : ℤ))) _ _ rfl fun l hl h3 => ?_]
    exact Prod.ext (hsub hl)
      ((hchamber l).1 (support_of_mem_fourierTargetPositivePiece hv l _ h3).1).2

end HodgeAtoms
