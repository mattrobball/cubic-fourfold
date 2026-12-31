module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.novikov_coeff_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.loop_left_deriv_chain
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

theorem matrixCurveWeight_conjugate_chain
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (μ : D →+ ℂ)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (σ : 𝒮(p, e, A∞) →+* 𝒮(p, e, A∞))
    (hσ : ∀ f, IsLoopBulkSubstitution p e u f (σ f))
    (D_L : K → 𝒮(p, e, A∞) →ₗ[A∞] 𝒮(p, e, A∞))
    (hDL : ∀ (a : K) (x : 𝒮(p, e, A∞)) (d : D),
      (D_L a x).coeff d =
        if p a = 1 then
          SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
            (SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
        else SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
    (Aθ Φθ ΨW : Matrix K K (𝒮(p, e, A∞)))
    (hAθ_unit : IsUnit Aθ)
    (hAθ_hom : ∀ i j d m, (((Aθ i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j)
    (hΦθ_hom : ∀ i j d m, (((Φθ i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j)
    (hΨW : ∀ i j, IsLoopBulkSubstitution p e u ((Φθ * Ring.inverse Aθ) i j) (ΨW i j))
    (MY_div MXZ_div C_div : Matrix K K (𝒮(p, e, A∞)))
    (MY_slice MXZ_slice C_mat : K → Matrix K K (𝒮(p, e, A∞))) :
    let ι : ℂ →+* A∞ :=
      (HahnSeries.C : LaurentPolynomial ℂ →+* A∞).comp (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
    let Dμ := eulerWeightOp p e ι (μ.comp (AddMonoidHom.fst _ (K →₀ ℕ)))
    let zS : A∞ := HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1)
    let E (M : Matrix K K (𝒮(p, e, A∞))) : Matrix K K (𝒮(p, e, A∞)) :=
      fun i j => zS • Dμ (M i j)
    let D_mat (a : K) (M : Matrix K K (𝒮(p, e, A∞))) : Matrix K K (𝒮(p, e, A∞)) :=
      fun i j => (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (M i j))
    (E Aθ + MY_div * Aθ = Aθ * C_div) →
    (E Φθ + MXZ_div * Φθ = Φθ * C_div) →
    (∀ a, D_mat a Aθ + MY_slice a * Aθ = Aθ * C_mat a) →
    (∀ a, D_mat a Φθ + MXZ_slice a * Φθ = Φθ * C_mat a) →
    ∃ V : K → 𝒮(p, e, A∞),
      (∀ i d m, ((V i).coeff d).coeff m =
        HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
          (((u i).coeff d).coeff m)) ∧
      (∀ i j d m, (((ΨW i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j) ∧
      let J : K → Matrix K K (𝒮(p, e, A∞)) := fun a => Matrix.diagonal fun i =>
        (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • Dμ (V a)
      E ΨW + (MXZ_div.map σ + ∑ a : K, J a * (MXZ_slice a).map σ) * ΨW =
        ΨW * (MY_div.map σ + ∑ a : K, J a * (MY_slice a).map σ) := by
  intro ι Dμ zS E D_mat hDivA hDivΦ hBulkA hBulkΦ
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain ⟨D_L', hDL'_apply, -, hDL'_mul, hDL'_const, hDL'_X⟩ :=
    exists_novikovLeftDeriv (A := A∞) p e hpos hfin
  have hDL_eq : ∀ a f, D_L a f = D_L' a f := fun a f =>
    NovikovSeries.ext fun d => (hDL a f d).trans (hDL'_apply a f d).symm
  obtain ⟨V, hV_coeff, hV0, hVpar, hσ_smul, hσ_par, -⟩ :=
    loopBulkSubstitution_leftDeriv p e hpos hfin u hu hpar σ hσ D_L hDL
  -- Lift `hσ` to `NovikovSuperSubstitution p e V f (σ f)` over `A∞`.
  have h2A : ∀ x : A∞, x + x = 0 → x = 0 := by
    intro x hx
    refine HahnSeries.ext (funext fun k => ?_)
    apply LaurentPolynomial.ext; intro z
    have h := congrArg (fun y : A∞ => (y.coeff k).coeff z) hx
    rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    exact add_self_eq_zero.mp h
  have hσ_sub : ∀ f, NovikovSuperSubstitution p e V f (σ f) := by
    let emb : LaurentSeries ℂ →+* A∞ :=
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
    obtain ⟨φ, hc, hsingle⟩ := novikovSuper_coeff_map p e emb
    have hV_eq_φ : ∀ i, V i = φ (u i) := fun i =>
      NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
        (hV_coeff i d m).trans (hc (u i) d m).symm)
    intro f
    have hrow := (loopBulkSubstitution_iff_rowSum p e hpos hfin u hu f (σ f)).mp (hσ f)
    have hw (t : D × (K →₀ ℕ)) (d : D) (m : K →₀ ℕ) :
        ((NovikovSeries.single t.1 1 *
          (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m =
        emb (((NovikovSeries.single t.1 1 *
          (List.map (fun i => u i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m) := by
      rw [← hc, map_mul, hsingle, map_list_prod, List.map_map]
      simp only [Function.comp_def, map_pow, hV_eq_φ]
    rw [NovikovSuperSubstitution_def]
    intro d m
    have hfin_m := novikovSuper_monomials_finite hpos hfin V hV0 d m
    refine ⟨hfin_m.subset fun t ht h0 => ht (by show _ * _ = _; rw [h0, mul_zero]), ?_⟩
    rw [hrow d m]
    let N := (novikovSuper_monomials_finite hpos hfin u hu d m).toFinset
    have hsub : Function.support (fun t : D × (K →₀ ℕ) => (f.coeff t.1).coeff t.2 *
        ((NovikovSeries.single t.1 1 *
          (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m) ⊆ N := by
      intro t ht
      rw [Function.mem_support] at ht
      refine (Set.Finite.mem_toFinset _).mpr fun h0 => ht ?_
      rw [hw t d m, h0, map_zero, mul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hw t d m, mul_comm]
  -- Basic sign and scalar algebra helpers on `𝒮(p, e, A∞)`.
  have hu_zero : ∀ w : ℤˣ, w • (0 : 𝒮(p, e, A∞)) = 0 := by
    intro w; rcases Int.units_eq_one_or w with rfl | rfl <;> simp
  have hu_add : ∀ (w : ℤˣ) (x y : 𝒮(p, e, A∞)), w • (x + y) = w • x + w • y := by
    intro w x y; rcases Int.units_eq_one_or w with rfl | rfl <;> simp [add_comm]
  have hu_sum : ∀ (w : ℤˣ) (s : Finset K) (f : K → 𝒮(p, e, A∞)),
      w • (∑ k ∈ s, f k) = ∑ k ∈ s, w • f k := by
    intro w s f; rcases Int.units_eq_one_or w with rfl | rfl <;> simp [Finset.sum_neg_distrib]
  have hu_mulL : ∀ (w : ℤˣ) (x y : 𝒮(p, e, A∞)), (w • x) * y = w • (x * y) := by
    intro w x y
    rcases Int.units_eq_one_or w with rfl | rfl
    · simp
    · simp only [Units.neg_smul, one_smul]; exact neg_mul x y
  have hu_mulR : ∀ (w : ℤˣ) (x y : 𝒮(p, e, A∞)), x * (w • y) = w • (x * y) := by
    intro w x y
    rcases Int.units_eq_one_or w with rfl | rfl
    · simp
    · simp only [Units.neg_smul, one_smul]; exact mul_neg x y
  -- Twist on `𝒮(p, e, A∞)`.
  let twN (x : 𝒮(p, e, A∞)) : 𝒮(p, e, A∞) :=
    { coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (x.coeff d)
      finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
        ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ }
  have htwN_coeff : ∀ x d m, ((twN x).coeff d).coeff m =
      ((-1 : ℤˣ) ^ oddDegree p m) • ((x.coeff d).coeff m) := by
    intro x d m
    show (SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (x.coeff d)).coeff m = _
    rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply]
  have htwN_mul : ∀ x y, twN (x * y) = twN x * twN y := by
    intro x y
    refine NovikovSeries.ext fun d => ?_
    let s := (finite_add_eq_of_energy hpos hfin d).toFinset
    have hs (q : D × D) : q ∈ s ↔ q.1 + q.2 = d := Set.Finite.mem_toFinset _
    change SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((x * y).coeff d) =
      (twN x * twN y).coeff d
    rw [NovikovSeries.coeff_mul_eq_sum (s := s) (fun q hq => (hs q).mp hq)
        (fun a b hab _ _ => (hs (a, b)).mpr hab),
      NovikovSeries.coeff_mul_eq_sum (s := s) (fun q hq => (hs q).mp hq)
        (fun a b hab _ _ => (hs (a, b)).mpr hab),
      map_sum]
    exact Finset.sum_congr rfl fun q _ => map_mul _ _ _
  have htwN_add : ∀ x y, twN (x + y) = twN x + twN y := fun x y =>
    NovikovSeries.ext fun d => map_add _ _ _
  have htwN_zero : twN 0 = 0 := NovikovSeries.ext fun d => map_zero _
  have htwN_one : twN 1 = 1 := NovikovSeries.ext fun d => by
    show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((1 : 𝒮(p, e, A∞)).coeff d) = _
    by_cases hd : d = 0
    · subst hd; rw [NovikovSeries.coeff_one, ite_eq_left rfl, map_one]
    · rw [NovikovSeries.coeff_one, ite_eq_right hd, map_zero]
  -- Scalar curve-weight chain rule: `Dμ (σ f) = σ (Dμ f) + ∑ a, Dμ (V a) * σ (D_L a f)`.
  have hDμ_Vpar : ∀ a d m, (((Dμ (V a)).coeff d).coeff m) ≠ 0 →
      (oddDegree p m : ZMod 2) = p a := by
    intro a d m hne
    rw [eulerWeightOp_coeff] at hne
    exact hVpar a d m (right_ne_zero_of_mul hne)
  have hσ_curve : ∀ f : 𝒮(p, e, A∞),
      Dμ (σ f) = σ (Dμ f) + ∑ a : K, Dμ (V a) * σ (D_L a f) := by
    obtain ⟨hs, hq⟩ := novikovSuper_relations_of_parity hpos hfin h2A hVpar
    obtain ⟨σ₀, hσ₀, -, hσ₀_mon, hσ₀_fd⟩ :=
      novikovSuperSubstitution_ringHom hpos hfin V hV0 hs hq
    have hσ_eq : ∀ f, σ f = σ₀ f := by
      intro f
      refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
      have h1 := ((NovikovSuperSubstitution_def _ _ _ _ _).mp (hσ_sub f) d n).2
      have h2' := ((NovikovSuperSubstitution_def _ _ _ _ _).mp (hσ₀ f) d n).2
      exact h1.trans h2'.symm
    have hσ_mon : ∀ t : D × (K →₀ ℕ),
        σ (NovikovSeries.single t.1 (SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) t.2 1)) =
          NovikovSeries.single t.1 1 *
            (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod := fun t => by
      rw [hσ_eq]; exact hσ₀_mon t
    have hσ_fd : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, A∞),
        (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          ((σ f).coeff d).coeff n = ((σ f').coeff d).coeff n := fun d n => by
      obtain ⟨s, h⟩ := hσ₀_fd d n
      exact ⟨s, fun f f' hf => by rw [hσ_eq, hσ_eq]; exact h f f' hf⟩
    have hDL_fd : ∀ (a : K) (d : D) (n : K →₀ ℕ),
        ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, A∞),
          (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
            ((D_L a f).coeff d).coeff n = ((D_L a f').coeff d).coeff n := by
      intro a d n
      refine ⟨{(d, n + Finsupp.single a 1)}, fun f f' hf => ?_⟩
      have hval := hf (d, n + Finsupp.single a 1) (Finset.mem_singleton_self _)
      rw [hDL a f d, hDL a f' d]
      by_cases ha : p a = 1
      · rw [ite_eq_left ha, ite_eq_left ha, SuperMvPowerSeries.coeff_twist,
          SuperMvPowerSeries.coeff_twist, SuperMvPowerSeries.coeff_pderiv,
          SuperMvPowerSeries.coeff_pderiv, hval]
      · rw [ite_eq_right ha, ite_eq_right ha, SuperMvPowerSeries.coeff_pderiv,
          SuperMvPowerSeries.coeff_pderiv, hval]
    have hDμ_single : ∀ (d : D) (y : SuperMvPowerSeries p (AlgHom.id A∞ A∞)),
        Dμ (NovikovSeries.single d y) = ι (μ d) • NovikovSeries.single d y := by
      intro d y
      refine NovikovSeries.ext fun d' => SuperMvPowerSeries.ext (funext fun m => ?_)
      rw [eulerWeightOp_coeff, NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, smul_eq_mul]
      by_cases hd : d' = d
      · subst hd; rfl
      · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero, mul_zero, mul_zero]
    let DμLin : 𝒮(p, e, A∞) →ₗ[A∞] 𝒮(p, e, A∞) :=
      { toFun := Dμ
        map_add' := map_add Dμ
        map_smul' := fun c f => by
          refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
          change ((Dμ (c • f)).coeff d).coeff m = ((c • Dμ f).coeff d).coeff m
          rw [eulerWeightOp_coeff, NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
            NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, eulerWeightOp_coeff,
            smul_eq_mul, smul_eq_mul, mul_left_comm] }
    let σLin : 𝒮(p, e, A∞) →ₗ[A∞] 𝒮(p, e, A∞) :=
      { toFun := σ
        map_add' := map_add σ
        map_smul' := fun c f => hσ_smul c f }
    let mulL (x : 𝒮(p, e, A∞)) : 𝒮(p, e, A∞) →ₗ[A∞] 𝒮(p, e, A∞) :=
      { toFun := fun f => x * f
        map_add' := mul_add x
        map_smul' := fun c f => by
          rw [RingHom.id_apply, (novikovSuper_smul_eq_mul c f).2,
            (novikovSuper_smul_eq_mul c (x * f)).2, mul_assoc] }
    let LHS : 𝒮(p, e, A∞) →ₗ[A∞] 𝒮(p, e, A∞) := DμLin.comp σLin
    let RHS : 𝒮(p, e, A∞) →ₗ[A∞] 𝒮(p, e, A∞) :=
      σLin.comp DμLin + ∑ a : K, (mulL (Dμ (V a))).comp (σLin.comp (D_L a))
    have hRHS_apply : ∀ f, RHS f = σ (Dμ f) + ∑ a : K, Dμ (V a) * σ (D_L a f) := fun f => by
      simp [RHS, DμLin, σLin, mulL]
    have hLHS_fd : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, A∞),
        (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          ((LHS f).coeff d).coeff n = ((LHS f').coeff d).coeff n := by
      intro d n
      obtain ⟨s, hs'⟩ := hσ_fd d n
      refine ⟨s, fun f f' hf => ?_⟩
      change ((Dμ (σ f)).coeff d).coeff n = ((Dμ (σ f')).coeff d).coeff n
      rw [eulerWeightOp_coeff, eulerWeightOp_coeff, hs' f f' hf]
    have hRHS_fd : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, A∞),
        (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          ((RHS f).coeff d).coeff n = ((RHS f').coeff d).coeff n := by
      intro d n
      obtain ⟨s0, hs0⟩ := hσ_fd d n
      have hterm : ∀ a : K, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, A∞),
          (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
            (((Dμ (V a) * σ (D_L a f)).coeff d).coeff n) =
            (((Dμ (V a) * σ (D_L a f')).coeff d).coeff n) := by
        intro a
        obtain ⟨s1, hs1⟩ := novikovSuper_mul_finitelyDetermined hpos hfin (Dμ (V a)) d n
        choose A1 hA1 using hσ_fd
        choose A2 hA2 using hDL_fd a
        refine ⟨s1.biUnion (fun t => (A1 t.1 t.2).biUnion fun r => A2 r.1 r.2), fun f f' hf => ?_⟩
        refine (hs1 (σ (D_L a f)) (σ (D_L a f')) fun t ht => ?_).1
        refine hA1 t.1 t.2 (D_L a f) (D_L a f') fun r hr => ?_
        exact hA2 r.1 r.2 f f' fun q hq =>
          hf q (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨r, hr, hq⟩⟩)
      choose Sa hSa using hterm
      refine ⟨s0 ∪ Finset.univ.biUnion Sa, fun f f' hf => ?_⟩
      rw [hRHS_apply f, hRHS_apply f', NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
        NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
        NovikovSeries.coeff_sum, superCoeff_sum, NovikovSeries.coeff_sum, superCoeff_sum]
      congr 1
      · refine hs0 (Dμ f) (Dμ f') fun t ht => ?_
        rw [eulerWeightOp_coeff, eulerWeightOp_coeff, hf t (Finset.mem_union_left _ ht)]
      · refine Finset.sum_congr rfl fun a _ =>
          hSa a f f' fun t ht =>
            hf t (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ht⟩))
    have htw_X : ∀ j : K,
        twN (NovikovSeries.single (0 : D) (SuperMvPowerSeries.X p (AlgHom.id A∞ A∞) j)) =
        (if p j = 1 then (-1 : ℤˣ) else 1) •
          NovikovSeries.single (0 : D) (SuperMvPowerSeries.X p (AlgHom.id A∞ A∞) j) := by
      intro j
      refine NovikovSeries.ext fun d => ?_
      show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
        ((NovikovSeries.single (0 : D) (SuperMvPowerSeries.X p (AlgHom.id A∞ A∞) j) : 𝒮(p, e, A∞)).coeff d) = _
      by_cases hd : d = 0
      · subst hd
        rw [NovikovSeries.coeff_single_same]
        rcases hz2 (p j) with hj | hj
        · rw [ite_eq_right (by rw [hj]; decide), one_smul, NovikovSeries.coeff_single_same,
            SuperMvPowerSeries.twist_X_of_even hj]
        · rw [ite_eq_left hj, Units.neg_smul, one_smul, NovikovSeries.coeff_neg,
            NovikovSeries.coeff_single_same, SuperMvPowerSeries.twist_X_of_odd hj]
      · rw [NovikovSeries.coeff_single_of_ne hd, map_zero]
        by_cases hj : p j = 1
        · rw [ite_eq_left hj, Units.neg_smul, one_smul, NovikovSeries.coeff_neg,
            NovikovSeries.coeff_single_of_ne hd, neg_zero]
        · rw [ite_eq_right hj, one_smul, NovikovSeries.coeff_single_of_ne hd]
    have hXmon_eq : ∀ j : K, SuperMvPowerSeries.X p (AlgHom.id A∞ A∞) j =
        SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) (Finsupp.single j 1) 1 := by
      intro j
      refine SuperMvPowerSeries.ext (funext fun n => ?_)
      by_cases hn : n = Finsupp.single j 1
      · subst hn
        have hsq : OddSquarefree p (Finsupp.single j 1) := by
          rw [TauCeti.oddSquarefree_iff]
          intro i _
          by_cases h : j = i
          · subst h; simp
          · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
        rw [SuperMvPowerSeries.coeff_X_same, SuperMvPowerSeries.coeff_monomial_same hsq]
      · rw [SuperMvPowerSeries.coeff_X_ne hn, SuperMvPowerSeries.coeff_monomial_ne hn]
    have hC1_eq : (SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) 0 (1 : A∞)) =
        SuperMvPowerSeries.C p (AlgHom.id A∞ A∞) 1 := by
      refine SuperMvPowerSeries.ext (funext fun n => ?_)
      rw [SuperMvPowerSeries.coeff_C]
      by_cases hn : n = 0
      · subst hn
        rw [ite_eq_left rfl, SuperMvPowerSeries.coeff_monomial_same (oddSquarefree_zero p)]
      · rw [ite_eq_right hn, SuperMvPowerSeries.coeff_monomial_ne hn]
    have hσ_X : ∀ j : K,
        σ (NovikovSeries.single (0 : D) (SuperMvPowerSeries.X p (AlgHom.id A∞ A∞) j)) = V j := by
      intro j
      rw [hXmon_eq j, hσ_mon (0, Finsupp.single j 1)]
      have hsupp : (Finsupp.single j (1 : ℕ)).support = {j} := Finsupp.support_single j one_ne_zero
      rw [hsupp, Finset.sort_singleton]
      simp [NovikovSeries.single_zero_one]
    have hmon_eq : ∀ (k : ℕ) (d : D) (m : K →₀ ℕ), Finsupp.degree m = k →
        LHS (NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) m 1)) =
        RHS (NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) m 1)) := by
      intro k
      induction k with
      | zero =>
        intro d m hm
        have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
        subst hm0
        have hσ1 : σ (NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) 0 1)) =
            NovikovSeries.single d 1 := by
          rw [hσ_mon (d, 0), Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil,
            mul_one]
        rw [hRHS_apply]
        change Dμ (σ (NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) 0 1))) = _
        have hsum0 : (∑ a : K, Dμ (V a) * σ (D_L a
            (NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) 0 1)))) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [hC1_eq, hDL_eq a, hDL'_const, map_zero, mul_zero]
        rw [hsum0, add_zero, hDμ_single, hσ_smul, hσ1, hDμ_single]
      | succ k ih =>
        intro d m hm
        by_cases hsq : OddSquarefree p m
        · have hne : m.support.Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
            rw [h, map_zero] at hm; omega
          let j : K := m.support.min' hne
          have hj_mem : j ∈ m.support := Finset.min'_mem m.support hne
          have hj_pos : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj_mem)
          let m' : K →₀ ℕ := m - Finsupp.single j 1
          have hm_eq : Finsupp.single j 1 + m' = m := by
            ext i
            simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases h : j = i
            · subst h; rw [ite_eq_left rfl]; omega
            · simp [h]
          have hmin_m' : ∀ i ∈ m'.support, j ≤ i := by
            intro i hi
            refine Finset.min'_le m.support i ?_
            rw [Finsupp.mem_support_iff] at hi ⊢
            intro h0; apply hi; simp [m', h0]
          have hdeg_m' : Finsupp.degree m' = k := by
            have hd := congrArg Finsupp.degree hm_eq
            rw [map_add, Finsupp.degree_single, hm] at hd; omega
          let Xj : 𝒮(p, e, A∞) := NovikovSeries.single 0 (SuperMvPowerSeries.X p (AlgHom.id A∞ A∞) j)
          let y : 𝒮(p, e, A∞) := NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) m' 1)
          have hfact : NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) m 1) =
              Xj * y := by
            dsimp only [Xj, y]
            have hid : ((AlgHom.id A∞ A∞) ^ oddDegree p (Finsupp.single j 1)) (1 : A∞) = 1 := by
              have h1 : (AlgHom.id A∞ A∞) ^ oddDegree p (Finsupp.single j 1) = AlgHom.id A∞ A∞ := one_pow _
              rw [h1]; rfl
            rw [hXmon_eq j, NovikovSeries.single_mul_single, zero_add,
              SuperMvPowerSeries.monomial_mul_monomial, hid, mul_one, hm_eq]
            have hkz : koszulExponent p (Finsupp.single j 1) m' = 0 := by
              rw [koszulExponent_apply, Finsupp.sum_single_index (by simp)]
              change ∑ i ∈ m'.support, (if i < j ∧ p j = 1 ∧ p i = 1 then m' i * 1 else 0) = 0
              refine Finset.sum_eq_zero fun i hi => ?_
              have hle := hmin_m' i hi
              simp [not_lt.mpr hle]
            rw [hkz, pow_zero, one_smul]
          have hDμ_Xj : Dμ Xj = 0 := by
            refine NovikovSeries.ext fun d' => SuperMvPowerSeries.ext (funext fun n => ?_)
            rw [eulerWeightOp_coeff, NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero]
            by_cases hd' : d' = 0
            · subst hd'; show ι (μ 0) * _ = 0; rw [map_zero μ, map_zero ι, zero_mul]
            · rw [NovikovSeries.coeff_single_of_ne hd', SuperMvPowerSeries.coeff_zero, mul_zero]
          rw [hfact, hRHS_apply]
          change Dμ (σ (Xj * y)) = σ (Dμ (Xj * y)) + ∑ a : K, Dμ (V a) * σ (D_L a (Xj * y))
          have hih : Dμ (σ y) = σ (Dμ y) + ∑ a : K, Dμ (V a) * σ (D_L a y) := by
            have h0 := ih d m' hdeg_m'
            rwa [hRHS_apply] at h0
          rw [map_mul, hσ_X j, eulerWeightOp_mul, hih, mul_add, Finset.mul_sum,
            eulerWeightOp_mul, hDμ_Xj, zero_mul, zero_add, map_mul, hσ_X j]
          have hRHS_expand : ∀ a : K, Dμ (V a) * σ (D_L a (Xj * y)) =
              (if j = a then Dμ (V a) * σ y else 0) +
              V j * (Dμ (V a) * σ (D_L a y)) := by
            intro a
            rw [hDL_eq a (Xj * y), hDL'_mul a Xj y, hDL'_X a j, ← hDL_eq a y, map_add, map_mul,
              map_mul, mul_add]
            congr 1
            · by_cases hja : j = a
              · rw [ite_eq_left hja, ite_eq_left hja, map_one, one_mul]
              · rw [ite_eq_right hja, ite_eq_right hja, map_zero, zero_mul, mul_zero]
            · have hXtw : (if p a = 1 then twN Xj else Xj) =
                  (if p a = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • Xj := by
                by_cases ha : p a = 1
                · rw [ite_eq_left ha, htw_X j]
                  by_cases hj : p j = 1
                  · rw [ite_eq_left hj, ite_eq_left ⟨ha, hj⟩]
                  · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.2)]
                · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1), one_smul]
              change Dμ (V a) * (σ (if p a = 1 then twN Xj else Xj) * σ (D_L a y)) = _
              rw [hXtw, map_zsmul_unit, hσ_X j, hu_mulL, hu_mulR, ← mul_assoc]
              have hcomm : Dμ (V a) * V j =
                  (if p a = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • (V j * Dμ (V a)) :=
                novikovSuper_supercommute hpos hfin (hDμ_Vpar a) (hVpar j)
              rw [hcomm, hu_mulL, smul_smul, ← pow_two, Int.units_sq, one_smul, mul_assoc]
          simp_rw [hRHS_expand, Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ j,
            Finset.mem_univ, ite_true]
          rw [add_left_comm]
        · have hzero : SuperMvPowerSeries.monomial p (AlgHom.id A∞ A∞) m (1 : A∞) = 0 :=
            SuperMvPowerSeries.monomial_eq_zero_of_not_oddSquarefree hsq 1
          rw [hzero, NovikovSeries.single_zero, map_zero, map_zero]
    have hLinEq : LHS = RHS :=
      novikovSuper_linearMap_ext hLHS_fd hRHS_fd fun t => hmon_eq (Finsupp.degree t.2) t.1 t.2 rfl
    intro f
    have h0 := LinearMap.congr_fun hLinEq f
    rwa [hRHS_apply] at h0
  -- Matrix parity endomorphism `twMat` for parity of `Q = Φθ * Ring.inverse Aθ` and `ΨW`.
  let sgnZ (q : ZMod 2) : ℤˣ := if q = 1 then (-1 : ℤˣ) else 1
  have hsgnZ_self : ∀ q : ZMod 2, sgnZ (q + q) = 1 := by
    intro q; fin_cases q <;> decide
  have hsgnZ_sq : ∀ q : ZMod 2, sgnZ q * sgnZ q = 1 := by
    intro q; fin_cases q <;> decide
  have hsgnZ_tri : ∀ a b c : ZMod 2, sgnZ (a + b) = sgnZ (a + c) * sgnZ (c + b) := by decide
  have hsgnZ_ne : ∀ a b : ZMod 2, b ≠ a → sgnZ a * sgnZ b = -1 := by decide
  let twMat : Matrix K K (𝒮(p, e, A∞)) →+* Matrix K K (𝒮(p, e, A∞)) :=
    { toFun := fun M i j => sgnZ (p i + p j) • twN (M i j)
      map_zero' := Matrix.ext fun i j => by
        show sgnZ (p i + p j) • twN 0 = 0; rw [htwN_zero, hu_zero]
      map_one' := Matrix.ext fun i j => by
        show sgnZ (p i + p j) • twN ((1 : Matrix K K (𝒮(p, e, A∞))) i j) =
          (1 : Matrix K K (𝒮(p, e, A∞))) i j
        rw [Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl, hsgnZ_self, one_smul, htwN_one]
        · rw [ite_eq_right hij, htwN_zero, hu_zero]
      map_add' := fun M1 M2 => Matrix.ext fun i j => by
        show sgnZ (p i + p j) • twN (M1 i j + M2 i j) =
          sgnZ (p i + p j) • twN (M1 i j) + sgnZ (p i + p j) • twN (M2 i j)
        rw [htwN_add, hu_add]
      map_mul' := fun M1 M2 => Matrix.ext fun i j => by
        show sgnZ (p i + p j) • twN (∑ k : K, M1 i k * M2 k j) =
          ∑ k : K, (sgnZ (p i + p k) • twN (M1 i k)) * (sgnZ (p k + p j) • twN (M2 k j))
        have hsum : twN (∑ k : K, M1 i k * M2 k j) = ∑ k : K, twN (M1 i k * M2 k j) := by
          refine NovikovSeries.ext fun d => ?_
          show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((∑ k : K, M1 i k * M2 k j).coeff d) = _
          rw [NovikovSeries.coeff_sum, NovikovSeries.coeff_sum, map_sum]
        rw [hsum, hu_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [htwN_mul, hu_mulL, hu_mulR, smul_smul, hsgnZ_tri (p i) (p j) (p k)] }
  have hodd_iff : ∀ n : ℕ, (-1 : ℤˣ) ^ n = sgnZ (n : ZMod 2) := fun n => by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hz : (n : ZMod 2) = 0 := by
        rw [hk, ← two_mul, Nat.cast_mul]; simp [show (2 : ZMod 2) = 0 by decide]
      rw [hz, show sgnZ 0 = 1 by decide, Even.neg_one_pow ⟨k, hk⟩]
    · have hz : (n : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr ⟨k, hk⟩
      rw [hz, show sgnZ 1 = -1 by decide, Odd.neg_one_pow ⟨k, hk⟩]
  have htw_iff : ∀ M : Matrix K K (𝒮(p, e, A∞)),
      twMat M = M ↔ ∀ i j d m, (((M i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j := by
    intro M
    constructor
    · intro hM i j d m hne
      have he := congrArg (fun X : Matrix K K (𝒮(p, e, A∞)) => ((X i j).coeff d).coeff m) hM
      change ((sgnZ (p i + p j) • twN (M i j)).coeff d).coeff m = ((M i j).coeff d).coeff m at he
      rw [novikovSuper_coeff_units_smul, htwN_coeff, smul_smul] at he
      by_contra hne2
      have hw : sgnZ (p i + p j) * (-1 : ℤˣ) ^ oddDegree p m = -1 := by
        rw [hodd_iff]; exact hsgnZ_ne (p i + p j) (oddDegree p m : ZMod 2) hne2
      rw [hw, Units.neg_smul, one_smul] at he
      have h2x : ((M i j).coeff d).coeff m + ((M i j).coeff d).coeff m = 0 := by
        nth_rewrite 1 [← he]; exact neg_add_cancel _
      exact hne (h2A _ h2x)
    · intro hM
      refine Matrix.ext fun i j => NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
      show ((sgnZ (p i + p j) • twN (M i j)).coeff d).coeff m = ((M i j).coeff d).coeff m
      rw [novikovSuper_coeff_units_smul, htwN_coeff, smul_smul]
      by_cases h0 : ((M i j).coeff d).coeff m = 0
      · rw [h0, smul_zero]
      · have hp := hM i j d m h0
        rw [hodd_iff, hp, hsgnZ_sq, one_smul]
  have htwA : twMat Aθ = Aθ := (htw_iff Aθ).mpr hAθ_hom
  have htwAinv : twMat (Ring.inverse Aθ) = Ring.inverse Aθ := by
    have hmul : twMat (Ring.inverse Aθ) * Aθ = 1 := by
      calc twMat (Ring.inverse Aθ) * Aθ
          = twMat (Ring.inverse Aθ) * twMat Aθ := by rw [htwA]
        _ = twMat (Ring.inverse Aθ * Aθ) := (map_mul twMat _ _).symm
        _ = 1 := by rw [Ring.inverse_mul_cancel Aθ hAθ_unit, map_one]
    calc twMat (Ring.inverse Aθ)
        = twMat (Ring.inverse Aθ) * (Aθ * Ring.inverse Aθ) := by
            rw [Ring.mul_inverse_cancel Aθ hAθ_unit, mul_one]
      _ = (twMat (Ring.inverse Aθ) * Aθ) * Ring.inverse Aθ := by
            rw [mul_assoc (twMat (Ring.inverse Aθ)) Aθ (Ring.inverse Aθ)]
      _ = Ring.inverse Aθ := by rw [hmul, one_mul]
  let Q : Matrix K K (𝒮(p, e, A∞)) := Φθ * Ring.inverse Aθ
  have hQ_hom : ∀ i j d m, (((Q i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j :=
    (htw_iff Q).mp (by dsimp only [Q]; rw [map_mul, (htw_iff Φθ).mpr hΦθ_hom, htwAinv])
  have hΨW_eq : ΨW = Q.map σ := by
    refine Matrix.ext fun i j => ?_
    exact IsLoopBulkSubstitution_unique_output p e u (Q i j) (ΨW i j) (σ (Q i j))
      (hΨW i j) (hσ (Q i j))
  have hΨW_hom : ∀ i j d m, (((ΨW i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j := by
    intro i j d m hne
    rw [hΨW_eq, Matrix.map_apply] at hne
    exact hσ_par (Q i j) (p i + p j) (hQ_hom i j) d m hne
  -- Matrix Leibniz rules for `E` and `D_mat`.
  have hE_leibniz : ∀ M₁ M₂ : Matrix K K (𝒮(p, e, A∞)), E (M₁ * M₂) = E M₁ * M₂ + M₁ * E M₂ := by
    intro M₁ M₂
    refine Matrix.ext fun i j => ?_
    change zS • Dμ (∑ k : K, M₁ i k * M₂ k j) =
      (∑ k : K, (zS • Dμ (M₁ i k)) * M₂ k j) + (∑ k : K, M₁ i k * (zS • Dμ (M₂ k j)))
    rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eulerWeightOp_mul, smul_add]
    congr 1
    · rw [(novikovSuper_smul_eq_mul zS _).1, (novikovSuper_smul_eq_mul zS _).1, mul_assoc]
    · rw [(novikovSuper_smul_eq_mul zS _).2, (novikovSuper_smul_eq_mul zS _).2, mul_assoc]
  have hD_leibniz : ∀ (a : K) (M₁ M₂ : Matrix K K (𝒮(p, e, A∞))),
      (∀ i j d m, (((M₁ i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j) →
      D_mat a (M₁ * M₂) = D_mat a M₁ * M₂ + M₁ * D_mat a M₂ := by
    intro a M₁ M₂ hM₁
    have htwM1 : ∀ i k, twN (M₁ i k) = sgnZ (p i + p k) • M₁ i k := by
      intro i k
      have h := congrFun (congrFun ((htw_iff M₁).mpr hM₁) i) k
      change sgnZ (p i + p k) • twN (M₁ i k) = M₁ i k at h
      calc twN (M₁ i k) = (sgnZ (p i + p k) * sgnZ (p i + p k)) • twN (M₁ i k) := by
            rw [hsgnZ_sq, one_smul]
        _ = sgnZ (p i + p k) • (sgnZ (p i + p k) • twN (M₁ i k)) := by rw [mul_smul]
        _ = sgnZ (p i + p k) • M₁ i k := by rw [h]
    refine Matrix.ext fun i j => ?_
    change (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (∑ k : K, M₁ i k * M₂ k j)) =
      (∑ k : K, ((if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (M₁ i k))) * M₂ k j) +
      (∑ k : K, M₁ i k * ((if p a = 1 ∧ p k = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (M₂ k j))))
    rw [map_sum, Finset.smul_sum, hu_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDL_eq a (M₁ i k * M₂ k j), hDL'_mul a (M₁ i k) (M₂ k j), ← hDL_eq a (M₁ i k),
      ← hDL_eq a (M₂ k j), smul_add, hu_add]
    congr 1
    · rw [hu_mulL, (novikovSuper_smul_eq_mul zS _).1, (novikovSuper_smul_eq_mul zS _).1,
        mul_assoc]
    · have htw_k : (if p a = 1 then twN (M₁ i k) else M₁ i k) =
          (if p a = 1 ∧ p i + p k = 1 then (-1 : ℤˣ) else 1) • M₁ i k := by
        by_cases ha : p a = 1
        · rw [ite_eq_left ha, htwM1 i k]
          dsimp only [sgnZ]
          by_cases hik : p i + p k = 1
          · rw [ite_eq_left hik, ite_eq_left ⟨ha, hik⟩]
          · rw [ite_eq_right hik, ite_eq_right (fun h => hik h.2)]
        · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1), one_smul]
      change (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) •
        (zS • ((if p a = 1 then twN (M₁ i k) else M₁ i k) * D_L a (M₂ k j))) = _
      rw [htw_k, (novikovSuper_smul_eq_mul zS _).2, (novikovSuper_smul_eq_mul zS _).2,
        hu_mulL, hu_mulR, hu_mulL, smul_smul, mul_assoc]
      congr 1
      have hsign : ∀ pa pi pk : ZMod 2,
          (if pa = 1 ∧ pi = 1 then (-1 : ℤˣ) else 1) *
          (if pa = 1 ∧ pi + pk = 1 then (-1 : ℤˣ) else 1) =
          if pa = 1 ∧ pk = 1 then (-1 : ℤˣ) else 1 := by decide
      rw [hsign (p a) (p i) (p k)]
  -- Differentiate `Q * Aθ = Φθ` and cancel `Aθ` on the right for `E` and `D_mat`.
  have hQA : Q * Aθ = Φθ := by
    dsimp only [Q]
    rw [mul_assoc Φθ (Ring.inverse Aθ) Aθ, Ring.inverse_mul_cancel Aθ hAθ_unit, mul_one]
  have hDivQ : E Q + MXZ_div * Q = Q * MY_div := by
    have h1 : E Q * Aθ + Q * E Aθ + MXZ_div * (Q * Aθ) = (Q * Aθ) * C_div := by
      rw [← hE_leibniz Q Aθ, hQA]; exact hDivΦ
    have h2 : (E Q + MXZ_div * Q) * Aθ = (Q * MY_div) * Aθ := by
      have hQA_div : Q * E Aθ + Q * (MY_div * Aθ) = Q * (Aθ * C_div) := by
        rw [← mul_add, hDivA]
      rw [add_mul, mul_assoc MXZ_div Q Aθ]
      have hsub : E Q * Aθ + MXZ_div * (Q * Aθ) = Q * (Aθ * C_div) - Q * E Aθ := by
        rw [← mul_assoc Q Aθ C_div, ← h1]; abel
      rw [hsub, ← hQA_div, mul_assoc Q MY_div Aθ]; abel
    calc E Q + MXZ_div * Q
        = ((E Q + MXZ_div * Q) * Aθ) * Ring.inverse Aθ := by
            rw [mul_assoc (E Q + MXZ_div * Q) Aθ (Ring.inverse Aθ),
              Ring.mul_inverse_cancel Aθ hAθ_unit, mul_one]
      _ = ((Q * MY_div) * Aθ) * Ring.inverse Aθ := by rw [h2]
      _ = Q * MY_div := by
            rw [mul_assoc (Q * MY_div) Aθ (Ring.inverse Aθ),
              Ring.mul_inverse_cancel Aθ hAθ_unit, mul_one]
  have hBulkQ : ∀ a : K, D_mat a Q + MXZ_slice a * Q = Q * MY_slice a := by
    intro a
    have h1 : D_mat a Q * Aθ + Q * D_mat a Aθ + MXZ_slice a * (Q * Aθ) = (Q * Aθ) * C_mat a := by
      rw [← hD_leibniz a Q Aθ hQ_hom, hQA]; exact hBulkΦ a
    have h2 : (D_mat a Q + MXZ_slice a * Q) * Aθ = (Q * MY_slice a) * Aθ := by
      have hQA_bulk : Q * D_mat a Aθ + Q * (MY_slice a * Aθ) = Q * (Aθ * C_mat a) := by
        rw [← mul_add, hBulkA a]
      rw [add_mul, mul_assoc (MXZ_slice a) Q Aθ]
      have hsub : D_mat a Q * Aθ + MXZ_slice a * (Q * Aθ) =
          Q * (Aθ * C_mat a) - Q * D_mat a Aθ := by
        rw [← mul_assoc Q Aθ (C_mat a), ← h1]; abel
      rw [hsub, ← hQA_bulk, mul_assoc Q (MY_slice a) Aθ]; abel
    calc D_mat a Q + MXZ_slice a * Q
        = ((D_mat a Q + MXZ_slice a * Q) * Aθ) * Ring.inverse Aθ := by
            rw [mul_assoc (D_mat a Q + MXZ_slice a * Q) Aθ (Ring.inverse Aθ),
              Ring.mul_inverse_cancel Aθ hAθ_unit, mul_one]
      _ = ((Q * MY_slice a) * Aθ) * Ring.inverse Aθ := by rw [h2]
      _ = Q * MY_slice a := by
            rw [mul_assoc (Q * MY_slice a) Aθ (Ring.inverse Aθ),
              Ring.mul_inverse_cancel Aθ hAθ_unit, mul_one]
  -- Assemble the matrix curve-weight chain rule on `ΨW = Q.map σ`.
  refine ⟨V, hV_coeff, hΨW_hom, ?_⟩
  intro J
  have hσ_mat_mul : ∀ M₁ M₂ : Matrix K K (𝒮(p, e, A∞)),
      (M₁ * M₂).map σ = M₁.map σ * M₂.map σ := fun M₁ M₂ =>
    Matrix.ext fun i j => by
      rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => map_mul σ _ _
  have hσ_mat_add : ∀ M₁ M₂ : Matrix K K (𝒮(p, e, A∞)),
      (M₁ + M₂).map σ = M₁.map σ + M₂.map σ := fun M₁ M₂ =>
    Matrix.ext fun i j => map_add σ _ _
  have hE_chain : E ΨW = (E Q).map σ + ∑ a : K, J a * (D_mat a Q).map σ := by
    have hzS_add : ∀ x y : 𝒮(p, e, A∞), zS • (x + y) = zS • x + zS • y :=
      fun x y => smul_add zS x y
    have hzS_sum : ∀ (s : Finset K) (f : K → 𝒮(p, e, A∞)),
        zS • (∑ a ∈ s, f a) = ∑ a ∈ s, zS • f a :=
      fun s f => Finset.smul_sum
    refine Matrix.ext fun i j => ?_
    have h1 : E ΨW i j = zS • Dμ (σ (Q i j)) := by
      rw [hΨW_eq]; rfl
    have h2 : ((E Q).map σ + ∑ a : K, J a * (D_mat a Q).map σ) i j =
        σ (zS • Dμ (Q i j)) + ∑ a : K, (J a * (D_mat a Q).map σ) i j := by
      rw [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply]
    rw [h1, h2, hσ_curve (Q i j), hzS_add, hσ_smul, hzS_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [J]
    rw [Matrix.diagonal_mul, Matrix.map_apply]
    change zS • (Dμ (V a) * σ (D_L a (Q i j))) =
      ((if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • Dμ (V a)) *
        σ ((if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (Q i j)))
    rw [map_zsmul_unit, hσ_smul, hu_mulL, hu_mulR, smul_smul, ← pow_two, Int.units_sq, one_smul,
      (novikovSuper_smul_eq_mul zS _).2, (novikovSuper_smul_eq_mul zS _).2, mul_assoc]
  have hJ_comm : ∀ a : K, J a * ΨW = ΨW * J a := by
    intro a
    refine Matrix.ext fun i j => ?_
    dsimp only [J]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hu_mulL, hu_mulR]
    have hcomm : Dμ (V a) * ΨW i j =
        (if p a = 1 ∧ p i + p j = 1 then (-1 : ℤˣ) else 1) • (ΨW i j * Dμ (V a)) :=
      novikovSuper_supercommute hpos hfin (hDμ_Vpar a) (hΨW_hom i j)
    rw [hcomm, smul_smul]
    congr 1
    have hsign : ∀ pa pi pj : ZMod 2,
        (if pa = 1 ∧ pi = 1 then (-1 : ℤˣ) else 1) *
        (if pa = 1 ∧ pi + pj = 1 then (-1 : ℤˣ) else 1) =
        if pa = 1 ∧ pj = 1 then (-1 : ℤˣ) else 1 := by decide
    rw [hsign (p a) (p i) (p j)]
  have hDivS : (E Q).map σ + MXZ_div.map σ * ΨW = ΨW * MY_div.map σ := by
    have hmap := congrArg (fun M => M.map σ) hDivQ
    rwa [hσ_mat_add, hσ_mat_mul MXZ_div Q, hσ_mat_mul Q MY_div, ← hΨW_eq] at hmap
  have hBulkS : ∀ a : K, (D_mat a Q).map σ + (MXZ_slice a).map σ * ΨW = ΨW * (MY_slice a).map σ := by
    intro a
    have hmap := congrArg (fun M => M.map σ) (hBulkQ a)
    rwa [hσ_mat_add, hσ_mat_mul (MXZ_slice a) Q, hσ_mat_mul Q (MY_slice a), ← hΨW_eq] at hmap
  rw [hE_chain, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  calc ((E Q).map σ + ∑ a : K, J a * (D_mat a Q).map σ) +
        (MXZ_div.map σ * ΨW + ∑ a : K, J a * (MXZ_slice a).map σ * ΨW)
      = ((E Q).map σ + MXZ_div.map σ * ΨW) +
          ∑ a : K, J a * ((D_mat a Q).map σ + (MXZ_slice a).map σ * ΨW) := by
        rw [add_add_add_comm]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_add, mul_assoc (J a) ((MXZ_slice a).map σ) ΨW]
    _ = ΨW * MY_div.map σ + ∑ a : K, J a * (ΨW * (MY_slice a).map σ) := by
        rw [hDivS]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by rw [hBulkS a]
    _ = ΨW * MY_div.map σ + ∑ a : K, ΨW * (J a * (MY_slice a).map σ) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc (J a) ΨW ((MY_slice a).map σ), hJ_comm a,
          mul_assoc ΨW (J a) ((MY_slice a).map σ)]

end HodgeAtoms
