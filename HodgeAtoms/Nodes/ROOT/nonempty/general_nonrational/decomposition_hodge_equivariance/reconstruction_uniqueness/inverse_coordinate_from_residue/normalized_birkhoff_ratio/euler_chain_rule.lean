module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public noncomputable section

namespace HodgeAtoms

open TauCeti
open scoped BigOperators

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

local notation "e[" p' "," L' "," t "]" =>
  NovikovSeries.single (Prod.fst t) (TauCeti.SuperMvPowerSeries.monomial p'
    (AlgHom.id L' L') (Prod.snd t) 1)

/-- Chain rule for the Euler direction: if `out` is `g` after the substitution `F`, then the Euler
derivative of `out` is the substituted divisor derivative of `g` plus the sum over the variables of
the substituted right derivative of `g` times the Euler derivative of the component of `F`. -/
theorem novikovSuperSubstitution_eulerDerivative
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (F : K → 𝒮(p,e,LaurentSeries ℂ))
    (hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0)
    (hFpar : ∀ i d m, ((F i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i)
    (g out g₀ out₀ out' : 𝒮(p,e,LaurentSeries ℂ)) (g' c F' : K → 𝒮(p,e,LaurentSeries ℂ))
    (hg : NovikovSuperSubstitution p e F g out)
    (hg₀ : ∀ d m, (g₀.coeff d).coeff m = (e d : ℂ) • (g.coeff d).coeff m)
    (hout₀ : NovikovSuperSubstitution p e F g₀ out₀)
    (hg' : ∀ a d, (g' a).coeff d =
      TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id _ _) a (g.coeff d))
    (hc : ∀ a, NovikovSuperSubstitution p e F (g' a) (c a))
    (hout' : ∀ d m, (out'.coeff d).coeff m =
      ((e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) • (out.coeff d).coeff m)
    (hF' : ∀ a d m, ((F' a).coeff d).coeff m =
      ((e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) • ((F a).coeff d).coeff m) :
    out' = out₀ + ∑ a, c a * F' a := by
  classical
  have h2 : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
    HahnSeries.ext (funext fun k => by
      have h := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
      exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h))
  obtain ⟨hs, hq⟩ := novikovSuper_relations_of_parity hpos hfin h2 hFpar
  obtain ⟨σ, hσ, hσsmul, hσmon, hfd⟩ := novikovSuperSubstitution_ringHom hpos hfin F hF0 hs hq
  -- the substitution outputs are unique
  have hout : out = σ g :=
    NovikovSuperSubstitution_unique_output p e F g out (σ g) hg (hσ g)
  have hout₀' : out₀ = σ g₀ :=
    NovikovSuperSubstitution_unique_output p e F g₀ out₀ (σ g₀) hout₀ (hσ g₀)
  have hcσ : ∀ a, c a = σ (g' a) := fun a =>
    NovikovSuperSubstitution_unique_output p e F (g' a) (c a) (σ (g' a)) (hc a) (hσ (g' a))
  -- the ℂ-value of a weight as a Laurent-series constant
  have hCsmul : ∀ (c : ℂ) (z : LaurentSeries ℂ),
      (c : ℂ) • z = HahnSeries.C c * z := fun c z => (HahnSeries.C_mul_eq_smul).symm
  -- weights are Laurent-series constants, so they commute with L-scalars
  let wC : D → (K →₀ ℕ) → LaurentSeries ℂ := fun d m =>
    HahnSeries.C ((e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ))
  let eL : D → LaurentSeries ℂ := fun d => HahnSeries.C (e d : ℂ)
  -- absorption of scalars on the right/left for L-scalars
  have habsL : ∀ (c : LaurentSeries ℂ) (x y : 𝒮(p,e,LaurentSeries ℂ)),
      (c • x) * y = c • (x * y) := fun c x y => by
    rw [(novikovSuper_smul_eq_mul c x).1, mul_assoc, ← (novikovSuper_smul_eq_mul c (x * y)).1]
  have habsR : ∀ (c : LaurentSeries ℂ) (x y : 𝒮(p,e,LaurentSeries ℂ)),
      x * (c • y) = c • (x * y) := fun c x y => by
    rw [(novikovSuper_smul_eq_mul c y).2, ← mul_assoc, (novikovSuper_smul_eq_mul c (x * y)).2]
  -- absorption of units (signs) on the right/left
  have hZ : ∀ z : 𝒮(p,e,LaurentSeries ℂ), (-1 : ℤˣ) • z = -z := fun z => by
    rw [Units.smul_def]
    exact neg_one_smul ℤ z
  have habsU : ∀ (u : ℤˣ) (x y : 𝒮(p,e,LaurentSeries ℂ)),
      (u • x) * y = u • (x * y) := fun u x y => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [hZ, hZ]
      exact HasDistribNeg.neg_mul x y
  have habsU' : ∀ (u : ℤˣ) (x y : 𝒮(p,e,LaurentSeries ℂ)),
      x * (u • y) = u • (x * y) := fun u x y => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [hZ, hZ]
      exact HasDistribNeg.mul_neg x y
  -- units commute with L-scalars
  have hcommUL : ∀ (u : ℤˣ) (c : LaurentSeries ℂ) (z : 𝒮(p,e,LaurentSeries ℂ)),
      u • (c • z) = c • (u • z) := fun u c z => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [hZ, hZ]
      exact (smul_neg c z).symm
  -- the Euler weight `e d + deg m` of a coefficient, as a Laurent-series constant
  have hwC_add : ∀ (q₁ q₂ : D) (r₁ r₂ : K →₀ ℕ),
      wC (q₁ + q₂) (r₁ + r₂) = wC q₁ r₁ + wC q₂ r₂ := by
    intro q₁ q₂ r₁ r₂
    show HahnSeries.C ((e (q₁ + q₂) : ℂ) + ((Finsupp.degree (r₁ + r₂) : ℕ) : ℂ)) =
      HahnSeries.C ((e q₁ : ℂ) + ((Finsupp.degree r₁ : ℕ) : ℂ)) +
        HahnSeries.C ((e q₂ : ℂ) + ((Finsupp.degree r₂ : ℕ) : ℂ))
    rw [← map_add (HahnSeries.C (R := ℂ) (Γ := ℤ))]
    congr 1
    rw [map_add e, map_add Finsupp.degree]
    push_cast
    ring
  -- the Euler-weight map: scales each coefficient by `e d + deg m`
  let Wlin : 𝒮(p,e,LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p,e,LaurentSeries ℂ) := {
    toFun := fun h =>
      { coeff := fun d =>
          { coeff := fun m => wC d m • (h.coeff d).coeff m,
            coeff_eq_zero_of_not_oddSquarefree := fun hm => by
              rw [(h.coeff d).coeff_eq_zero_of_not_oddSquarefree hm, smul_zero] },
        finite_lt := fun C => (h.finite_lt C).subset fun d hd =>
          ⟨fun hc0 => hd.1 (TauCeti.SuperMvPowerSeries.ext (funext fun m => by
              show wC d m • (h.coeff d).coeff m = 0
              rw [hc0]
              simp)), hd.2⟩ },
    map_add' := fun h₁ h₂ => by
      apply NovikovSeries.ext; intro d
      apply TauCeti.SuperMvPowerSeries.ext; funext m
      show wC d m • ((h₁ + h₂).coeff d).coeff m =
        (wC d m • (h₁.coeff d).coeff m) + wC d m • (h₂.coeff d).coeff m
      rw [NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add]
      simp only [smul_eq_mul, mul_add]
    map_smul' := fun c h => by
      apply NovikovSeries.ext; intro d
      apply TauCeti.SuperMvPowerSeries.ext; funext m
      show wC d m • ((c • h).coeff d).coeff m = c • wC d m • (h.coeff d).coeff m
      rw [NovikovSeries.coeff_smul, TauCeti.SuperMvPowerSeries.coeff_smul, smul_smul,
        smul_smul, mul_comm] }
  -- the energy-weight map: scales each coefficient by `e d`
  let DEl : 𝒮(p,e,LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p,e,LaurentSeries ℂ) := {
    toFun := fun h =>
      { coeff := fun d =>
          { coeff := fun m => eL d • (h.coeff d).coeff m,
            coeff_eq_zero_of_not_oddSquarefree := fun hm => by
              rw [(h.coeff d).coeff_eq_zero_of_not_oddSquarefree hm, smul_zero] },
        finite_lt := fun C => (h.finite_lt C).subset fun d hd =>
          ⟨fun hc0 => hd.1 (TauCeti.SuperMvPowerSeries.ext (funext fun m => by
              show eL d • (h.coeff d).coeff m = 0
              rw [hc0]
              simp)), hd.2⟩ },
    map_add' := fun h₁ h₂ => by
      apply NovikovSeries.ext; intro d
      apply TauCeti.SuperMvPowerSeries.ext; funext m
      show eL d • ((h₁ + h₂).coeff d).coeff m =
        (eL d • (h₁.coeff d).coeff m) + eL d • (h₂.coeff d).coeff m
      rw [NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add]
      simp only [smul_eq_mul, mul_add]
    map_smul' := fun c h => by
      apply NovikovSeries.ext; intro d
      apply TauCeti.SuperMvPowerSeries.ext; funext m
      show eL d • ((c • h).coeff d).coeff m = c • eL d • (h.coeff d).coeff m
      rw [NovikovSeries.coeff_smul, TauCeti.SuperMvPowerSeries.coeff_smul, smul_smul,
        smul_smul, mul_comm] }
  -- the right derivative in `b`, applied coefficientwise
  let DLb : K → 𝒮(p,e,LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p,e,LaurentSeries ℂ) := fun b => {
    toFun := fun h =>
      { coeff := fun d => TauCeti.SuperMvPowerSeries.pderiv p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b (h.coeff d),
        finite_lt := fun C => (h.finite_lt C).subset fun d hd =>
          ⟨fun hc0 => hd.1 (by
              rw [hc0, map_zero]), hd.2⟩ },
    map_add' := fun h₁ h₂ => by
      apply NovikovSeries.ext; intro d
      exact map_add (TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b)
        (h₁.coeff d) (h₂.coeff d),
    map_smul' := fun c h => by
      apply NovikovSeries.ext; intro d
      exact map_smul (TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b)
        c (h.coeff d) }
  -- the weighted maps on a single monomial
  have hDEl_single (d : D) (y : TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) :
      DEl (NovikovSeries.single d y) = eL d • NovikovSeries.single d y := by
    apply NovikovSeries.ext; intro d'
    by_cases hd : d' = d
    · subst d'
      apply TauCeti.SuperMvPowerSeries.ext; funext m
      rw [show ((DEl (NovikovSeries.single d y)).coeff d).coeff m =
          eL d • ((NovikovSeries.single d y).coeff d).coeff m from rfl,
        NovikovSeries.coeff_smul, NovikovSeries.coeff_single_same,
        TauCeti.SuperMvPowerSeries.coeff_smul]
    · apply TauCeti.SuperMvPowerSeries.ext; funext m
      rw [show ((DEl (NovikovSeries.single d y)).coeff d').coeff m =
          eL d' • ((NovikovSeries.single d y).coeff d').coeff m from rfl,
        NovikovSeries.coeff_smul, NovikovSeries.coeff_single_of_ne hd]
      simp
  have hDLb_single (b : K) (d : D) (y : TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) :
      DLb b (NovikovSeries.single d y) = NovikovSeries.single d
        (TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b y) := by
    apply NovikovSeries.ext; intro d'
    by_cases hd : d' = d
    · subst d'
      rw [show ((DLb b (NovikovSeries.single d y)).coeff d) =
          TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b
            ((NovikovSeries.single d y).coeff d) from rfl,
        NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same]
    · rw [NovikovSeries.coeff_single_of_ne hd]
      apply TauCeti.SuperMvPowerSeries.ext; funext m
      rw [show ((DLb b (NovikovSeries.single d y)).coeff d').coeff m =
          (TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b
            ((NovikovSeries.single d y).coeff d')).coeff m from rfl,
        NovikovSeries.coeff_single_of_ne hd, map_zero,
        TauCeti.SuperMvPowerSeries.coeff_zero]
  -- substitution of a single generator
  have hσXf (a : K) : σ (e[p, LaurentSeries ℂ, (0, Finsupp.single a 1)]) = F a := by
    have h := hσmon (0, Finsupp.single a 1)
    rw [h]
    simp [Finsupp.support_single, Finset.sort_singleton]
  -- substitution of a pure degree-zero monomial
  have hσbase (d : D) : σ (e[p, LaurentSeries ℂ, (d, 0)]) = NovikovSeries.single d 1 := by
    have h := hσmon (d, 0)
    rw [h]
    simp
  -- L-scalars commute past units
  have hcommLU : ∀ (ℓ : LaurentSeries ℂ) (u : ℤˣ) (z : 𝒮(p,e,LaurentSeries ℂ)),
      ℓ • (u • z) = u • (ℓ • z) := fun ℓ u z => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [hZ, hZ]
      exact smul_neg ℓ z
  -- absorption of L-scalars on the left and right inside the coefficient ring
  have habsLM : ∀ (ℓ : LaurentSeries ℂ) (z w : LaurentSeries ℂ),
      (ℓ • z) * w = ℓ • (z * w) := fun ℓ z w => by
    rw [smul_eq_mul, mul_assoc, ← smul_eq_mul]
  have habsRM : ∀ (ℓ : LaurentSeries ℂ) (z w : LaurentSeries ℂ),
      z * (ℓ • w) = ℓ • (z * w) := fun ℓ z w => by
    rw [smul_eq_mul, ← mul_assoc, mul_comm z ℓ, mul_assoc, ← smul_eq_mul]
  -- sign absorption at the coefficient level
  have hZR : ∀ z : LaurentSeries ℂ, (-1 : ℤˣ) • z = -z := fun z => by
    rw [Units.smul_def]
    exact neg_one_smul ℤ z
  have hcommLM : ∀ (ℓ : LaurentSeries ℂ) (u : ℤˣ) (z : LaurentSeries ℂ),
      ℓ • (u • z) = u • (ℓ • z) := fun ℓ u z => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [hZR, hZR]
      exact smul_neg ℓ z
  -- `Wlin` is a derivation
  have hWderiv (x y : 𝒮(p,e,LaurentSeries ℂ)) :
      Wlin (x * y) = x * Wlin y + Wlin x * y := by
    apply NovikovSeries.ext; intro d
    refine TauCeti.SuperMvPowerSeries.ext_of_oddSquarefree fun n hn => ?_
    have hA : ∀ q : D × D, q ∈ (finite_add_eq_of_energy hpos hfin d).toFinset ↔ q.1 + q.2 = d :=
      fun q => (Set.Finite.mem_toFinset _).trans Iff.rfl
    have hw (q : D × D) (hq : q.1 + q.2 = d) (r : (K →₀ ℕ) × (K →₀ ℕ))
        (hr : r.1 + r.2 = n) : wC d n = wC q.1 r.1 + wC q.2 r.2 := by
      rw [← hq, ← hr]
      exact hwC_add q.1 q.2 r.1 r.2
    have heWy : ∀ q : D, ∀ m : K →₀ ℕ,
        ((Wlin y).coeff q).coeff m = wC q m • (y.coeff q).coeff m := fun _ _ => rfl
    have heWx : ∀ q : D, ∀ m : K →₀ ℕ,
        ((Wlin x).coeff q).coeff m = wC q m • (x.coeff q).coeff m := fun _ _ => rfl
    show wC d n • ((x * y).coeff d).coeff n =
      ((x * Wlin y + Wlin x * y).coeff d).coeff n
    rw [novikovSuper_coeff_mul x y d _ hA hn,
      NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      novikovSuper_coeff_mul x (Wlin y) d _ hA hn,
      novikovSuper_coeff_mul (Wlin x) y d _ hA hn]
    simp only [heWy, heWx, Finset.smul_sum]
    have hterm (q : D × D) (hq : q ∈ (finite_add_eq_of_energy hpos hfin d).toFinset)
        (r : (K →₀ ℕ) × (K →₀ ℕ)) (hr : r ∈ Finset.HasAntidiagonal.antidiagonal n) :
        wC d n • ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2 •
            ((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2)) =
          ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2 •
              (wC q.1 r.1 • ((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2))) +
            ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2 •
              (wC q.2 r.2 • ((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2))) := by
      have hadd := add_smul (wC q.1 r.1 : LaurentSeries ℂ) (wC q.2 r.2)
        ((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2)
      rw [hcommLM _ _ _, hw q ((hA q).mp hq) r (Finset.HasAntidiagonal.mem_antidiagonal.mp hr),
        hadd]
      exact smul_add _ _ _
    rw [Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (hterm q hq))]
    simp only [Finset.sum_add_distrib]
    have hR1 : ∀ q ∈ (finite_add_eq_of_energy hpos hfin d).toFinset,
        ∀ r ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
            ((x.coeff q.1).coeff r.1 * (wC q.2 r.2 • (y.coeff q.2).coeff r.2)) =
          ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
            (wC q.2 r.2 • ((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2)) :=
      fun q _ r _ => by rw [habsRM]
    have hR2 : ∀ q ∈ (finite_add_eq_of_energy hpos hfin d).toFinset,
        ∀ r ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
            ((wC q.1 r.1 • (x.coeff q.1).coeff r.1) * (y.coeff q.2).coeff r.2) =
          ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
            (wC q.1 r.1 • ((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2)) :=
      fun q _ r _ => by rw [habsLM]
    rw [Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (hR1 q hq)),
      Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (hR2 q hq)), add_comm]
  -- every residue modulo two is `0` or `1`
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  -- the derivative of `x * p_a` splits off the `b = a` term with a sign on the rest
  have hpderiv_mul_X (b a : K) (x : TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) :
      TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b
          (x * TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) =
        (if b = a then x else 0) +
          (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) •
            (TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b x *
              TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) := by
    rcases hz2 (p b) with hb | hb
    · -- b even
      rw [TauCeti.SuperMvPowerSeries.pderiv_mul_of_even hb]
      by_cases h : b = a
      · subst h
        rw [TauCeti.SuperMvPowerSeries.pderiv_X]
        simp [hb]
      · rw [TauCeti.SuperMvPowerSeries.pderiv_X_of_ne (fun h' => h h'.symm), hb]
        simp [h]
    · -- b odd
      rw [TauCeti.SuperMvPowerSeries.pderiv_mul_of_odd hb]
      by_cases h : b = a
      · subst h
        rw [TauCeti.SuperMvPowerSeries.pderiv_X, ite_eq_left rfl,
          TauCeti.SuperMvPowerSeries.twist_X_of_odd hb]
        simp [hb, Units.neg_smul]
      · rw [TauCeti.SuperMvPowerSeries.pderiv_X_of_ne (fun h' => h h'.symm), mul_zero,
          zero_add, ite_eq_right h]
        rcases hz2 (p a) with ha0 | ha1
        · rw [TauCeti.SuperMvPowerSeries.twist_X_of_even ha0]
          simp [ha0, hb]
        · rw [TauCeti.SuperMvPowerSeries.twist_X_of_odd ha1]
          simp [ha1, hb, Units.neg_smul]
  -- coefficient formulas for the weighted maps
  have hWlin_coeff (h : 𝒮(p,e,LaurentSeries ℂ)) (d : D) (n : K →₀ ℕ) :
      ((Wlin h).coeff d).coeff n = wC d n • (h.coeff d).coeff n := rfl
  have hDEl_coeff (h : 𝒮(p,e,LaurentSeries ℂ)) (d : D) (n : K →₀ ℕ) :
      ((DEl h).coeff d).coeff n = eL d • (h.coeff d).coeff n := rfl
  -- the substitution of the Euler derivatives of the components
  have hWf (a : K) : Wlin (F a) = F' a := by
    apply NovikovSeries.ext; intro d
    apply TauCeti.SuperMvPowerSeries.ext; funext m
    show wC d m • ((F a).coeff d).coeff m = ((F' a).coeff d).coeff m
    rw [show wC d m = HahnSeries.C ((e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) from rfl,
      smul_eq_mul, ← hCsmul, ← hF']
  -- `σ` commutes with unit scalars
  have hsnuσ (u : ℤˣ) (X : 𝒮(p,e,LaurentSeries ℂ)) : σ (u • X) = u • σ X := by
    rw [Units.smul_def, Units.smul_def]
    exact map_zsmul σ (↑u) X
  -- the weighted map on a pure scalar monomial
  have hW1 (d : D) : Wlin (NovikovSeries.single d 1) = eL d • NovikovSeries.single d 1 := by
    apply NovikovSeries.ext; intro d'
    apply TauCeti.SuperMvPowerSeries.ext; funext m
    by_cases hd : d' = d
    · subst hd
      rw [hWlin_coeff, NovikovSeries.coeff_smul, TauCeti.SuperMvPowerSeries.coeff_smul,
        NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_one]
      by_cases hm : m = 0
      · subst hm
        rw [ite_eq_left rfl,
          show wC d' 0 = HahnSeries.C ((e d' : ℂ) + ((Finsupp.degree (0 : K →₀ ℕ) : ℕ) : ℂ)) from rfl,
          map_zero Finsupp.degree, Nat.cast_zero, add_zero,
          show eL d' = HahnSeries.C (e d' : ℂ) from rfl]
      · rw [ite_eq_right hm]
        simp
    · rw [hWlin_coeff, NovikovSeries.coeff_smul, TauCeti.SuperMvPowerSeries.coeff_smul,
        NovikovSeries.coeff_single_of_ne hd, TauCeti.SuperMvPowerSeries.coeff_zero]
      simp
  -- pushing a unit scalar through a single (via the coercion to an integer scalar)
  have hsnu (u : ℤˣ) (d : D) (y : TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) :
      (NovikovSeries.single d (u • y) : 𝒮(p,e,LaurentSeries ℂ)) =
        u • NovikovSeries.single d y := by
    have hmap : ∀ y z : TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)),
        (NovikovSeries.single d (y + z) : 𝒮(p,e,LaurentSeries ℂ)) =
          NovikovSeries.single d y + NovikovSeries.single d z :=
      fun y z => NovikovSeries.single_add d y z
    let shom : TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) →+
        𝒮(p,e,LaurentSeries ℂ) :=
      { toFun := NovikovSeries.single d, map_zero' := NovikovSeries.single_zero d, map_add' := hmap }
    rw [Units.smul_def u y, Units.smul_def u (NovikovSeries.single d y)]
    exact map_zsmul shom (↑u) y
  -- a scalar `if` passes through a single
  have hsingle_if (d : D) (b a : K) (x : TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) :
      (NovikovSeries.single d (if b = a then x else 0) : 𝒮(p,e,LaurentSeries ℂ)) =
        if b = a then NovikovSeries.single d x else 0 := by
    by_cases h : b = a
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, NovikovSeries.single_zero]
  -- the square of the Koszul sign is `1`
  have htau : ∀ b a : K,
      (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) *
        (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) = 1 := by
    intro b a
    rw [← pow_two]
    exact Int.units_sq _
  -- the Koszul sign between a monomial supported below `a` and the `a`-generator is trivial
  have hkos_max {a : K} {m₁ : K →₀ ℕ} (hsupp : ∀ b ∈ m₁.support, b ≤ a) :
      koszulExponent p m₁ (Finsupp.single a 1) = 0 := by
    rw [TauCeti.koszulExponent_apply]
    show (Finset.sum m₁.support fun γ =>
      (Finsupp.sum (Finsupp.single a 1) fun η n =>
        if η < γ ∧ p γ = 1 ∧ p η = 1 then n * m₁ γ else 0)) = 0
    apply Finset.sum_eq_zero
    intro γ _
    rw [Finsupp.sum_eq_single a]
    · by_cases hcond : a < γ ∧ p γ = 1 ∧ p a = 1
      · rw [ite_eq_left hcond, Finsupp.single_eq_same, one_mul]
        by_cases hγ : γ ∈ m₁.support
        · exact absurd hcond.1 (not_lt.mpr (hsupp γ hγ))
        · by_contra h
          exact hγ (Finsupp.mem_support_iff.mpr h)
      · rw [ite_eq_right hcond]
    · intro b _ hba
      rw [Finsupp.single_eq_of_ne hba]
      simp
    · intro h
      rw [Finsupp.single_eq_same] at h
      exact absurd h one_ne_zero
  -- a monomial whose exponent is supported strictly below `a`, times the unit `a`-generator
  have he_max {a : K} {d : D} {m₁ : K →₀ ℕ} (hsupp : ∀ b ∈ m₁.support, b ≤ a) :
      (e[p, LaurentSeries ℂ, (d, m₁)] * e[p, LaurentSeries ℂ,
        (0, Finsupp.single a 1)] : 𝒮(p,e,LaurentSeries ℂ)) =
        e[p, LaurentSeries ℂ, (d, m₁ + Finsupp.single a 1)] := by
    show (NovikovSeries.single d (TauCeti.SuperMvPowerSeries.monomial p
        (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) m₁ 1) *
      NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.monomial p
        (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (Finsupp.single a 1) 1) :
        𝒮(p,e,LaurentSeries ℂ)) = _
    rw [NovikovSeries.single_mul_single, add_zero]
    have hσ : (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) ^ TauCeti.oddDegree p m₁ =
        AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ) := one_pow _
    rw [TauCeti.SuperMvPowerSeries.monomial_mul_monomial, hkos_max hsupp, pow_zero, one_smul,
      hσ, map_one, mul_one]
  -- and its exponent splits back as a product of monomials
  have hmonX {a : K} {m₁ : K →₀ ℕ} (hsupp : ∀ b ∈ m₁.support, b ≤ a) :
      (TauCeti.SuperMvPowerSeries.monomial p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
        (m₁ + Finsupp.single a 1) 1 :
        TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) =
      TauCeti.SuperMvPowerSeries.monomial p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) m₁ 1 *
        TauCeti.SuperMvPowerSeries.monomial p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
          (Finsupp.single a 1) 1 := by
    have hσ : (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) ^ TauCeti.oddDegree p m₁ =
        AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ) := one_pow _
    rw [TauCeti.SuperMvPowerSeries.monomial_mul_monomial, hkos_max hsupp, pow_zero, one_smul,
      hσ, AlgHom.id_apply, mul_one]
  -- the Euler-weighted components have pure parity
  have hWFB (b : K) : ∀ d n, ((Wlin (F b)).coeff d).coeff n ≠ 0 →
      (TauCeti.oddDegree p n : ZMod 2) = p b := by
    intro d n h
    rw [hWlin_coeff] at h
    exact hFpar b d n fun hc => h (by rw [hc]; simp)
  -- the two descriptions of the Koszul sign agree
  have hτ : ∀ b a : K, (if p a = 1 ∧ p b = 1 then (-1 : ℤˣ) else 1) =
      (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) := by
    intro b a
    rcases hz2 (p a) with ha | ha <;>
      rcases hz2 (p b) with hb | hb <;> simp [ha, hb]
  -- weighted components supercommute with the other components
  have hSF (b a : K) : F a * Wlin (F b) =
      (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) • (Wlin (F b) * F a) := by
    have h := novikovSuper_supercommute hpos hfin (fun d n => hFpar a d n) (hWFB b)
    rw [hτ] at h
    exact h
  -- `g₀` is the energy derivative of `g`
  have hDEl_g₀ : g₀ = DEl g := by
    apply NovikovSeries.ext; intro d
    apply TauCeti.SuperMvPowerSeries.ext; funext m
    rw [hg₀ d m]
    show (e d : ℂ) • (g.coeff d).coeff m = eL d • (g.coeff d).coeff m
    rw [hCsmul, show eL d = HahnSeries.C (e d : ℂ) from rfl, smul_eq_mul]
  -- `g' a` is the `a`-derivative of `g`, coefficientwise
  have hDLb_g' : ∀ a, DLb a g = g' a := fun a => by
    apply NovikovSeries.ext; intro d
    show TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a
        (g.coeff d) = (g' a).coeff d
    rw [hg' a d]
  -- `out'` is the Euler weight of `out`
  have hout'W : out' = Wlin out := by
    apply NovikovSeries.ext; intro d
    apply TauCeti.SuperMvPowerSeries.ext; funext m
    rw [hout' d m, hCsmul]
    show HahnSeries.C ((e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) * (out.coeff d).coeff m =
      wC d m • (out.coeff d).coeff m
    rw [show wC d m = HahnSeries.C ((e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) from rfl,
      smul_eq_mul]
  -- `σ` as an `L`-linear map
  let σL : 𝒮(p,e,LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p,e,LaurentSeries ℂ) :=
    { toFun := σ, map_add' := fun h₁ h₂ => map_add σ h₁ h₂, map_smul' := hσsmul }
  -- the Euler derivative of the weighted series, as a linear map of `f`
  let Φ : 𝒮(p,e,LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p,e,LaurentSeries ℂ) :=
    Wlin.comp σL
  -- the substituted Euler derivative, as a linear map of `f`
  let Ψ : 𝒮(p,e,LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p,e,LaurentSeries ℂ) := {
    toFun := fun h => σ (DEl h) + ∑ a, σ (DLb a h) * Wlin (F a),
    map_add' := fun h₁ h₂ => by
      show σ (DEl (h₁ + h₂)) + ∑ a, σ (DLb a (h₁ + h₂)) * Wlin (F a) =
        (σ (DEl h₁) + ∑ a, σ (DLb a h₁) * Wlin (F a)) +
          (σ (DEl h₂) + ∑ a, σ (DLb a h₂) * Wlin (F a))
      rw [map_add DEl, map_add σ]
      have h1 : ∀ a, σ (DLb a (h₁ + h₂)) * Wlin (F a) =
          σ (DLb a h₁) * Wlin (F a) + σ (DLb a h₂) * Wlin (F a) := fun a => by
        rw [map_add (DLb a), map_add σ, add_mul]
      rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_add_distrib, add_add_add_comm],
    map_smul' := fun c h => by
      show σ (DEl (c • h)) + ∑ a, σ (DLb a (c • h)) * Wlin (F a) =
        c • (σ (DEl h) + ∑ a, σ (DLb a h) * Wlin (F a))
      rw [map_smul DEl, hσsmul c]
      have h2 : ∀ a, σ (DLb a (c • h)) * Wlin (F a) =
          c • (σ (DLb a h) * Wlin (F a)) := fun a => by
        rw [map_smul (DLb a), hσsmul c, habsL]
      rw [Finset.sum_congr rfl (fun a _ => h2 a), ← Finset.smul_sum]
      exact (smul_add c (σ (DEl h)) (∑ a, σ (DLb a h) * Wlin (F a))).symm }
  -- a uniform choice of determinacy sets for `σ`
  let Sσ : D → (K →₀ ℕ) → Finset (D × (K →₀ ℕ)) := fun d n => (hfd d n).choose
  have hSσ : ∀ (d : D) (n : K →₀ ℕ) (f f' : 𝒮(p,e,LaurentSeries ℂ)),
      (∀ t ∈ Sσ d n, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((σ f).coeff d).coeff n = ((σ f').coeff d).coeff n :=
    fun d n => (hfd d n).choose_spec
  -- `Φ` is determined coefficientwise
  have hΦ : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p,e,LaurentSeries ℂ),
      (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((Φ f).coeff d).coeff n = ((Φ f').coeff d).coeff n := by
    intro d n
    refine ⟨Sσ d n, fun f f' hEq => ?_⟩
    show ((Wlin (σ f)).coeff d).coeff n = ((Wlin (σ f')).coeff d).coeff n
    rw [hWlin_coeff, hWlin_coeff, hSσ d n f f' hEq]
  -- `Ψ` is determined coefficientwise
  have hΨ : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p,e,LaurentSeries ℂ),
      (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((Ψ f).coeff d).coeff n = ((Ψ f').coeff d).coeff n := by
    intro d n
    classical
    -- `σ` of the `b`-derivative of the argument, in the product with `Wlin (F b)`
    let sProd : K → Finset (D × (K →₀ ℕ)) := fun a =>
      ((novikovSuper_mul_finitelyDetermined hpos hfin (Wlin (F a)) d n).choose).biUnion
        fun u => (Sσ u.1 u.2).image fun t => (t.1, t.2 + Finsupp.single a 1)
    refine ⟨Sσ d n ∪ Finset.univ.biUnion sProd, fun f f' hEq => ?_⟩
    -- the `DEl` part only needs the coefficients on `Sσ d n`
    have h1 : ((σ (DEl f)).coeff d).coeff n = ((σ (DEl f')).coeff d).coeff n := by
      apply hSσ d n
      intro t ht
      show eL t.1 • (f.coeff t.1).coeff t.2 = eL t.1 • (f'.coeff t.1).coeff t.2
      rw [hEq t (Finset.mem_union_left _ ht)]
    -- each product term is determined by the coefficients on `sProd a`
    have h2 : ∀ a : K, ((σ (DLb a f) * Wlin (F a)).coeff d).coeff n =
        ((σ (DLb a f') * Wlin (F a)).coeff d).coeff n := by
      intro a
      have huu : ∀ u ∈ (novikovSuper_mul_finitelyDetermined hpos hfin (Wlin (F a)) d n).choose,
          ((σ (DLb a f)).coeff u.1).coeff u.2 = ((σ (DLb a f')).coeff u.1).coeff u.2 := by
        intro u hu
        apply hSσ u.1 u.2
        intro v hv
        have hv' : (v.1, v.2 + Finsupp.single a 1) ∈
            Sσ d n ∪ Finset.univ.biUnion sProd := by
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
          refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
          exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
        show (TauCeti.SuperMvPowerSeries.pderiv p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a (f.coeff v.1)).coeff v.2 =
          (TauCeti.SuperMvPowerSeries.pderiv p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a (f'.coeff v.1)).coeff v.2
        rw [TauCeti.SuperMvPowerSeries.coeff_pderiv, TauCeti.SuperMvPowerSeries.coeff_pderiv,
          hEq _ hv']
      exact ((novikovSuper_mul_finitelyDetermined hpos hfin (Wlin (F a)) d n).choose_spec
        (σ (DLb a f)) (σ (DLb a f')) huu).2
    -- now combine the pieces
    show ((σ (DEl f) + ∑ a, σ (DLb a f) * Wlin (F a)).coeff d).coeff n =
      ((σ (DEl f') + ∑ a, σ (DLb a f') * Wlin (F a)).coeff d).coeff n
    rw [NovikovSeries.coeff_add, NovikovSeries.coeff_add,
      SuperMvPowerSeries.coeff_add, SuperMvPowerSeries.coeff_add,
      NovikovSeries.coeff_sum, NovikovSeries.coeff_sum,
      superCoeff_sum, superCoeff_sum, h1]
    congr 1
    exact Finset.sum_congr rfl fun a _ => h2 a
  -- `Φ` and `Ψ` agree on monomials
  have hmono : ∀ t : D × (K →₀ ℕ),
      Φ e[p, LaurentSeries ℂ, t] = Ψ e[p, LaurentSeries ℂ, t] := by
    suffices H : ∀ (n : ℕ) (t : D × (K →₀ ℕ)), Finsupp.degree t.2 = n →
        Φ e[p, LaurentSeries ℂ, t] = Ψ e[p, LaurentSeries ℂ, t] from fun t => H _ t rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t ht
      rcases eq_or_ne t.2 0 with hm | hm
      · -- a pure scalar monomial
        have he0 : e[p, LaurentSeries ℂ, t] =
            (NovikovSeries.single t.1 1 : 𝒮(p,e,LaurentSeries ℂ)) := by
          show (NovikovSeries.single t.1 (TauCeti.SuperMvPowerSeries.monomial p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) t.2 1) : 𝒮(p,e,LaurentSeries ℂ)) = _
          rw [hm, ← TauCeti.SuperMvPowerSeries.one_def]
        have hσ0 : σ (NovikovSeries.single t.1 1) = NovikovSeries.single t.1 1 := by
          have h := hσbase t.1
          have he0' : (NovikovSeries.single t.1 1 : 𝒮(p,e,LaurentSeries ℂ)) =
              e[p, LaurentSeries ℂ, (t.1, 0)] := by
            show (NovikovSeries.single t.1 1 : 𝒮(p,e,LaurentSeries ℂ)) =
              NovikovSeries.single (t.1, 0).1 (TauCeti.SuperMvPowerSeries.monomial p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (t.1, 0).2 1)
            change NovikovSeries.single t.1
              (TauCeti.SuperMvPowerSeries.monomial p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) 0 1) = _
            rw [← TauCeti.SuperMvPowerSeries.one_def]
          rw [he0'] at h
          exact h
        have hΦ0 : Φ e[p, LaurentSeries ℂ, t] = eL t.1 • NovikovSeries.single t.1 1 := by
          show Wlin (σ e[p, LaurentSeries ℂ, t]) = _
          rw [he0, hσ0, hW1 t.1]
        have hΨ0 : Ψ e[p, LaurentSeries ℂ, t] = eL t.1 • NovikovSeries.single t.1 1 := by
          show σ (DEl e[p, LaurentSeries ℂ, t]) +
              ∑ b, σ (DLb b e[p, LaurentSeries ℂ, t]) * Wlin (F b) = _
          have hz : ∀ b, σ (DLb b e[p, LaurentSeries ℂ, t]) = 0 := by
            intro b
            rw [hDLb_single]
            show σ (NovikovSeries.single t.1 (TauCeti.SuperMvPowerSeries.pderiv p
              (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b
              (TauCeti.SuperMvPowerSeries.monomial p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) t.2 1))) = 0
            rw [show TauCeti.SuperMvPowerSeries.pderiv p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b
                (TauCeti.SuperMvPowerSeries.monomial p
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) t.2 1) = 0 from
              TauCeti.SuperMvPowerSeries.pderiv_monomial_of_eq_zero (by
                rw [hm]; exact Finsupp.zero_apply) 1,
              NovikovSeries.single_zero, map_zero]
          rw [Finset.sum_congr rfl (fun b _ => by rw [hz b, zero_mul]),
            Finset.sum_const_zero, add_zero, hDEl_single, hσsmul, he0, hσ0]
        rw [hΦ0, hΨ0]
      · -- split off the largest exponent
        classical
        have hne : t.2.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm
        let a := t.2.support.max' hne
        have ha : a ∈ t.2.support := Finset.max'_mem _ _
        have ha0 : t.2 a ≠ 0 := Finsupp.mem_support_iff.mp ha
        let m₁ := t.2 - Finsupp.single a 1
        have hdecomp : t.2 = m₁ + Finsupp.single a 1 :=
          (Finsupp.sub_add_single_one_cancel ha0).symm
        have hdeg : Finsupp.degree m₁ < n := by
          have h1 : n = Finsupp.degree m₁ + 1 := by
            rw [← ht, hdecomp, map_add, Finsupp.degree_single a 1]
          omega
        have hsub : (t.2 - Finsupp.single a 1).support ⊆ t.2.support := by
          intro x hx
          rw [Finsupp.mem_support_iff] at hx ⊢
          intro hx0
          apply hx
          rw [Finsupp.tsub_apply, Finsupp.single_apply, hx0]
          by_cases hxa : a = x
          · rw [ite_eq_left hxa]
            rfl
          · rw [ite_eq_right hxa]
            rfl
        have hsupp : ∀ b ∈ m₁.support, b ≤ a := by
          intro b hb
          exact Finset.le_max' _ _ (hsub hb)
        have he_split : (e[p, LaurentSeries ℂ, t] : 𝒮(p,e,LaurentSeries ℂ)) =
            e[p, LaurentSeries ℂ, (t.1, m₁)] * e[p, LaurentSeries ℂ, (0, Finsupp.single a 1)] := by
          show NovikovSeries.single t.1 (TauCeti.SuperMvPowerSeries.monomial p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) t.2 1) = _
          rw [hdecomp]
          exact (he_max hsupp).symm
        have hp : TauCeti.SuperMvPowerSeries.monomial p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) t.2 1 =
            TauCeti.SuperMvPowerSeries.monomial p
              (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) m₁ 1 *
              TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a := by
          rw [hdecomp, hmonX hsupp, ← TauCeti.SuperMvPowerSeries.X_def]
        -- the derivative splits off the largest exponent
        have hd2 (b : K) : DLb b e[p, LaurentSeries ℂ, (t.1, m₁)] *
              e[p, LaurentSeries ℂ, (0, Finsupp.single a 1)] =
            NovikovSeries.single t.1
              ((TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b
                  (TauCeti.SuperMvPowerSeries.monomial p
                    (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) m₁ 1)) *
                TauCeti.SuperMvPowerSeries.X p
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) := by
          rw [hDLb_single b t.1 _, NovikovSeries.single_mul_single, add_zero,
            ← TauCeti.SuperMvPowerSeries.X_def]
        -- the derivative splits off the largest exponent
        have hDLbt (b : K) : σ (DLb b e[p, LaurentSeries ℂ, t]) =
            (if b = a then σ e[p, LaurentSeries ℂ, (t.1, m₁)] else 0) +
              (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) •
                (σ (DLb b e[p, LaurentSeries ℂ, (t.1, m₁)]) * F a) := by
          have hD : DLb b e[p, LaurentSeries ℂ, t] =
              NovikovSeries.single t.1 (TauCeti.SuperMvPowerSeries.pderiv p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) b
                (TauCeti.SuperMvPowerSeries.monomial p
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) t.2 1)) :=
            hDLb_single b t.1 _
          rw [hD, hp, hpderiv_mul_X b a
            (TauCeti.SuperMvPowerSeries.monomial p
              (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) m₁ 1),
            NovikovSeries.single_add,
            hsingle_if t.1 b a
              (TauCeti.SuperMvPowerSeries.monomial p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) m₁ 1)]
          rw [map_add σ]
          by_cases hba : b = a
          · rw [ite_eq_left hba, ite_eq_left hba,
              hsnu _ _ _, hsnuσ _ _, ← hd2 b, map_mul σ, hσXf a]
          · rw [ite_eq_right hba, ite_eq_right hba, map_zero,
              hsnu _ _ _, hsnuσ _ _, ← hd2 b, map_mul σ, hσXf a]
        -- commuting the substituted series past a weighted component
        have hstep (b : K) : (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) •
            ((σ (DLb b e[p, LaurentSeries ℂ, (t.1, m₁)]) * F a) * Wlin (F b)) =
              (σ (DLb b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b)) * F a := by
          rw [mul_assoc, hSF b a, habsU' _ _ _, smul_smul, htau b a, one_smul, mul_assoc]
        have hMul (b : K) : σ (DLb b e[p, LaurentSeries ℂ, t]) * Wlin (F b) =
            (if b = a then σ e[p, LaurentSeries ℂ, (t.1, m₁)] else 0) * Wlin (F b) +
              (σ (DLb b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b)) * F a := by
          rw [hDLbt b, add_mul, habsU _ _ _, hstep b]
        have hSum : ∑ b, σ (DLb b e[p, LaurentSeries ℂ, t]) * Wlin (F b) =
            σ e[p, LaurentSeries ℂ, (t.1, m₁)] * F' a +
              (∑ b, σ (DLb b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b)) * F a := by
          rw [Finset.sum_congr rfl (fun b _ => hMul b), Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
              (fun b _ hba => by rw [ite_eq_right hba, zero_mul]), ite_eq_left rfl, hWf a]
          · rw [← Finset.sum_mul]
        have hlin : Wlin (σ e[p, LaurentSeries ℂ, (t.1, m₁)]) =
            eL t.1 • σ e[p, LaurentSeries ℂ, (t.1, m₁)] +
              ∑ b, σ (DLb b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b) := by
          have heq := ih _ hdeg (t.1, m₁) rfl
          rw [show Φ e[p, LaurentSeries ℂ, (t.1, m₁)] =
              Wlin (σ e[p, LaurentSeries ℂ, (t.1, m₁)]) from rfl] at heq
          rw [heq]
          show σ (DEl e[p, LaurentSeries ℂ, (t.1, m₁)]) +
              ∑ b, σ (DLb b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b) = _
          rw [hDEl_single, hσsmul]
        have hσsplit : σ e[p, LaurentSeries ℂ, t] =
            σ e[p, LaurentSeries ℂ, (t.1, m₁)] * F a := by
          rw [he_split, map_mul σ, hσXf a]
        have hΦm : Φ e[p, LaurentSeries ℂ, t] =
            σ e[p, LaurentSeries ℂ, (t.1, m₁)] * F' a +
              (eL t.1 • σ e[p, LaurentSeries ℂ, (t.1, m₁)] +
                ∑ b, σ (DLb b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b)) * F a := by
          show Wlin (σ e[p, LaurentSeries ℂ, t]) = _
          rw [hσsplit, hWderiv, hWf, hlin]
        have hΨm : Ψ e[p, LaurentSeries ℂ, t] =
            eL t.1 • (σ e[p, LaurentSeries ℂ, (t.1, m₁)] * F a) +
              (σ e[p, LaurentSeries ℂ, (t.1, m₁)] * F' a +
                (∑ b, σ (DLb b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b)) * F a) := by
          show σ (DEl e[p, LaurentSeries ℂ, t]) +
              ∑ b, σ (DLb b e[p, LaurentSeries ℂ, t]) * Wlin (F b) = _
          rw [hDEl_single, hσsmul, hσsplit, hSum]
        rw [hΦm, hΨm, add_mul, habsL]
        ac_rfl
  -- `Φ` and `Ψ` agree everywhere
  have hΦΨ : Φ = Ψ := novikovSuper_linearMap_ext hΦ hΨ hmono
  calc out' = Wlin out := hout'W
    _ = Wlin (σ g) := by rw [hout]
    _ = Ψ g := by rw [← hΦΨ]; rfl
    _ = σ (DEl g) + ∑ a, σ (DLb a g) * Wlin (F a) := rfl
    _ = σ g₀ + ∑ a, σ (g' a) * F' a := by
        rw [← hDEl_g₀]
        congr 1
        exact Finset.sum_congr rfl (fun a _ => by rw [hDLb_g' a, hWf a])
    _ = out₀ + ∑ a, c a * F' a := by
        rw [← hout₀']
        congr 1
        exact Finset.sum_congr rfl (fun a _ => by rw [← hcσ a])
#check @HodgeAtoms.novikovSuperSubstitution_eulerDerivative
