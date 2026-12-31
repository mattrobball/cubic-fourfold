module

public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.HahnSeries.Map

public noncomputable section

open TauCeti
namespace HodgeAtoms

local notation "Loop(" p "," e ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ e

/-- Commutation of a polynomial initial matrix with a constant matrix passes
to the Laurent loop whose origin has the same coefficients in nonnegative
powers and vanishes in negative powers. -/
theorem comparisonLoop_origin_commute
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (U : Matrix K K ℂ)
    (B : Matrix K K (LaurentSeries (Polynomial ℂ))) (Ψ : Matrix K K Loop(p,e))
    (hc : let M := U.map (fun a => (HahnSeries.C (Polynomial.C a) : LaurentSeries (Polynomial ℂ)))
          M * B = B * M)
    (h : ∀ i j k z, ((((Ψ i j).coeff 0).coeff 0).coeff k).coeff z =
      if 0 ≤ z then ((B i j).coeff k).coeff z.toNat else 0) :
    let origin (a : Loop(p,e)) : Loop(p,e) := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let T : Matrix K K Loop(p,e) := U.map fun a => NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C a)))
    T * Ψ.map origin = Ψ.map origin * T := by
  intro origin T
  let L := LaurentSeries (LaurentPolynomial ℂ)
  let S := SuperMvPowerSeries p (AlgHom.id L L)
  let inc : S →+* Loop(p,e) :=
    { toFun := NovikovSeries.single 0
      map_zero' := NovikovSeries.single_zero _
      map_one' := rfl
      map_add' := NovikovSeries.single_add _
      map_mul' := fun a b => by rw [NovikovSeries.single_mul_single, zero_add] }
  let f : LaurentSeries (Polynomial ℂ) →+* L := HahnSeries.mapRingHom Polynomial.toLaurent
  let lift := (inc.comp (SuperMvPowerSeries.C p (AlgHom.id L L))).comp f
  let M := U.map (fun a => (HahnSeries.C (Polynomial.C a) : LaurentSeries (Polynomial ℂ)))
  have hM : M.map lift = T := by
    apply Matrix.ext
    intro i j
    change inc (SuperMvPowerSeries.C p (AlgHom.id L L)
      (HahnSeries.mapRingHom Polynomial.toLaurent
        (HahnSeries.C (Polynomial.C (U i j)) : LaurentSeries (Polynomial ℂ)))) = _
    rw [HahnSeries.C_apply, HahnSeries.mapRingHom_single, Polynomial.toLaurent_C]
    rfl
  have hB : B.map lift = Ψ.map origin := by
    apply Matrix.ext
    intro i j
    have he : f (B i j) = ((Ψ i j).coeff 0).coeff 0 := by
      apply HahnSeries.ext
      funext k
      rw [show f = HahnSeries.mapRingHom Polynomial.toLaurent from rfl,
        HahnSeries.coeff_mapRingHom]
      apply LaurentPolynomial.ext
      intro z
      rw [h]
      split
      next hz =>
        have hn := LaurentPolynomial.coeff_toLaurent_natCast ((B i j).coeff k) z.toNat
        rw [Int.toNat_of_nonneg hz] at hn
        exact hn
      next hz =>
        rw [LaurentPolynomial.coeff_toLaurent]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨n, rfl⟩
        exact hz (Int.natCast_nonneg n)
    exact congrArg (fun x => inc (SuperMvPowerSeries.C p (AlgHom.id L L) x)) he
  have hm : M * B = B * M := hc
  rw [← hM, ← hB, ← Matrix.map_mul, ← Matrix.map_mul, hm]

end HodgeAtoms
