module

public import TauCeti.RingTheory.Node.Jacobian.Locus
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

public section
open TauCeti NodeAlgebra
namespace HodgeAtoms

/-- Neither coordinate can vanish in the germ at a node. In particular
a domain germ of the total space forces the smoothing parameter to be
nonzero there. -/
theorem bigJFixed_smoothing_parameter {R : Type*} [CommRing R] (t : R)
    (P : Ideal (NodeAlgebra R t)) [P.IsPrime]
    (hx : coord t 0 ∈ P) (hy : coord t 1 ∈ P)
    (A : Type*) [CommRing A] [Algebra (NodeAlgebra R t) A]
    [IsLocalization.AtPrime A P] [IsDomain A] :
    let f := algebraMap (NodeAlgebra R t) A
    f (coord t 0) ≠ 0 ∧ f (coord t 1) ≠ 0 ∧ f (algebraMap R _ t) ≠ 0 := by
  intro f
  let B := R ⧸ Ideal.span {t}
  let φ : R →+* Polynomial B := Polynomial.C.comp (Ideal.Quotient.mk _)
  have ht : φ t = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      (show t ∈ Ideal.span {t} from Ideal.subset_span rfl), map_zero]
  have aux (i : Fin 2) (x y : Polynomial B) (h : x*y = φ t)
      (h₁ : Polynomial.eval 0 x = 0) (h₂ : Polynomial.eval 0 y = 0)
      (hi : ![x,y] i = Polynomial.X) : f (coord t i) ≠ 0 := by
    let g := liftRingHom φ x y h
    have eq : (Polynomial.evalRingHom (0 : B)).comp g = (evalZero t).toRingHom := by
      apply NodeAlgebra.ringHom_ext
      · intro r
        simp [g, liftRingHom_algebraMap, φ, B]
      · simpa [g, liftRingHom_coord] using h₁
      · simpa [g, liftRingHom_coord] using h₂
    intro hz
    obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl A _).mp hz
    have hg := congrArg g hs
    rw [map_mul, map_zero, show g (coord t i) = Polynomial.X from
      (liftRingHom_coord φ x y h i).trans hi] at hg
    have hgs : g s = 0 := Polynomial.isRegular_X.right (hg.trans (zero_mul _).symm)
    have hm : (s : NodeAlgebra R t) ∈ jacobianIdeal t := by
      rw [jacobianIdeal_eq_ker_evalZero, RingHom.mem_ker, ← eq,
        RingHom.comp_apply, hgs, map_zero]
    rw [jacobianIdeal_def] at hm
    exact s.property ((Ideal.span_le.mpr (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))) hm)
  have h₀ := aux 0 Polynomial.X 0 (by rw [ht,mul_zero]) (by simp) (by simp) rfl
  have h₁ := aux 1 0 Polynomial.X (by rw [ht,zero_mul]) (by simp) (by simp) rfl
  refine ⟨h₀,h₁,?_⟩
  rw [← coord_zero_mul_coord_one, map_mul]
  exact mul_ne_zero h₀ h₁

end HodgeAtoms
