module
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
public section
open AlgebraicGeometry CategoryTheory TauCeti.SplitTorus
open scoped MonObj
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (groupScheme ℂ (ULift.{0} (Fin 1)))

/-- The torsion subgroup of the complex torus is divisible. -/
theorem bigJFixed_torus_root (g : Over.mk (𝟙 S) ⟶ T) (hg : IsOfFinOrder g)
    (n : ℕ) (hn : 0 < n) :
    ∃ h : Over.mk (𝟙 S) ⟶ T, IsOfFinOrder h ∧ h ^ n = g := by
  have he : ((S).asOver S).hom = 𝟙 S := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
    rw [show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) by ext; rfl,
      Spec.map_id]
  have key : ∀ (f : S ⟶ S), f = ((S).asOver S).hom → ∀ g' : Over.mk f ⟶ T,
      IsOfFinOrder g' → ∃ h' : Over.mk f ⟶ T, IsOfFinOrder h' ∧ h' ^ n = g' := by
    intro f hf g' hg'
    subst hf
    let e := schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift.{0} (Fin 1))
    have hroot : ∀ i, ∃ w : ℂ, w ^ n = ((e g' i : ℂˣ) : ℂ) := fun i =>
      IsAlgClosed.exists_pow_nat_eq ((e g' i : ℂˣ) : ℂ) hn
    choose w hw using hroot
    have hw0 : ∀ i, w i ≠ 0 := by
      intro i hi
      have h1 : (w i) ^ n = 0 := by rw [hi]; exact zero_pow hn.ne'
      rw [hw i] at h1
      exact (e g' i).ne_zero h1
    let v : ULift.{0} (Fin 1) → ℂˣ := fun i => Units.mk0 (w i) (hw0 i)
    have hpow : (e.symm v) ^ n = g' := by
      apply e.injective
      rw [map_pow]
      show (e (e.symm v)) ^ n = e g'
      rw [MulEquiv.apply_symm_apply]
      funext i
      apply Units.ext
      show (((v i) ^ n : ℂˣ) : ℂ) = _
      rw [Units.val_pow_eq_pow_val]
      show (w i) ^ n = _
      exact hw i
    refine ⟨e.symm v, ?_, hpow⟩
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n * orderOf g', Nat.mul_pos hn hg'.orderOf_pos, ?_⟩
    exact (pow_mul (e.symm v) n (orderOf g')).trans
      ((congrArg (· ^ orderOf g') hpow).trans (pow_orderOf_eq_one g'))
  exact key (𝟙 S) he.symm g hg

end HodgeAtoms
