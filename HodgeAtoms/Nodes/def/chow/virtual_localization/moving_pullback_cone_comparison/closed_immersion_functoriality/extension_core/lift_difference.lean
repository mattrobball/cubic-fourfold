module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Derivation.ToSquareZero

public section
namespace HodgeAtoms.Stack

/-- The difference of two lifts of a centre map is a semilinear functional on ambient
differentials valued in the conormal module, with scalars given by the centre map itself. -/
theorem coneSpecialization_liftDifference {k R A : Type} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] (I : Ideal A) (a : R →ₐ[k] A ⧸ I)
    (f g : R →ₐ[k] A ⧸ I ^ 2) :
    let π := Ideal.Quotient.factorₐ k (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0))
    π.comp f = a → π.comp g = a →
    ∃ l : KaehlerDifferential k R →ₛₗ[a.toRingHom] I.Cotangent,
      ∀ x, I.cotangentToQuotientSquare (l (KaehlerDifferential.D k R x)) = f x - g x := by
  intro π hf hg
  let := g.toAlgebra
  have : IsScalarTower k R (A ⧸ I ^ 2) := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have eq : (Ideal.Quotient.mkₐ k I.cotangentIdeal).comp f =
      IsScalarTower.toAlgHom k R ((A ⧸ I ^ 2) ⧸ I.cotangentIdeal) := by
    ext x
    change Ideal.Quotient.mk _ (f x) = Ideal.Quotient.mk _ (g x)
    rw [Ideal.Quotient.eq]
    have hπ : π (f x - g x) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun (hf.trans hg.symm) x)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f x - g x)
    rw [← hy] at hπ ⊢
    exact Ideal.mk_mem_cotangentIdeal.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hπ)
  let d := derivationToSquareZeroOfLift I.cotangentIdeal I.cotangentIdeal_square f eq
  let t := d.liftKaehlerDifferential
  let l : KaehlerDifferential k R →ₛₗ[a.toRingHom] I.Cotangent :=
    { toFun := fun x => I.cotangentEquivIdeal.symm (t x)
      map_add' := by intros; rw [map_add, map_add]
      map_smul' := by
        intro r x
        rw [map_smul]
        change I.cotangentEquivIdeal.symm (g r • t x) = a r • I.cotangentEquivIdeal.symm (t x)
        have hr : π (g r) = a r := DFunLike.congr_fun hg r
        rw [← hr]
        obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (g r)
        rw [← hz]
        change I.cotangentEquivIdeal.symm (algebraMap A (A ⧸ I ^ 2) z • t x) =
          algebraMap A (A ⧸ I) z • I.cotangentEquivIdeal.symm (t x)
        rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul] }
  refine ⟨l, fun x => ?_⟩
  change I.cotangentToQuotientSquare (I.cotangentEquivIdeal.symm
    (d.liftKaehlerDifferential (KaehlerDifferential.D k R x))) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, ← Ideal.cotangentEquivIdeal_apply,
    LinearEquiv.apply_symm_apply]
  rfl

end HodgeAtoms.Stack
