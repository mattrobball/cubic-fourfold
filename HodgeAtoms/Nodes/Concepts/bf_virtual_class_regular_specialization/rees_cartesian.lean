module

public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.RingHom.Flat
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
import HodgeAtoms.Nodes.«def».chow.deformation_space.rigidity
import TauCeti.RingTheory.ReesAlgebra.Extended
import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- For a flat ring map and an ideal whose extension is the second ideal, the
extended Rees algebra of the second ideal is the base change of that of the
first, compatibly with the parameters: the square of spectra is Cartesian. -/
theorem regularSpecialization_reesCartesian {R S : Type} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (f : R →+* S) (hf : f.Flat) (e : I.map f = J) :
    let a := extendedReesAlgebra.map f e.le
    IsPullback (Spec.map (CommRingCat.ofHom a))
      (Spec.map (CommRingCat.ofHom (algebraMap S (extendedReesAlgebra J))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (extendedReesAlgebra I))))
      (Spec.map (CommRingCat.ofHom f)) ∧
      a (extendedReesAlgebra.param I) = extendedReesAlgebra.param J := by
  intro a
  obtain ⟨k, hk, hkt⟩ := exists_extendedRees_isPullback (CommRingCat.ofHom f) hf I J e.symm
  let eI : CommRingCat.of (extendedReesAlgebra I) ≅
      CommRingCat.of ↥I.extendedReesAlgebra :=
    (extendedReesAlgebra.invertEquiv I).toRingEquiv.toCommRingCatIso
  let eJ : CommRingCat.of (extendedReesAlgebra J) ≅
      CommRingCat.of ↥J.extendedReesAlgebra :=
    (extendedReesAlgebra.invertEquiv J).toRingEquiv.toCommRingCatIso
  set kk : CommRingCat.of (extendedReesAlgebra I) ⟶
      CommRingCat.of (extendedReesAlgebra J) :=
    eI.hom ≫ k ≫ eJ.inv with hkk_def
  let b : extendedReesAlgebra I →+* extendedReesAlgebra J := kk.hom
  have hb_apply : ∀ x : extendedReesAlgebra I,
      b x = (extendedReesAlgebra.invertEquiv J).symm
        (k.hom (extendedReesAlgebra.invertEquiv I x)) := by
    intro x
    rfl
  have hparamI : extendedReesAlgebra.invertEquiv I (extendedReesAlgebra.param I) =
      Ideal.extendedReesAlgebra.tInv I := by
    apply Subtype.ext
    have hval := extendedReesAlgebra.invertEquiv_apply I (extendedReesAlgebra.param I)
    simpa only [Subalgebra.val_apply, extendedReesAlgebra.param_coe,
      LaurentPolynomial.invert_T, Ideal.extendedReesAlgebra.coe_tInv] using hval
  have hparamJ : extendedReesAlgebra.invertEquiv J (extendedReesAlgebra.param J) =
      Ideal.extendedReesAlgebra.tInv J := by
    apply Subtype.ext
    have hval := extendedReesAlgebra.invertEquiv_apply J (extendedReesAlgebra.param J)
    simpa only [Subalgebra.val_apply, extendedReesAlgebra.param_coe,
      LaurentPolynomial.invert_T, Ideal.extendedReesAlgebra.coe_tInv] using hval
  have hbase_a : ∀ r : R, a (algebraMap R (extendedReesAlgebra I) r) =
      algebraMap S (extendedReesAlgebra J) (f r) := by
    intro r
    apply Subtype.ext
    change AddMonoidAlgebra.mapRingHom ℤ f
        ((algebraMap R (extendedReesAlgebra I) r : extendedReesAlgebra I) :
          LaurentPolynomial R) =
      ((algebraMap S (extendedReesAlgebra J) (f r) : extendedReesAlgebra J) :
        LaurentPolynomial S)
    ext n
    simp
  have hparam_a : a (extendedReesAlgebra.param I) = extendedReesAlgebra.param J := by
    apply Subtype.ext
    change AddMonoidAlgebra.mapRingHom ℤ f
        ((extendedReesAlgebra.param I : extendedReesAlgebra I) : LaurentPolynomial R) =
      ((extendedReesAlgebra.param J : extendedReesAlgebra J) : LaurentPolynomial S)
    rw [extendedReesAlgebra.param_coe, extendedReesAlgebra.param_coe,
      LaurentPolynomial.mapRingHom_T]
  have hsquare : ∀ r : R, k.hom (algebraMap R ↥I.extendedReesAlgebra r) =
      algebraMap S ↥J.extendedReesAlgebra (f r) := by
    have hring : CommRingCat.ofHom (algebraMap R ↥I.extendedReesAlgebra) ≫ k =
        CommRingCat.ofHom f ≫
          CommRingCat.ofHom (algebraMap S ↥J.extendedReesAlgebra) := by
      apply AlgebraicGeometry.Spec.map_injective
      rw [AlgebraicGeometry.Spec.map_comp, AlgebraicGeometry.Spec.map_comp]
      exact hk.w
    intro r
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hring) r
    simpa [CommRingCat.comp_apply] using h
  have hb_base : ∀ r : R, b (algebraMap R (extendedReesAlgebra I) r) =
      algebraMap S (extendedReesAlgebra J) (f r) := by
    intro r
    rw [hb_apply, (extendedReesAlgebra.invertEquiv I).commutes r, hsquare r]
    rw [← (extendedReesAlgebra.invertEquiv J).commutes (f r)]
    simp
  have hb_param : b (extendedReesAlgebra.param I) = extendedReesAlgebra.param J := by
    rw [hb_apply, hparamI, hkt, ← hparamJ]
    simp
  have hregParamJ : IsSMulRegular (extendedReesAlgebra J) (extendedReesAlgebra.param J) := by
    intro x y h
    apply Subtype.ext
    have h1 : LaurentPolynomial.T 1 * (x : LaurentPolynomial S) =
        LaurentPolynomial.T 1 * (y : LaurentPolynomial S) := by
      have h2 := congrArg Subtype.val h
      simpa only [smul_eq_mul, Subalgebra.coe_mul, extendedReesAlgebra.param_coe] using h2
    have h3 := congrArg (LaurentPolynomial.T (-1) * ·) h1
    simpa only [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, one_mul] using h3
  have hkkpb : IsPullback (Spec.map kk)
      (Spec.map (CommRingCat.ofHom (algebraMap S (extendedReesAlgebra J))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (extendedReesAlgebra I))))
      (Spec.map (CommRingCat.ofHom f)) := by
    have heJhom : (Scheme.Spec.mapIso eJ.op).symm.hom = Spec.map eJ.inv := by simp
    have heIhom : (Scheme.Spec.mapIso eI.op).symm.hom = Spec.map eI.inv := by simp
    refine hk.of_iso' (Scheme.Spec.mapIso eJ.op).symm (Scheme.Spec.mapIso eI.op).symm
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [heJhom, heIhom, hkk_def]
      simp only [← AlgebraicGeometry.Spec.map_comp]
      congr 1
      simp
    · rw [heJhom]
      simp only [Iso.refl_hom, Category.comp_id, ← AlgebraicGeometry.Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s
      show (extendedReesAlgebra.invertEquiv J).symm
          (algebraMap S ↥J.extendedReesAlgebra s) =
        algebraMap S (extendedReesAlgebra J) s
      rw [← (extendedReesAlgebra.invertEquiv J).commutes s]
      simp
    · rw [heIhom]
      simp only [Iso.refl_hom, Category.comp_id, ← AlgebraicGeometry.Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      show (extendedReesAlgebra.invertEquiv I).symm
          (algebraMap R ↥I.extendedReesAlgebra r) =
        algebraMap R (extendedReesAlgebra I) r
      rw [← (extendedReesAlgebra.invertEquiv I).commutes r]
      simp
    · simp
  have hba : b = a := by
    let p : ↥I.extendedReesAlgebra →+* extendedReesAlgebra J :=
      b.comp (extendedReesAlgebra.invertEquiv I).symm.toRingHom
    let q : ↥I.extendedReesAlgebra →+* extendedReesAlgebra J :=
      a.comp (extendedReesAlgebra.invertEquiv I).symm.toRingHom
    have hpq : p = q := by
      apply extendedRees_ringHom_ext I p q
      · intro r
        have hsymm : (extendedReesAlgebra.invertEquiv I).symm
            (algebraMap R ↥I.extendedReesAlgebra r) =
            algebraMap R (extendedReesAlgebra I) r := by
          rw [← (extendedReesAlgebra.invertEquiv I).commutes r]
          simp
        show b ((extendedReesAlgebra.invertEquiv I).symm
            (algebraMap R ↥I.extendedReesAlgebra r)) =
          a ((extendedReesAlgebra.invertEquiv I).symm
            (algebraMap R ↥I.extendedReesAlgebra r))
        rw [hsymm, hb_base r, hbase_a r]
      · have hsymmI : (extendedReesAlgebra.invertEquiv I).symm
            (Ideal.extendedReesAlgebra.tInv I) =
            extendedReesAlgebra.param I := by
          rw [← hparamI]
          simp
        show b ((extendedReesAlgebra.invertEquiv I).symm
            (Ideal.extendedReesAlgebra.tInv I)) =
          a ((extendedReesAlgebra.invertEquiv I).symm
            (Ideal.extendedReesAlgebra.tInv I))
        rw [hsymmI, hb_param, hparam_a]
      · have hpeq : p (Ideal.extendedReesAlgebra.tInv I) =
            extendedReesAlgebra.param J := by
          have hsymmI : (extendedReesAlgebra.invertEquiv I).symm
              (Ideal.extendedReesAlgebra.tInv I) =
              extendedReesAlgebra.param I := by
            rw [← hparamI]
            simp
          show b ((extendedReesAlgebra.invertEquiv I).symm
              (Ideal.extendedReesAlgebra.tInv I)) =
            extendedReesAlgebra.param J
          rw [hsymmI, hb_param]
        rw [hpeq]
        exact hregParamJ
    apply RingHom.ext
    intro x
    have h := DFunLike.congr_fun hpq (extendedReesAlgebra.invertEquiv I x)
    simpa [p, q] using h
  refine ⟨?_, hparam_a⟩
  have hkk_eq : kk = CommRingCat.ofHom a := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    show b x = a x
    exact DFunLike.congr_fun hba x
  rw [← hkk_eq]
  exact hkkpb

end HodgeAtoms.Stack
