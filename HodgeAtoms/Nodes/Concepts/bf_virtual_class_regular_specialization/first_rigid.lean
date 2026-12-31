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

/-- On Rees spectra the base and positive parameter determine a morphism. -/
theorem regularSpecialization_firstRigid {R S : Type} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S)
    (k l : Spec (.of (extendedReesAlgebra J)) ⟶ Spec (.of (extendedReesAlgebra I)))
    (h : k ≫ Spec.map (CommRingCat.ofHom (algebraMap R (extendedReesAlgebra I))) =
      l ≫ Spec.map (CommRingCat.ofHom (algebraMap R (extendedReesAlgebra I))))
    (hk : k.appTop ((Scheme.ΓSpecIso (.of (extendedReesAlgebra I))).inv
      (extendedReesAlgebra.param I)) =
        (Scheme.ΓSpecIso (.of (extendedReesAlgebra J))).inv (extendedReesAlgebra.param J))
    (hl : l.appTop ((Scheme.ΓSpecIso (.of (extendedReesAlgebra I))).inv
      (extendedReesAlgebra.param I)) =
        (Scheme.ΓSpecIso (.of (extendedReesAlgebra J))).inv (extendedReesAlgebra.param J)) :
    k = l := by
  let g := Scheme.ΓSpecIso (.of (extendedReesAlgebra I))
  let t := Scheme.ΓSpecIso (.of (extendedReesAlgebra J))
  let a := (g.inv ≫ k.appTop ≫ t.hom).hom
  let b := (g.inv ≫ l.appTop ≫ t.hom).hom
  have ha : a (extendedReesAlgebra.param I) = extendedReesAlgebra.param J := by
    change t.hom (k.appTop (g.inv (extendedReesAlgebra.param I))) = _
    unfold g t
    rw [hk]
    simp
  have hb : b (extendedReesAlgebra.param I) = extendedReesAlgebra.param J := by
    change t.hom (l.appTop (g.inv (extendedReesAlgebra.param I))) = _
    unfold g t
    rw [hl]
    simp
  have hbase : ∀ r, b (algebraMap R (extendedReesAlgebra I) r) =
      a (algebraMap R (extendedReesAlgebra I) r) := by
    have h1 := congrArg (fun f => (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ t.hom) h
    simp only [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality] at h1
    simp only [Category.assoc] at h1
    exact fun r => ConcreteCategory.congr_hom h1.symm r
  have hparamI : extendedReesAlgebra.invertEquiv I (extendedReesAlgebra.param I) =
      Ideal.extendedReesAlgebra.tInv I := by
    apply Subtype.ext
    have hval := extendedReesAlgebra.invertEquiv_apply I (extendedReesAlgebra.param I)
    simpa only [Subalgebra.val_apply, extendedReesAlgebra.param_coe,
      LaurentPolynomial.invert_T, Ideal.extendedReesAlgebra.coe_tInv] using hval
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
        rw [hsymm, hbase r]
      · have hsymmI : (extendedReesAlgebra.invertEquiv I).symm
            (Ideal.extendedReesAlgebra.tInv I) =
            extendedReesAlgebra.param I := by
          rw [← hparamI]
          simp
        show b ((extendedReesAlgebra.invertEquiv I).symm
            (Ideal.extendedReesAlgebra.tInv I)) =
          a ((extendedReesAlgebra.invertEquiv I).symm
            (Ideal.extendedReesAlgebra.tInv I))
        rw [hsymmI, hb, ha]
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
          rw [hsymmI, hb]
        rw [hpeq]
        exact hregParamJ
    apply RingHom.ext
    intro x
    have h := DFunLike.congr_fun hpq (extendedReesAlgebra.invertEquiv I x)
    simpa [p, q] using h
  apply ext_of_isAffine
  rw [← cancel_epi g.inv, ← cancel_mono t.hom, Category.assoc, Category.assoc]
  exact CommRingCat.hom_ext hba.symm
end HodgeAtoms.Stack
