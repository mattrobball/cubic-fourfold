module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import StacksFrontier.AlgebraicGeometry.Spaces.DimensionZeroOverFieldSpecialization

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two comparable points of a scheme over a field, lying over a common
point of a chart scheme with algebraic residue fields over that point,
coincide: their residue fields have the same transcendence degree over the
field, so the specialization between them is trivial. Step of
`cartesian_generic_fibre_antichain`. -/
@[blueprint "cartesian_generic_fibre_antichain_chart_eq"]
theorem cartesianGenericFibreAntichain_chartEq {K : Type u} [Field K]
    {C UT : Scheme.{u}} (fT : C ⟶ UT)
    (pT : UT ⟶ Spec (CommRingCat.of K)) (pC : C ⟶ Spec (CommRingCat.of K))
    (hpC : pC = fT ≫ pT) (hfin : LocallyOfFiniteType pC)
    (c c' : C) (hsp : c' ⤳ c) (hfT : fT c' = fT c)
    (halg : letI := (fT.residueFieldMap c).hom.toAlgebra
      Algebra.IsAlgebraic (UT.residueField (fT c)) (C.residueField c))
    (halg' : letI := (fT.residueFieldMap c').hom.toAlgebra
      Algebra.IsAlgebraic (UT.residueField (fT c')) (C.residueField c')) :
    c' = c := by
  classical
  subst hpC
  have key : ∀ x : C,
      @Algebra.IsAlgebraic (UT.residueField (fT x)) (C.residueField x) _ _
        (fT.residueFieldMap x).hom.toAlgebra →
      Cardinal.toENat
          (@Algebra.trdeg ((Spec (CommRingCat.of K)).residueField ((fT ≫ pT) x))
            (C.residueField x) _ _ ((fT ≫ pT).residueFieldMap x).hom.toAlgebra) =
        Cardinal.toENat
          (@Algebra.trdeg ((Spec (CommRingCat.of K)).residueField (pT (fT x)))
            (UT.residueField (fT x)) _ _ (pT.residueFieldMap (fT x)).hom.toAlgebra) := by
    intro x halgx
    letI : Algebra ((Spec (CommRingCat.of K)).residueField ((fT ≫ pT) x))
        (UT.residueField (fT x)) :=
      (pT.residueFieldMap (fT x)).hom.toAlgebra
    letI : Algebra (UT.residueField (fT x)) (C.residueField x) :=
      (fT.residueFieldMap x).hom.toAlgebra
    letI : Algebra ((Spec (CommRingCat.of K)).residueField ((fT ≫ pT) x))
        (C.residueField x) :=
      ((fT ≫ pT).residueFieldMap x).hom.toAlgebra
    haveI : Algebra.IsAlgebraic (UT.residueField (fT x)) (C.residueField x) := halgx
    haveI : IsScalarTower ((Spec (CommRingCat.of K)).residueField ((fT ≫ pT) x))
        (UT.residueField (fT x)) (C.residueField x) := by
      apply IsScalarTower.of_algebraMap_eq
      intro r
      have hcomp := AlgebraicGeometry.Scheme.residueFieldMap_comp (f := fT) pT x
      have hr := congrArg (fun φ => φ.hom r) hcomp
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hr
      exact hr
    have htrdeg := trdeg_add_eq (A := (C.residueField x))
      ((Spec (CommRingCat.of K)).residueField ((fT ≫ pT) x)) (UT.residueField (fT x))
    have h0 : Algebra.trdeg (UT.residueField (fT x)) (C.residueField x) = 0 :=
      trdeg_eq_zero
    rw [h0, add_zero] at htrdeg
    exact congrArg Cardinal.toENat htrdeg.symm
  apply Stacks.AlgebraicGeometry.eq_of_specializes_of_trdeg_eq (fT ≫ pT) hfin hsp
  exact (key c' halg').trans (by
    rw [hfT]
    exact (key c halg).symm)

end HodgeAtoms.Stack
