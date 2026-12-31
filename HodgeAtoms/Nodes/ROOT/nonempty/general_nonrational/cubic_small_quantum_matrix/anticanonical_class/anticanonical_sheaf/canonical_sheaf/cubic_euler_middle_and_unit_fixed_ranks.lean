module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- For any scheme with a morphism to projective five-space, the six pulled-back twists and
the structure sheaf have their expected finite locally free ranks. -/
@[blueprint "cubic_euler_middle_and_unit_fixed_ranks"]
theorem cubicEulerMiddleAndUnitFixedRanks (T : Scheme) (f : T ⟶ Proj A) :
    let O_T : ℤ → T.Modules := fun k =>
      (Scheme.Modules.pullback f).obj (Proj.twistingSheaf A k)
    let S_T : T.Modules := ∐ fun (_ : Fin 6) => O_T (-1 : ℤ)
    let O_T_unit : T.Modules := SheafOfModules.unit T.ringCatSheaf
    ∃ hS : Scheme.Modules.isFiniteLocallyFree T S_T,
      FiniteLocallyFreeSheaf.isConstantRank T 6 (⟨S_T, hS⟩ : FiniteLocallyFreeSheaf T) ∧
      ∃ hO : Scheme.Modules.isFiniteLocallyFree T O_T_unit,
        FiniteLocallyFreeSheaf.isConstantRank T 1 (⟨O_T_unit, hO⟩ : FiniteLocallyFreeSheaf T) := by
  classical
  intro O_T S_T O_T_unit
  let L := O_T (-1)
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A)
      (Proj.twistingSheaf A (-1)) :=
    Proj.isInvertible_twistingSheaf_polynomial (R := ℂ) (I := Fin 6) (-1)
  have hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T L :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback f _
  let rankOne (M : T.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T M) :=
    (InvertibleSheaf.toFixedRankOne T).obj ⟨M, hM⟩
  have rankOne_obj (M : T.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T M) :
      (rankOne M hM).obj.obj = M := by
    simp only [rankOne, InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  let E₁ := rankOne L hL
  let S (r : ℕ) : T.Modules := ∐ fun _ : Fin r => L
  have splitSum (r : ℕ) : S (r + 1) ≅ L ⊞ S r :=
    (colimit.isColimit _).coconePointUniqueUpToIso
      (extendCofanIsColimit (fun _ : Fin (r + 1) => L)
        (colimit.isColimit _) (BinaryBiproduct.isColimit L (S r)))
  have sumRank (n : ℕ) : ∃ E : FiniteLocallyFreeSheaf.FixedRank T (n + 1),
      Nonempty (E.obj.obj ≅ S (n + 1)) := by
    induction n with
    | zero =>
      exact ⟨E₁, ⟨eqToIso (rankOne_obj L hL) ≪≫
        (coproductUniqueIso (fun _ : Fin 1 => L)).symm⟩⟩
    | succ n ih =>
      obtain ⟨E, ⟨sumIso⟩⟩ := ih
      exact ⟨E.biprod E₁, ⟨E.biprodObjIso E₁ ≪≫ biprod.braiding _ _ ≪≫
        biprod.mapIso (eqToIso (rankOne_obj L hL)) sumIso ≪≫ (splitSum (n + 1)).symm⟩⟩
  have transport {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank T r) {M : T.Modules}
      (e : E.obj.obj ≅ M) : ∃ h : Scheme.Modules.isFiniteLocallyFree T M,
        FiniteLocallyFreeSheaf.isConstantRank T r (⟨M, h⟩ : FiniteLocallyFreeSheaf T) := by
    let h := (Scheme.Modules.isFiniteLocallyFree T).prop_of_iso e E.obj.property
    exact ⟨h, (FiniteLocallyFreeSheaf.isConstantRank T r).prop_of_iso
      (ObjectProperty.isoMk _ e : E.obj ≅ ⟨M, h⟩) E.property⟩
  obtain ⟨E, ⟨e⟩⟩ := sumRank 5
  obtain ⟨hS, hrank⟩ := transport E (M := S_T) e
  have hunit : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T O_T_unit :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit T
  exact ⟨hS, hrank, transport (rankOne O_T_unit hunit) (eqToIso (rankOne_obj O_T_unit hunit))⟩

end HodgeAtoms
