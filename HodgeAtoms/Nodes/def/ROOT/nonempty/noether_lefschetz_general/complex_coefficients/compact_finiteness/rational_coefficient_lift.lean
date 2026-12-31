module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Field.ULift
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Rational singular homology over `ℚ` and over its universe lift

Tau Ceti's finiteness theorems for singular homology (for instance
`TauCeti.finite_singularHomology_of_finiteCWType`) take the coefficient ring in the universe of
the space, so for a space `X : Type u` rational coefficients appear as the field `ULift.{u} ℚ`.
Our rational singular homology is computed in `ModuleCat.{u} ℚ` with the coefficient module
`ULift.{u} ℚ`. The ring isomorphism `ℚ ≃+* ULift.{u} ℚ` identifies the two module categories
(restriction of scalars is an exact equivalence preserving coproducts), hence identifies the two
singular chain complexes and their homology; in particular finiteness transfers.
-/

public section

open CategoryTheory

universe u

/-- If the singular homology of `X` in degree `n` with coefficients in the field `ULift.{u} ℚ`
(computed in `ModuleCat (ULift ℚ)`) is finitely generated, then the rational singular homology of
`X` in degree `n` (computed in `ModuleCat ℚ` with coefficient module `ULift ℚ`) is finite
dimensional over `ℚ`. Both are the rational singular homology of `X`, identified along the ring
isomorphism `ℚ ≃+* ULift.{u} ℚ`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.rational_coefficient_lift"]
theorem HodgeAtoms.finiteDimensional_singularHomology_of_finite_uliftRat
    (X : Type u) [TopologicalSpace X] (n : ℕ)
    (h : Module.Finite (ULift.{u} ℚ)
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) n).obj
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj (TopCat.of X))) :
    FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of X)).homology n) := by
  let e : ℚ ≃+* ULift.{u} ℚ := ULift.ringEquiv.symm
  let f : ℚ →+* ULift.{u} ℚ := e.toRingHom
  let RS : ModuleCat.{u} (ULift.{u} ℚ) := ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)
  let F : ModuleCat.{u} (ULift.{u} ℚ) ⥤ ModuleCat.{u} ℚ := ModuleCat.restrictScalars.{u} f
  let CS : ChainComplex (ModuleCat.{u} (ULift.{u} ℚ)) ℕ :=
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℚ))).obj RS).obj (TopCat.of X)
  let CG : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of X)
  have hCS : Module.Finite (ULift.{u} ℚ) (CS.homology n) := h
  have coeffIso : F.obj RS ≅ ModuleCat.of ℚ (ULift.{u} ℚ) := Iso.refl _
  have ηSing : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℚ))).obj RS) ⋙ F.mapHomologicalComplex (.down ℕ)) ≅ (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj (F.obj RS) :=
    Functor.isoWhiskerLeft TopCat.toSSet (SSet.chainComplexFunctorObjCompMapIso F RS)
  have isoChain : (F.mapHomologicalComplex (.down ℕ)).obj CS ≅ CG :=
    ηSing.app (TopCat.of X)
  have hHom : ((F.mapHomologicalComplex (.down ℕ)).obj CS).homology n ≅ F.obj (CS.homology n) :=
    (Functor.mapHomologicalComplexCompHomologyFunctorIso F (.down ℕ) n).app CS
  have isoHom : F.obj (CS.homology n) ≅ CG.homology n :=
    hHom.symm ≪≫ (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (.down ℕ) n).mapIso isoChain
  have hF : Module.Finite ℚ (F.obj (CS.homology n)) := by
    haveI : Module.Finite (ULift.{u} ℚ) (F.obj (CS.homology n)) := hCS
    haveI : IsScalarTower ℚ (ULift.{u} ℚ) (F.obj (CS.homology n)) :=
      ⟨fun r s x => by
        show (r • s) • x = r • (s • x)
        rw [show (r • s : ULift.{u} ℚ) = f r * s from rfl]
        rw [mul_smul]
        rfl⟩
    exact Module.Finite.trans (ULift.{u} ℚ) (F.obj (CS.homology n))
  exact Module.Finite.equiv isoHom.toLinearEquiv
