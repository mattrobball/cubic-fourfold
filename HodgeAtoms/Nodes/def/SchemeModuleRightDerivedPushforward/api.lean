module

public import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentPushforwardAdjoint
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import StacksFrontier.AlgebraicGeometry.DerivedTildeEquivalence.AbsoluteRightDerived
import StacksFrontier.CategoryTheory.Functor.Derived.LocalizationLeftKanExtension

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "complexPushforwardIso[" f "]" =>
  Functor.isoWhiskerLeft (Functor.mapHomologicalComplex (pushforward f) (ComplexShape.up ℤ))
      (Iso.symm (DerivedCategory.quotientCompQhIso _)) ≪≫
    Iso.symm (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerRight
      (Iso.symm (Functor.mapHomotopyCategoryFactors (pushforward f) (ComplexShape.up ℤ)))
      DerivedCategory.Qh ≪≫
    Functor.associator _ _ _

local notation "homotopyPushforwardUnit[" f "]" =>
  Functor.totalRightDerivedUnit (Stacks.Duality.homotopyPushforward f) DerivedCategory.Qh
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))

/-- The canonical natural transformation `Q(f_* -) ⟶ Rf_* (Q -)` realizing
`Stacks.Duality.derivedPushforward f` as the total right derived functor of `pushforward f`. -/
def rightDerivedPushforwardUnit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Functor.mapHomologicalComplex (pushforward f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := Y.Modules) ⟶
      DerivedCategory.Q (C := X.Modules) ⋙ Stacks.Duality.derivedPushforward f :=
  Stacks.CategoryTheory.Functor.cochainRightDerivedUnit complexPushforwardIso[f].hom homotopyPushforwardUnit[f]

/-- The Stacks derived pushforward is a right derived functor of degreewise pushforward with unit
`rightDerivedPushforwardUnit f`. -/
theorem rightDerivedPushforward_isRightDerivedFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Stacks.Duality.derivedPushforward f).IsRightDerivedFunctor
      (rightDerivedPushforwardUnit f)
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) := by
  exact Stacks.CategoryTheory.Functor.isRightDerivedFunctor_cochainRightDerivedUnit complexPushforwardIso[f].hom
    homotopyPushforwardUnit[f]

/-- Absolute right derivation: postcomposing the Stacks derived pushforward with any functor `T`
yields a right derived functor with unit `whiskerRight (rightDerivedPushforwardUnit f) T ≫ assoc`. -/
theorem rightDerivedPushforward_comp_isRightDerivedFunctor {X Y : Scheme.{u}} (f : X ⟶ Y)
    {B : Type*} [Category* B] (T : DerivedCategory Y.Modules ⥤ B) :
    (Stacks.Duality.derivedPushforward f ⋙ T).IsRightDerivedFunctor
      (Functor.whiskerRight (rightDerivedPushforwardUnit f) T ≫
        (Functor.associator _ _ _).hom)
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) := by
  let α := complexPushforwardIso[f]
  let β := homotopyPushforwardUnit[f]
  let αT := Functor.isoWhiskerRight α T ≪≫ Functor.associator _ _ _
  let βT := Functor.whiskerRight β T ≫ (Functor.associator _ _ _).hom
  have hT : (Stacks.Duality.derivedPushforward f ⋙ T).IsRightDerivedFunctor βT
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    Stacks.SmallDerivedCategory.isRightDerivedFunctor_comp_of_exists_quasiIso_isKInjective
      (fun K => ⟨(Stacks.Injectives.kInjectiveResolutionFunctor X.Modules).obj K,
        (Stacks.Injectives.kInjectiveResolutionInclusion X.Modules).app K,
        inferInstance, inferInstance⟩)
      (Stacks.Duality.homotopyPushforward f) (Stacks.Duality.derivedPushforward f) β T
  have hUnit : Stacks.CategoryTheory.Functor.cochainRightDerivedUnit αT.hom βT =
      Functor.whiskerRight (rightDerivedPushforwardUnit f) T ≫
        (Functor.associator _ _ _).hom := by
    ext K
    simp [αT, βT, α, β, rightDerivedPushforwardUnit, Functor.map_comp]
  rw [← hUnit]
  exact Stacks.CategoryTheory.Functor.isRightDerivedFunctor_cochainRightDerivedUnit αT.hom βT

/-- The Stacks derived pushforward commutes with the shift on derived categories. -/
instance rightDerivedPushforward_commShift {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Stacks.Duality.derivedPushforward f).CommShift ℤ :=
  letI := rightDerivedPushforward_isRightDerivedFunctor f
  Functor.IsRightDerivedFunctor.commShift (Stacks.Duality.derivedPushforward f)
    (rightDerivedPushforwardUnit f)
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) ℤ

end AlgebraicGeometry.Scheme.Modules
