module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.complex_chern_pullback
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- ULift naturality step for complex Chern pullback. -/
private theorem analyticTransport_complexChern_ulift_step
    {Y Z : Over (Spec (CommRingCat.of ℂ))}
    (f : Y ⟶ Z) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.left) :
    let coreZ := generalAnalyticLineBundle Z L
    let g : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint Z) :=
      TopCat.ofHom (Point.continuousMap f)
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) g 2).hom
      (singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Z)) 2
        ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Z))).1.2 2
          (TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ)))) =
    singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Y)) 2
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g 2).hom
        ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Z))).1.2 2
          (TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ)))) := by
  intro coreZ g
  have hULift := (singularCochainULiftIso_naturality ℂ g).2 2
  have h := ConcreteCategory.congr_hom hULift
    ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Z))).1.2 2
      (TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ)))
  simp only [singularCohomologyULiftEquiv, Iso.toLinearEquiv_apply] at h ⊢
  exact h.symm

/-- Coefficient-change naturality step for complex Chern pullback. -/
private theorem analyticTransport_complexChern_coeff_step
    {Y Z : Over (Spec (CommRingCat.of ℂ))}
    (f : Y ⟶ Z) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.left) :
    let coreZ := generalAnalyticLineBundle Z L
    let g : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint Z) :=
      TopCat.ofHom (Point.continuousMap f)
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
        (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g 2).hom
      ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Z))).1.2 2
        (TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ))) =
    (singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Y))).1.2 2
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g 2).hom
        (TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ))) := by
  intro coreZ g
  have hcoeff := (singularCoefficientChange_naturality (Int.castRingHom ℂ) g).2 2
  have h := ConcreteCategory.congr_hom hcoeff
    (TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ))
  exact h.symm

/-- Complex first Chern class of an algebraic line bundle pulls back along a morphism of
smooth schemes of finite type over ℂ. -/
theorem analyticTransport_complexChernPullback
    {Y Z : Over (Spec (CommRingCat.of ℂ))}
    (f : Y ⟶ Z) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.left)
    [Smooth Y.hom] [Smooth Z.hom] [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [QuasiCompact Y.hom] [QuasiCompact Z.hom] [IsSeparated Y.hom] [IsSeparated Z.hom] :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (Point.continuousMap f)) 2).hom
      (algebraicLineBundleComplexFirstChern Z L) =
    algebraicLineBundleComplexFirstChern Y
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L) := by
  let fL := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L
  let coreZ := generalAnalyticLineBundle Z L
  let coreY := generalAnalyticLineBundle Y fL
  let g : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint Z) :=
    TopCat.ofHom (Point.continuousMap f)
  have hcore : ∀ (W : Over (Spec (CommRingCat.of ℂ)))
      (N : TauCeti.AlgebraicGeometry.InvertibleSheaf W.left),
      TauCeti.lineFirstChernClass ℂ
        (topologicalLineBundleOnPoints W N.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj)).Fiber
        (Module.finrank_self ℂ) =
      TauCeti.lineFirstChernClass ℂ (generalAnalyticLineBundle W N).Fiber
        (Module.finrank_self ℂ) := by
    intro W N
    exact congrArg
      (fun c : VectorBundleCore ℂ (ComplexPoint W) ℂ
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).I =>
        TauCeti.lineFirstChernClass ℂ c.Fiber (Module.finrank_self ℂ))
      (generalAnalyticLineBundle_eq W N).symm
  rw [algebraicLineBundleComplexFirstChern_eq Z L, algebraicLineBundleComplexFirstChern_eq Y fL]
  rw [hcore Z L, hcore Y fL]
  have hpull := analyticTransport_lineFirstChern_pullback f L
  have step1 := analyticTransport_complexChern_ulift_step f L
  have step2 := analyticTransport_complexChern_coeff_step f L
  calc
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) g 2).hom
        (singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Z)) 2
          ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Z))).1.2 2
            (TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ))))
        = singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Y)) 2
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
                (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g 2).hom
              ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Z))).1.2 2
                (TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ)))) := step1
    _ = singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Y)) 2
          ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Y))).1.2 2
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
                (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g 2).hom
              (TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ)))) :=
        congrArg _ step2
    _ = singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Y)) 2
          ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Y))).1.2 2
            (TauCeti.lineFirstChernClass ℂ coreY.Fiber (Module.finrank_self ℂ))) :=
        congrArg _ (congrArg _ hpull)

end HodgeAtoms
