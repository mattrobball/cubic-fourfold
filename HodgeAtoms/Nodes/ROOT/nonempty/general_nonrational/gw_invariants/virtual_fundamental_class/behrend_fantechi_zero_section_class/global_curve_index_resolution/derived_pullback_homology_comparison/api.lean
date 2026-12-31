module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

set_option backward.isDefEq.respectTransparency false

theorem IsDerivedPullbackHomologyComparison_iff (g : Sheaf.RingedToposMorphism R S) (n : ℤ)
    (i : DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) n ⋙
        Sheaf.modulePullback R S g ≅
      Sheaf.ringedToposTotalLeftPullback R S g ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n) :
    IsDerivedPullbackHomologyComparison g n i ↔
      let F := Sheaf.modulePullback R S g
      letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S g).choose
      ∃ h : F.PreservesHomology,
        letI := h
        ∀ A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
          let comparison := (Sheaf.ringedToposPullbackCochainComparison R S g).app A
          let A' := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A
          i.hom.app (DerivedCategory.Q.obj A) ≫
              (DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).map
                comparison ≫
              (DerivedCategory.homologyFunctorFactors (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app
                A' =
            F.map ((DerivedCategory.homologyFunctorFactors
              (SheafOfModules.{w} (ringCatSheaf R)) n).hom.app A) ≫
              ((A.sc n).mapHomologyIso F).inv := by
  rfl

theorem IsDerivedPullbackHomologyComparison.exists (g : Sheaf.RingedToposMorphism R S) (n : ℤ)
    (i : DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) n ⋙
        Sheaf.modulePullback R S g ≅
      Sheaf.ringedToposTotalLeftPullback R S g ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n)
    (h : IsDerivedPullbackHomologyComparison g n i) :
    let F := Sheaf.modulePullback R S g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S g).choose
    ∃ hP : F.PreservesHomology,
      letI := hP
      ∀ A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
        let comparison := (Sheaf.ringedToposPullbackCochainComparison R S g).app A
        let A' := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A
        i.hom.app (DerivedCategory.Q.obj A) ≫
            (DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).map
              comparison ≫
            (DerivedCategory.homologyFunctorFactors (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app
              A' =
          F.map ((DerivedCategory.homologyFunctorFactors
            (SheafOfModules.{w} (ringCatSheaf R)) n).hom.app A) ≫
            ((A.sc n).mapHomologyIso F).inv :=
  h

end HodgeAtoms.Stack
