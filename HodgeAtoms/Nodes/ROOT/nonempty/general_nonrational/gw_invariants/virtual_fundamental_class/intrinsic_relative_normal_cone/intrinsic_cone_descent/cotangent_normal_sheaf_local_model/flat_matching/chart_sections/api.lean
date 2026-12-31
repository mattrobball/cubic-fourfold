module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections
public section
open scoped AlgebraicGeometry

open HomologicalComplex
open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

/-- Prove the chart section identity by evaluating each ambient
ideal section with an adjoint satisfying the augmentation equation. -/
theorem ChartConormalSectionTest_of_sections {U P : Scheme.{u}} (i : U ⟶ P)
    {D : Type (u+1)} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A₀ A' B' : Sheaf K CommRingCat.{u+1}} (α : A₀ ⟶ A') (φ' : A' ⟶ B')
    (g : RingedToposMorphism (EtaleRing U) B')
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf A'))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B'))] :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage η.geometric).obj (EtaleRing P)
    let B := EtaleRing U
    ∀ (a : (ringedInverseImage g.geometric).obj A ⟶ A')
      {M N : SheafOfModules.{u+1} (ringCatSheaf B)}
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
    (d : M ⟶ N),
    let G := (modulePullback B B' g).obj N
    let L := cotangentCochainComplexOfSheafMap α
    let Ω := (sheafDifferentialPair α).1
    let aug := (cotangentDegreeZeroAugmentation_existsUnique α).choose
    let gβ := ringedToposMorphismOfRingMap φ'
    let Fβ := Sheaf.modulePullback A' B' gβ
    letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso A' B' gβ).choose
    let R := Sheaf.moduleDirectImage gβ
    let adj := Sheaf.modulePullbackDirectImageAdjunction A' B' gβ
    let X := (Fβ.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
    let flatB := SheafOfModules.toSheaf (ringCatSheaf A') ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf B') ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
    let u₀ : R ⋙ flatB ≅ flatC := eqToIso (by rfl)
    let Dg := Sheaf.ringedToposTotalLeftPullback A' B' gβ
    let κ := Sheaf.ringedToposPullbackCochainComparison A' B' gβ
    ∀ e : DerivedCategory.Q.obj X ≅ (DerivedCategory.singleFunctor _ 0).obj G,
    (∀ t : Ω ⟶ R.obj G,
      Dg.map (DerivedCategory.Q.map aug) ≫ derivedSingleCochainComparison Fβ Dg κ 0 Ω ≫
          (DerivedCategory.singleFunctor _ 0).map ((adj.homEquiv Ω G).symm t) =
        κ.app L ≫ e.hom ≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app G →
    let w (Z : D) (x : A'.obj.obj (op Z)) : G.val.obj (op Z) :=
      (u₀.hom.app G).hom.app (op Z) (t.val.app (op Z) ((sheafDifferentialPair α).2.d x))
    (∀ (W : P.Opens) (x : i.ker.sheaf.val.obj (op W)),
      let Y := OpenAt U (i ⁻¹ᵁ W)
      let p := (exists_chartPullbackPoint i W).choose
      ∀ (Z : D)
      (q : (g.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack U).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj Y))).obj.obj (op Z)),
      w Z (cotangentPulledBackRingSections g.geometric a q
        (cotangentPulledBackRingSections η.geometric (𝟙 A) p
          (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.val.app (op W) x))))) =
        modulePullbackPointValue g N q ((d.val.app (op Y)).hom
          (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
            (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x))))))) →
    ChartConormalSectionTest i α φ' g a rU d e := by
  intro hP hU η A B a M N rU d G L Ω aug gβ Fβ
  let : Fβ.Additive := (modulePullback_preserves_kflat_and_quasi_iso A' B' gβ).choose
  intro R adj X flatB flatC u₀ Dg κ e
  intro h
  unfold ChartConormalSectionTest
  with_reducible exact h
end HodgeAtoms.Stack
