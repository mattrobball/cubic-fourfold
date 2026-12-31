module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedCategory.ExactFunctorSingleHomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.HigherBaseChangeDegreeZero
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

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
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]


set_option backward.isDefEq.respectTransparency false

/-- On a sheaf in degree zero, the comparison on cohomology is inverse
to the single-object pullback comparison under the canonical identifications. -/
theorem IsDerivedPullbackHomologyComparison.single_zero
    (g : Sheaf.RingedToposMorphism R S)
    (e : DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0 ⋙
        Sheaf.modulePullback R S g ≅
      Sheaf.ringedToposTotalLeftPullback R S g ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0)
    (he : IsDerivedPullbackHomologyComparison g 0 e)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    e.hom.app ((DerivedCategory.singleFunctor _ 0).obj M) ≫
      (DerivedCategory.homologyFunctor _ 0).map (ringedToposSinglePullbackComparison g 0 M) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app
        ((Sheaf.modulePullback R S g).obj M) =
    (Sheaf.modulePullback R S g).map
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app M) := by
  let F := Sheaf.modulePullback R S g
  have : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S g).choose
  obtain ⟨hF, h⟩ := IsDerivedPullbackHomologyComparison.exists g 0 e he
  have : F.PreservesHomology := hF
  have hlim := F.preservesFiniteLimits_of_preservesHomology
  have hcolim := F.preservesFiniteColimits_of_preservesHomology
  let A := (CochainComplex.singleFunctor _ 0).obj M
  let B := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A
  let D := (CochainComplex.singleFunctor _ 0).obj (F.obj M)
  let f : B ⟶ D := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M
  let c := (Sheaf.ringedToposPullbackCochainComparison R S g).app A
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0
  let U := DerivedCategory.homologyFunctorFactors (SheafOfModules.{w} (ringCatSheaf S)) 0
  let V := DerivedCategory.homologyFunctorFactors (SheafOfModules.{w} (ringCatSheaf R)) 0
  have hc : e.hom.app (DerivedCategory.Q.obj A) ≫ H.map c ≫ U.hom.app B =
      F.map (V.hom.app A) ≫ ((A.sc 0).mapHomologyIso F).inv := h A
  have hf : H.map (DerivedCategory.Q.map f) ≫ U.hom.app D =
      U.hom.app B ≫ HomologicalComplex.homologyMap f 0 :=
    DerivedCategory.homologyFunctorFactors_hom_naturality f 0
  have hs : HomologicalComplex.homologyMap f 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj M)).hom =
      ((A.sc 0).mapHomologyIso F).hom ≫
        F.map (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).hom :=
    Stacks.ExactFunctorSingleHomology.homologyMap_singleMapHomologicalComplex F (ComplexShape.up ℤ) 0 M
  rw [ringedToposSinglePullbackComparison_eq_comp R S g,
    Stacks.DerivedFunctor.singleFunctorCompHomologyFunctorIso_hom_app',
    Stacks.DerivedFunctor.singleFunctorCompHomologyFunctorIso_hom_app']
  change e.hom.app (DerivedCategory.Q.obj A) ≫ H.map (c ≫ DerivedCategory.Q.map f) ≫
    U.hom.app D ≫ _ = F.map (V.hom.app A ≫ _)
  rw [H.map_comp, Category.assoc, ← Category.assoc (H.map (DerivedCategory.Q.map f)), hf,
    Category.assoc (U.hom.app B), hs, ← Category.assoc (H.map c), ← Category.assoc,
    hc, Category.assoc, Iso.inv_hom_id_assoc, F.map_comp]

end HodgeAtoms.Stack
