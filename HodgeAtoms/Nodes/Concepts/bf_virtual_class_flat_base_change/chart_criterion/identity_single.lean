module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.identity_cochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

local notation "cochain" => ComplexShape.up ℤ

set_option backward.isDefEq.respectTransparency false in
/-- On a module in one degree the derived identification with the identity is
the single pullback comparison followed by the ordinary identification. -/
theorem ringedToposSinglePullbackComparison_two_identity
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (f : RingedToposMorphism R R) (e : RingedToposMorphism.Iso f (RingedToposMorphism.id R))
    [(modulePullback R R f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R f).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R R (RingedToposMorphism.id R)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    (n : ℤ) (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (totalPullbackTwoMorphismComparison.{w} e).hom.app ((DerivedCategory.singleFunctor _ n).obj M) ≫
        (totalPullbackIdentityComparison R).hom.app ((DerivedCategory.singleFunctor _ n).obj M) =
      ringedToposSinglePullbackComparison f n M ≫
        (DerivedCategory.singleFunctor _ n).map
          ((modulePullbackTwoIso.{w} e).hom.app M ≫ (modulePullbackIdIso R).hom.app M) := by
  let A := SheafOfModules.{w} (ringCatSheaf R)
  let K := (single A cochain n).obj M
  let i := modulePullbackTwoIso.{w} e
  let j := modulePullbackIdIso R
  have h : (NatIso.mapHomologicalComplex i cochain).hom.app K ≫
      (NatIso.mapHomologicalComplex j cochain).hom.app K ≫
      (Functor.mapHomologicalComplexIdIso A cochain).hom.app K =
      (singleMapHomologicalComplex (modulePullback R R f) cochain n).hom.app M ≫
        (single A cochain n).map (i.hom.app M ≫ j.hom.app M) := by
    have hi : (NatIso.mapHomologicalComplex i cochain).hom.app K =
        (singleMapHomologicalComplex (modulePullback R R f) cochain n).hom.app M ≫
          (single A cochain n).map (i.hom.app M) ≫
            (singleMapHomologicalComplex (modulePullback R R (RingedToposMorphism.id R)) cochain n).inv.app M :=
      natTransMapHomologicalComplex_app_single_obj i.hom cochain n M
    have hj : (NatIso.mapHomologicalComplex j cochain).hom.app K =
        (singleMapHomologicalComplex (modulePullback R R (RingedToposMorphism.id R)) cochain n).hom.app M ≫
          (single A cochain n).map (j.hom.app M) ≫
            (singleMapHomologicalComplex (𝟭 A) cochain n).inv.app M :=
      natTransMapHomologicalComplex_app_single_obj j.hom cochain n M
    rw [hi, hj, ← singleMapHomologicalComplex_id_hom_app (W₁ := A) cochain n M]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_comp]
    erw [Category.comp_id]
  refine (ringedToposPullbackCochainComparison_two_identity R f e K).trans ?_
  rw [ringedToposSinglePullbackComparison_eq_comp R R f n M, Category.assoc]
  exact congrArg ((ringedToposPullbackCochainComparison R R f).app K ≫ ·)
    (((DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map h)).trans
      (DerivedCategory.Q.map_comp _ _))

end HodgeAtoms.Stack
