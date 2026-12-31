module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf


/-- The composition comparison `totalPullbackCompositionComparison f g` is compatible with the
counits of the total left derived pullbacks: on the image of a cochain complex `X`, followed by
the counits of `Lg^*` and `Lf^*`, it is the counit of `L(g ∘ f)^*` followed by the image of the
ordinary composition comparison of `modulePullback_coherence`. -/
theorem totalPullbackCompositionComparison_counit
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback S T g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    (∀ (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
      (totalPullbackCompositionComparison f g).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerived
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).map
          ((Functor.totalLeftDerivedCounit
              ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerivedCounit
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj
            (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) =
      (Functor.totalLeftDerivedCounit
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj X) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
          ((Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso f g).symm
            (ComplexShape.up ℤ)).inv.app X))) := by
  exact (ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec.choose_spec.choose_spec.2.1
    f g

/-- Uniqueness of the composition comparison: every natural isomorphism
`L(g ∘ f)^* ≅ Lf^* ⋙ Lg^*` that is compatible with the counits of the total left derived
pullbacks and the ordinary composition comparison of `modulePullback_coherence` (as in
`totalPullbackCompositionComparison_counit`) equals `totalPullbackCompositionComparison f g`.
So the comparison does not depend on the witness chosen from
`ringedToposTotalLeftPullback_coherence`. -/
theorem totalPullbackCompositionComparison_unique
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback S T g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (e : Functor.totalLeftDerived
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ≅
        Functor.totalLeftDerived
            ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ⋙
          Functor.totalLeftDerived
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    (he : (∀ (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ),
      (e).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerived
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).map
          ((Functor.totalLeftDerivedCounit
              ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerivedCounit
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj
            (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) =
      (Functor.totalLeftDerivedCounit
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
              (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj X) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
          ((Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso f g).symm
            (ComplexShape.up ℤ)).inv.app X)))) :
    e = totalPullbackCompositionComparison f g := by
  symm
  refine derivedPullback_iso_eq_of_counit
    (F₂ := ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      (modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ)) ⋙ DerivedCategory.Qh)
    (Functor.totalLeftDerivedCounit
      ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    _ _
    (fun X => (Functor.totalLeftDerived
            ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).map
          ((Functor.totalLeftDerivedCounit
              ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
                DerivedCategory.Qh)
              DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj X)) ≫
        (Functor.totalLeftDerivedCounit
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj
            (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)))
    (fun X => DerivedCategory.Qh.mapIso ((HomotopyCategory.quotient _ _).mapIso
          ((Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso f g).symm
            (ComplexShape.up ℤ)).symm.app X)))
    (fun X => (totalPullbackCompositionComparison_counit f g X)) (fun X => he X)

end CategoryTheory.Sheaf
