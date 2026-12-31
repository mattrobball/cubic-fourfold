module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- Cochain-level compatibility of `totalPullbackCompositionComparison` with
`ringedToposPullbackCochainComparison`. -/
theorem totalPullbackCompositionComparison_cochain_app
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    [(Sheaf.modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback S T g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    (Sheaf.totalPullbackCompositionComparison f g).hom.app (DerivedCategory.Q.obj X) ≫
        (Sheaf.ringedToposTotalLeftPullback S T g).map
          ((Sheaf.ringedToposPullbackCochainComparison R S f).app X) ≫
        (Sheaf.ringedToposPullbackCochainComparison S T g).app
          (((Sheaf.modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      (Sheaf.ringedToposPullbackCochainComparison R T (Sheaf.RingedToposMorphism.comp f g)).app X ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso
            (Sheaf.modulePullbackCompIso f g).symm (ComplexShape.up ℤ)).inv.app X) := by
  letI : (Sheaf.modulePullback R S f).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (Sheaf.modulePullback S T g).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso S T g).choose
  letI : (Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T
      (Sheaf.RingedToposMorphism.comp f g)).choose
  letI : ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S))
        (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso S T g).choose_spec.2
  letI : ((Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T
      (Sheaf.RingedToposMorphism.comp f g)).choose_spec.2
  rw [Sheaf.ringedToposPullbackCochainComparison_app R S f X,
    Sheaf.ringedToposPullbackCochainComparison_app S T g _,
    Sheaf.ringedToposPullbackCochainComparison_app R T (Sheaf.RingedToposMorphism.comp f g) X]
  unfold CategoryTheory.Sheaf.ringedToposTotalLeftPullback
  simp only [Functor.comp_obj, Functor.map_comp, Category.assoc]
  have hnat1 := (Sheaf.totalPullbackCompositionComparison f g).hom.naturality
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app X)
  dsimp only [Functor.comp_map] at hnat1
  rw [← Category.assoc ((Sheaf.totalPullbackCompositionComparison f g).hom.app _),
    ← hnat1, Category.assoc]
  congr 1
  rw [← Functor.map_comp_assoc
    (F := (((S.modulePullback T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalLeftDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S))
        (ComplexShape.up ℤ))))
    (f := (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).hom.app
      (((R.modulePullback S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X))
    (g := (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).inv.app
      (((R.modulePullback S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X))]
  simp only [Functor.comp_obj, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have hcounit_g_nat :=
    (((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).naturality
      (((Sheaf.modulePullback R S f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app X)
  simp only [Functor.comp_obj, Functor.comp_map] at hcounit_g_nat
  rw [← Category.assoc
    ((((S.modulePullback T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalLeftDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S))
        (ComplexShape.up ℤ))).map (DerivedCategory.Qh.map _)),
    hcounit_g_nat, Category.assoc]
  have hc := Sheaf.totalPullbackCompositionComparison_counit f g X
  simp only [CategoryTheory.Functor.mapHomotopyCategory_obj_quotient_obj]
  simp only [← Category.assoc] at hc ⊢
  rw [hc]
  simp only [Category.assoc]
  congr 1
  have hnat_q := (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf T))).hom.naturality
    ((Functor.mapHomologicalComplexCompIso
      (Sheaf.modulePullbackCompIso f g).symm (ComplexShape.up ℤ)).inv.app X)
  dsimp only [Functor.comp_map] at hnat_q
  rw [← hnat_q, ← Category.assoc, ← Category.assoc]
  simp only [Functor.mapHomotopyCategoryFactors_hom_app]
  simp
  have hsimple : ∀ (K : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ),
      (DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf T))).map
        (𝟙 ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T))
          (ComplexShape.up ℤ)).obj K)) = 𝟙 _ := by
    intro K
    simp only [CategoryTheory.Functor.map_id]
  have hIdComp : ∀ (K : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ)
      {Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))}
      (f : (DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf T))).obj
        ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T))
          (ComplexShape.up ℤ)).obj K) ⟶ Z),
      (DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf T))).map
        (𝟙 ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T))
          (ComplexShape.up ℤ)).obj K)) ≫ f = f := by
    intro K Z f
    rw [hsimple K]
    exact Category.id_comp f
  have hgoal : DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T)) (ComplexShape.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso (Sheaf.modulePullbackCompIso f g).symm
            (ComplexShape.up ℤ)).inv.app X)) ≫
      DerivedCategory.Qh.map
          (((S.modulePullback T g).mapHomotopyCategory (ComplexShape.up ℤ)).map
            (𝟙
              ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)).obj
                (((R.modulePullback S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                  ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
                    (ComplexShape.up ℤ)).obj X).as)))) ≫
        DerivedCategory.Qh.map
            (𝟙
              ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T)) (ComplexShape.up ℤ)).obj
                (((S.modulePullback T g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                  ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S))
                    (ComplexShape.up ℤ)).obj
                      (((R.modulePullback S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)).as))) ≫
          (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf T))).hom.app
            (((S.modulePullback T g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (((R.modulePullback S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) =
    DerivedCategory.Qh.map
        (𝟙
          ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T)) (ComplexShape.up ℤ)).obj
            (((R.modulePullback T (f.comp g)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
                (ComplexShape.up ℤ)).obj X).as))) ≫
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf T))).hom.app
          (((R.modulePullback T (f.comp g)).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Sheaf.modulePullbackCompIso f g).symm
            (ComplexShape.up ℤ)).inv.app X) := by
    have hGtarget :
        ((S.modulePullback T g).mapHomotopyCategory (ComplexShape.up ℤ)).map
          (𝟙 ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S))
            (ComplexShape.up ℤ)).obj
              (((R.modulePullback S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
                  (ComplexShape.up ℤ)).obj X).as))) =
        𝟙 ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T))
            (ComplexShape.up ℤ)).obj
              (((S.modulePullback T g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                (((R.modulePullback S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                  ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
                    (ComplexShape.up ℤ)).obj X).as))) := by
      simp only [CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.mapHomotopyCategory_obj_quotient_obj]
    simp only [hGtarget]
    simp only [hIdComp]
    exact DerivedCategory.quotientCompQhIso_hom_naturality
      ((Functor.mapHomologicalComplexCompIso (Sheaf.modulePullbackCompIso f g).symm
        (ComplexShape.up ℤ)).inv.app X)
  exact hgoal

end HodgeAtoms.Stack
