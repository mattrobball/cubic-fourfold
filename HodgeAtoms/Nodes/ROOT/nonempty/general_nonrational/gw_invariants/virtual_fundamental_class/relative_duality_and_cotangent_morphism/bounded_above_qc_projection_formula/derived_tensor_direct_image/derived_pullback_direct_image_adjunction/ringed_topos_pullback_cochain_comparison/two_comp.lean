module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false

local notation "cochain" => ComplexShape.up ℤ

/-- Combined cochain-level compatibility of `totalPullbackTwoMorphismComparison` and
`totalPullbackCompositionComparison` with `ringedToposPullbackCochainComparison`. -/
theorem ringedToposPullbackCochainComparison_two_comp
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {I : GrothendieckTopology D} {H : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf I CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (g : RingedToposMorphism R S) (h : RingedToposMorphism S T)
    (f : RingedToposMorphism R T) (e : RingedToposMorphism.Iso f (RingedToposMorphism.comp g h))
    [(modulePullback R S g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S g).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback S T h).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S T h).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R T f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T f).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R T (RingedToposMorphism.comp g h)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T (RingedToposMorphism.comp g h)).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    (M : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    (totalPullbackTwoMorphismComparison.{w} e).hom.app (DerivedCategory.Q.obj M) ≫
        (totalPullbackCompositionComparison.{w} g h).hom.app (DerivedCategory.Q.obj M) ≫
        (ringedToposTotalLeftPullback S T h).map
          ((ringedToposPullbackCochainComparison R S g).app M) ≫
        (ringedToposPullbackCochainComparison S T h).app
          (((modulePullback R S g).mapHomologicalComplex cochain).obj M) =
      (ringedToposPullbackCochainComparison R T f).app M ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} e) cochain).hom.app M) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso.{w} g h).symm cochain).inv.app M) := by
  have hTwo :
      (totalPullbackTwoMorphismComparison.{w} e).hom.app (DerivedCategory.Q.obj M) ≫
          (ringedToposPullbackCochainComparison R T (RingedToposMorphism.comp g h)).app M =
        (ringedToposPullbackCochainComparison R T f).app M ≫
          DerivedCategory.Q.map
            ((NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} e) cochain).hom.app M) := by
    rw [ringedToposPullbackCochainComparison_app R T (RingedToposMorphism.comp g h) M,
      ringedToposPullbackCochainComparison_app R T f M]
    unfold CategoryTheory.Sheaf.ringedToposTotalLeftPullback
    simp only [Functor.comp_obj, Category.assoc]
    have hnat1 := (totalPullbackTwoMorphismComparison.{w} e).hom.naturality
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app M)
    rw [← Category.assoc ((totalPullbackTwoMorphismComparison.{w} e).hom.app _),
      ← hnat1, Category.assoc]
    congr 1
    have hc := totalPullbackTwoMorphismComparison_hom_app_counit.{w} e M
    simp only [Functor.comp_obj]
    rw [← Category.assoc ((totalPullbackTwoMorphismComparison.{w} e).hom.app _),
      hc, Category.assoc]
    congr 1
    have hnat_q := (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{w} (ringCatSheaf T))).hom.naturality
      ((NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} e) cochain).hom.app M)
    dsimp only [Functor.comp_map] at hnat_q
    rw [← hnat_q, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← DerivedCategory.Qh.map_comp, ← DerivedCategory.Qh.map_comp]
    congr 1
  have hComp :
      (totalPullbackCompositionComparison.{w} g h).hom.app (DerivedCategory.Q.obj M) ≫
          (ringedToposTotalLeftPullback S T h).map
            ((ringedToposPullbackCochainComparison R S g).app M) ≫
          (ringedToposPullbackCochainComparison S T h).app
            (((modulePullback R S g).mapHomologicalComplex cochain).obj M) =
        (ringedToposPullbackCochainComparison R T (RingedToposMorphism.comp g h)).app M ≫
          DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexCompIso
              (modulePullbackCompIso.{w} g h).symm cochain).inv.app M) := by
    rw [ringedToposPullbackCochainComparison_app R S g M,
      ringedToposPullbackCochainComparison_app S T h _,
      ringedToposPullbackCochainComparison_app R T (RingedToposMorphism.comp g h) M]
    unfold CategoryTheory.Sheaf.ringedToposTotalLeftPullback
    simp only [Functor.comp_obj, Functor.map_comp, Category.assoc]
    have hnat1 := (totalPullbackCompositionComparison.{w} g h).hom.naturality
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app M)
    dsimp only [Functor.comp_map] at hnat1
    rw [← Category.assoc ((totalPullbackCompositionComparison.{w} g h).hom.app _),
      ← hnat1, Category.assoc]
    congr 1
    rw [← Functor.map_comp_assoc
      (F := (((modulePullback S T h).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh).totalLeftDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ cochain)))
      (f := (DerivedCategory.quotientCompQhIso
        (SheafOfModules.{w} (ringCatSheaf S))).hom.app
        (((modulePullback R S g).mapHomologicalComplex cochain).obj M))
      (g := (DerivedCategory.quotientCompQhIso
        (SheafOfModules.{w} (ringCatSheaf S))).inv.app
        (((modulePullback R S g).mapHomologicalComplex cochain).obj M))]
    simp only [Functor.comp_obj, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    have hcounit_h_nat :=
      (((modulePullback S T h).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ cochain)).naturality
        (((modulePullback R S g).mapHomotopyCategoryFactors cochain).hom.app M)
    simp only [Functor.comp_obj, Functor.comp_map] at hcounit_h_nat
    rw [← Category.assoc
      ((((modulePullback S T h).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh).totalLeftDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ cochain)).map (DerivedCategory.Qh.map _)),
      hcounit_h_nat, Category.assoc]
    have hc := totalPullbackCompositionComparison_counit.{w} g h M
    simp only [Functor.mapHomotopyCategory_obj_quotient_obj]
    simp only [← Category.assoc] at hc ⊢
    rw [hc]
    simp only [Category.assoc]
    congr 1
    simp only [Functor.mapHomotopyCategoryFactors_hom_app, Functor.comp_obj,
      Functor.mapHomotopyCategory_obj_quotient_obj,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    have hq := DerivedCategory.quotientCompQhIso_hom_naturality
      ((Functor.mapHomologicalComplexCompIso
        (modulePullbackCompIso.{w} g h).symm cochain).inv.app M)
    dsimp only [Functor.comp_obj] at hq ⊢
    exact hq
  rw [hComp, ← Category.assoc, hTwo, Category.assoc]

end CategoryTheory.Sheaf
