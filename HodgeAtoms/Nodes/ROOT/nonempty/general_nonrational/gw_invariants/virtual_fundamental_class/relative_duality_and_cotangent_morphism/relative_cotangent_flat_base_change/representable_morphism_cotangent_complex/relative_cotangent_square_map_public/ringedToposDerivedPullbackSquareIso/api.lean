module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import Mathlib.CategoryTheory.Adjunction.Mates

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1

universe w

variable {C D E F : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory F]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {H : GrothendieckTopology E} {I : GrothendieckTopology F}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]

set_option backward.isDefEq.respectTransparency false in
/-- Transport from the third factorization to the first through the middle factorization. -/
theorem ringedToposDerivedPullbackSquareIso_trans
    {D' : Type w} [SmallCategory D'] {K' : GrothendieckTopology D'}
    {S' : Sheaf K' CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S U)
    (m : RingedToposMorphism R S') (n : RingedToposMorphism S' U)
    (h : RingedToposMorphism R T) (k : RingedToposMorphism T U)
    (e : RingedToposMorphism.Iso (f.comp g) (m.comp n))
    (e' : RingedToposMorphism.Iso (m.comp n) (h.comp k)) :
    ringedToposDerivedPullbackSquareIso f k h g (e.trans e') =
      ringedToposDerivedPullbackSquareIso m k h n e' ≪≫
        ringedToposDerivedPullbackSquareIso f n m g e := by
  have hfg := ringedToposTotalLeftPullback_coherence.{w}.2.1 (f.comp g)
  have hmn := ringedToposTotalLeftPullback_coherence.{w}.2.1 (m.comp n)
  have hhk := ringedToposTotalLeftPullback_coherence.{w}.2.1 (h.comp k)
  letI := hfg.choose
  letI := hmn.choose
  letI := hhk.choose
  letI := hfg.choose_spec
  letI := hmn.choose_spec
  letI := hhk.choose_spec
  apply Iso.ext
  simp only [ringedToposDerivedPullbackSquareIso, totalPullbackTwoMorphismComparison_trans,
    Iso.trans_symm, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

variable {C₀ C₁ C₂ : Type w} [SmallCategory C₀] [SmallCategory C₁] [SmallCategory C₂]
  {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
  {R₀ : Sheaf J₀ CommRingCat.{w}} {RA : Sheaf J₁ CommRingCat.{w}} {Bm : Sheaf J₂ CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₀))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RA))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]

set_option backward.isDefEq.respectTransparency false in
/-- The conjugate of the derived pullback square isomorphism across the composite
adjunctions is the composite of the conjugates of its three factors: the two
composition comparisons and the two-morphism comparison. -/
theorem ringedToposDerivedPullbackSquareIso_conjugate_hom
    (ε : RingedToposMorphism R₀ RA) (εm : RingedToposMorphism R₀ Bm)
    (π : RingedToposMorphism RA Bm)
    (eπ : RingedToposMorphism.Iso (ε.comp π) ((RingedToposMorphism.id R₀).comp εm))
    [(modulePullback R₀ RA ε).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₀ RA ε).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback RA Bm π).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback RA Bm π).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₀ Bm (ε.comp π)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₀ Bm (ε.comp π)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₀ R₀ (RingedToposMorphism.id R₀)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₀ R₀ (RingedToposMorphism.id R₀)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₀ Bm εm).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₀ Bm εm).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    conjugateEquiv
        ((derivedPullbackDirectImageAdjunction R₀ RA ε).derivedAdj.comp
          (derivedPullbackDirectImageAdjunction RA Bm π).derivedAdj)
        ((derivedPullbackDirectImageAdjunction R₀ R₀ (RingedToposMorphism.id R₀)).derivedAdj.comp
          (derivedPullbackDirectImageAdjunction R₀ Bm εm).derivedAdj)
        (ringedToposDerivedPullbackSquareIso ε εm (RingedToposMorphism.id R₀) π eπ).hom =
      conjugateEquiv
          ((derivedPullbackDirectImageAdjunction R₀ RA ε).derivedAdj.comp
            (derivedPullbackDirectImageAdjunction RA Bm π).derivedAdj)
          (derivedPullbackDirectImageAdjunction R₀ Bm (RingedToposMorphism.comp ε π)).derivedAdj
          (totalPullbackCompositionComparison ε π).hom ≫
        conjugateEquiv
          (derivedPullbackDirectImageAdjunction R₀ Bm (RingedToposMorphism.comp ε π)).derivedAdj
          (derivedPullbackDirectImageAdjunction R₀ Bm
            (RingedToposMorphism.comp (RingedToposMorphism.id R₀) εm)).derivedAdj
          (totalPullbackTwoMorphismComparison eπ).inv ≫
        conjugateEquiv
          (derivedPullbackDirectImageAdjunction R₀ Bm
            (RingedToposMorphism.comp (RingedToposMorphism.id R₀) εm)).derivedAdj
          ((derivedPullbackDirectImageAdjunction R₀ R₀ (RingedToposMorphism.id R₀)).derivedAdj.comp
            (derivedPullbackDirectImageAdjunction R₀ Bm εm).derivedAdj)
          (totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv := by
  have hsq : (ringedToposDerivedPullbackSquareIso ε εm (RingedToposMorphism.id R₀) π eπ).hom =
      (totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv ≫
        (totalPullbackTwoMorphismComparison eπ).inv ≫
        (totalPullbackCompositionComparison ε π).hom := by
    simp only [ringedToposDerivedPullbackSquareIso, Iso.trans_hom, Iso.symm_hom]
  set Aεπ := ((derivedPullbackDirectImageAdjunction R₀ RA ε).derivedAdj.comp
    (derivedPullbackDirectImageAdjunction RA Bm π).derivedAdj) with hAεπ
  set Aidεm := ((derivedPullbackDirectImageAdjunction R₀ R₀ (RingedToposMorphism.id R₀)).derivedAdj.comp
    (derivedPullbackDirectImageAdjunction R₀ Bm εm).derivedAdj) with hAidεm
  set Aεπs := (derivedPullbackDirectImageAdjunction R₀ Bm (RingedToposMorphism.comp ε π)).derivedAdj with hAεπs
  set Aidεms := (derivedPullbackDirectImageAdjunction R₀ Bm
    (RingedToposMorphism.comp (RingedToposMorphism.id R₀) εm)).derivedAdj with hAidεms
  set χ3 := conjugateEquiv Aεπ Aεπs (totalPullbackCompositionComparison ε π).hom with hχ3
  set χ2 := conjugateEquiv Aεπs Aidεms (totalPullbackTwoMorphismComparison eπ).inv with hχ2
  set χ1 := conjugateEquiv Aidεms Aidεm
    (totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv with hχ1
  ext Y
  have hS := conjugateEquiv_counit Aεπ Aidεm
    (ringedToposDerivedPullbackSquareIso ε εm (RingedToposMorphism.id R₀) π eπ).hom Y
  have h1 := conjugateEquiv_counit Aidεms Aidεm
    (totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv Y
  have h2 := conjugateEquiv_counit Aεπs Aidεms (totalPullbackTwoMorphismComparison eπ).inv Y
  have h3 := conjugateEquiv_counit Aεπ Aεπs (totalPullbackCompositionComparison ε π).hom Y
  have hRHS : (ringedToposTotalLeftPullback R₀ R₀ (RingedToposMorphism.id R₀) ⋙
        ringedToposTotalLeftPullback R₀ Bm εm).map ((χ3 ≫ χ2 ≫ χ1).app Y) ≫
        Aidεm.counit.app Y =
      (ringedToposDerivedPullbackSquareIso ε εm (RingedToposMorphism.id R₀) π eπ).hom.app
          ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y) ≫
        Aεπ.counit.app Y := by
    rw [hsq]
    simp only [← hχ1, ← hχ2, ← hχ3] at h1 h2 h3
    have n1 : (ringedToposTotalLeftPullback R₀ R₀ (RingedToposMorphism.id R₀) ⋙
          ringedToposTotalLeftPullback R₀ Bm εm).map (χ3.app Y ≫ χ2.app Y) ≫
        (totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv.app
          ((unboundedTotalDirectImage ((RingedToposMorphism.id R₀).comp εm)).obj Y) =
      (totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv.app
          ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y) ≫
        (ringedToposTotalLeftPullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).map
          (χ3.app Y ≫ χ2.app Y) :=
      (totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv.naturality _
    have n2 : (ringedToposTotalLeftPullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).map
          (χ3.app Y) ≫
        (totalPullbackTwoMorphismComparison eπ).inv.app
          ((unboundedTotalDirectImage (ε.comp π)).obj Y) =
      (totalPullbackTwoMorphismComparison eπ).inv.app
          ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y) ≫
        (ringedToposTotalLeftPullback R₀ Bm (ε.comp π)).map (χ3.app Y) :=
      (totalPullbackTwoMorphismComparison eπ).inv.naturality _
    calc (ringedToposTotalLeftPullback R₀ R₀ (RingedToposMorphism.id R₀) ⋙
            ringedToposTotalLeftPullback R₀ Bm εm).map ((χ3 ≫ χ2 ≫ χ1).app Y) ≫
          Aidεm.counit.app Y
        = ((ringedToposTotalLeftPullback R₀ R₀ (RingedToposMorphism.id R₀) ⋙
              ringedToposTotalLeftPullback R₀ Bm εm).map (χ3.app Y) ≫
            (ringedToposTotalLeftPullback R₀ R₀ (RingedToposMorphism.id R₀) ⋙
              ringedToposTotalLeftPullback R₀ Bm εm).map (χ2.app Y) ≫
            (ringedToposTotalLeftPullback R₀ R₀ (RingedToposMorphism.id R₀) ⋙
              ringedToposTotalLeftPullback R₀ Bm εm).map (χ1.app Y)) ≫
          Aidεm.counit.app Y := by
          simp only [NatTrans.comp_app, CategoryTheory.Functor.map_comp, Category.assoc]
      _ = ((ringedToposTotalLeftPullback R₀ R₀ (RingedToposMorphism.id R₀) ⋙
              ringedToposTotalLeftPullback R₀ Bm εm).map (χ3.app Y) ≫
            (ringedToposTotalLeftPullback R₀ R₀ (RingedToposMorphism.id R₀) ⋙
              ringedToposTotalLeftPullback R₀ Bm εm).map (χ2.app Y)) ≫
          ((totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv.app
              ((unboundedTotalDirectImage ((RingedToposMorphism.id R₀).comp εm)).obj Y) ≫
            Aidεms.counit.app Y) := by
          rw [← Category.assoc, Category.assoc, h1]
      _ = (((ringedToposTotalLeftPullback R₀ R₀ (RingedToposMorphism.id R₀) ⋙
              ringedToposTotalLeftPullback R₀ Bm εm).map (χ3.app Y ≫ χ2.app Y)) ≫
            (totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv.app
              ((unboundedTotalDirectImage ((RingedToposMorphism.id R₀).comp εm)).obj Y)) ≫
          Aidεms.counit.app Y := by
          rw [← CategoryTheory.Functor.map_comp, ← Category.assoc]
      _ = ((totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv.app
              ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y) ≫
            (ringedToposTotalLeftPullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).map
              (χ3.app Y ≫ χ2.app Y)) ≫
          Aidεms.counit.app Y :=
          congrArg (· ≫ Aidεms.counit.app Y) n1
      _ = ((totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv.app
              ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y) ≫
            ((ringedToposTotalLeftPullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).map
                (χ3.app Y) ≫
              (ringedToposTotalLeftPullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).map
                (χ2.app Y))) ≫
          Aidεms.counit.app Y := by
          rw [CategoryTheory.Functor.map_comp]
      _ = ((totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv.app
              ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y) ≫
            (ringedToposTotalLeftPullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).map
              (χ3.app Y)) ≫
          ((totalPullbackTwoMorphismComparison eπ).inv.app
              ((unboundedTotalDirectImage (ε.comp π)).obj Y) ≫
            Aεπs.counit.app Y) := by
          rw [Category.assoc,
            Category.assoc
              ((ringedToposTotalLeftPullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).map
                (χ3.app Y))
              ((ringedToposTotalLeftPullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).map
                (χ2.app Y)) (Aidεms.counit.app Y), h2, ← Category.assoc]
      _ = (totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv.app
            ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y) ≫
          (((totalPullbackTwoMorphismComparison eπ).inv.app
                ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y) ≫
              (ringedToposTotalLeftPullback R₀ Bm (ε.comp π)).map (χ3.app Y)) ≫
            Aεπs.counit.app Y) := by
          rw [Category.assoc,
            ← Category.assoc
              ((ringedToposTotalLeftPullback R₀ Bm ((RingedToposMorphism.id R₀).comp εm)).map
                (χ3.app Y))
              ((totalPullbackTwoMorphismComparison eπ).inv.app
                ((unboundedTotalDirectImage (ε.comp π)).obj Y)) (Aεπs.counit.app Y)]
          exact congrArg
            (fun t => (totalPullbackCompositionComparison (RingedToposMorphism.id R₀) εm).inv.app
              ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y) ≫ t)
            (congrArg (· ≫ Aεπs.counit.app Y) n2)
      _ = (ringedToposDerivedPullbackSquareIso ε εm (RingedToposMorphism.id R₀) π eπ).hom.app
            ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y) ≫
          Aεπ.counit.app Y := by
          rw [Category.assoc
            ((totalPullbackTwoMorphismComparison eπ).inv.app
              ((unboundedTotalDirectImage π ⋙ unboundedTotalDirectImage ε).obj Y))
            ((ringedToposTotalLeftPullback R₀ Bm (ε.comp π)).map (χ3.app Y))
            (Aεπs.counit.app Y), h3]
          simp only [hsq, NatTrans.comp_app, Category.assoc]
  apply (Aidεm.homEquiv _ Y).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, hS, hRHS]

end HodgeAtoms.Stack
