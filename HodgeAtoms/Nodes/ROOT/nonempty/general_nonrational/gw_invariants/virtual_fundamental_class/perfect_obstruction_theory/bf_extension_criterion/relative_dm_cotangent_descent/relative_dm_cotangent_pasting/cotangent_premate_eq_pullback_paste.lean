module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open scoped Pseudofunctor.StrongTrans Bicategory

universe w

variable {C C' D D' Dm E E' Em : Type w}
  [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
  [SmallCategory Dm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {Km : GrothendieckTopology Dm}
  {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
  {Mm : GrothendieckTopology Em}
  {R : Sheaf J CommRingCat.{w}} {R' : Sheaf J' CommRingCat.{w}}
  {B : Sheaf K CommRingCat.{w}} {B' : Sheaf K' CommRingCat.{w}}
  {Bm : Sheaf Km CommRingCat.{w}}
  {T : Sheaf M CommRingCat.{w}} {T' : Sheaf M' CommRingCat.{w}}
  {Tm : Sheaf Mm CommRingCat.{w}}
  (ε : RingedToposMorphism R B) (ε' : RingedToposMorphism R' B')
  (εm : RingedToposMorphism R Bm)
  (η : RingedToposMorphism R R')
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B')
  (Fm : RingedToposMorphism Tm Bm)
  (π₁ π₂ : RingedToposMorphism B Bm) (pℓ : RingedToposMorphism Bm B')
  (p₁ p₂ : RingedToposMorphism B B')
  (κ₁ κ₂ : RingedToposMorphism T Tm) (qℓ : RingedToposMorphism Tm T')
  (q₁ q₂ : RingedToposMorphism T T')
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
  [(modulePullback R R' η).Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R R' η).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(modulePullback R R' ((RingedToposMorphism.id R).comp η)).Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R R' ((RingedToposMorphism.id R).comp η)).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(modulePullback R R (RingedToposMorphism.id R)).Additive]
  [Functor.HasLeftDerivedFunctor
    ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]

/-- Pre-mate equality when two source maps factor as a varying projection into an
intermediate ringed topos followed by one shared lift. The outer square isomorphisms
and cotangent base-change maps paste from those legs, the two projection square
isomorphisms differ by `τdesc`, and the two projection cotangent base-change maps
agree with `τdesc` after the augmentation counit. Then the two pre-mate composites
agree. -/
@[blueprint "cotangent_premate_eq_pullback_paste"]
theorem ringedToposCotangentPreMateEq_of_pullbackPaste
    (e₁ : RingedToposMorphism.Iso (ε.comp p₁) (η.comp ε'))
    (e₂ : RingedToposMorphism.Iso (ε.comp p₂) (η.comp ε'))
    (eπ₁ : RingedToposMorphism.Iso (ε.comp π₁) ((RingedToposMorphism.id R).comp εm))
    (eπ₂ : RingedToposMorphism.Iso (ε.comp π₂) ((RingedToposMorphism.id R).comp εm))
    (eℓ : RingedToposMorphism.Iso (εm.comp pℓ) (η.comp ε'))
    (d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp F'))
    (d₂ : RingedToposMorphism.Iso (F.comp p₂) (q₂.comp F'))
    (dπ₁ : RingedToposMorphism.Iso (F.comp π₁) (κ₁.comp Fm))
    (dπ₂ : RingedToposMorphism.Iso (F.comp π₂) (κ₂.comp Fm))
    (dℓ : RingedToposMorphism.Iso (Fm.comp pℓ) (qℓ.comp F'))
    (σP₁ : RingedToposMorphism.Iso p₁ (π₁.comp pℓ))
    (σP₂ : RingedToposMorphism.Iso p₂ (π₂.comp pℓ))
    (αR : RingedToposMorphism.Iso η ((RingedToposMorphism.id R).comp η))
    (τdesc :
      (ringedToposTotalLeftPullback R B ε ⋙ ringedToposTotalLeftPullback B Bm π₁) ≅
        (ringedToposTotalLeftPullback R B ε ⋙ ringedToposTotalLeftPullback B Bm π₂))
    (hθ₁ :
      ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₁ e₁ =
      (Functor.isoWhiskerRight
          ((Sheaf.totalPullbackTwoMorphismComparison.{w} αR) ≪≫
            (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w}
              (RingedToposMorphism.id R) η))
          (ringedToposTotalLeftPullback R' B' ε')) ≪≫
        ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
          (ringedToposTotalLeftPullback R R' η)
          (ringedToposTotalLeftPullback R' B' ε')) ≪≫
        ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft
          (ringedToposDerivedPullbackSquareIso.{w} εm ε' η pℓ eℓ)) ≪≫
        (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
          (ringedToposTotalLeftPullback R Bm εm)
          (ringedToposTotalLeftPullback Bm B' pℓ)).symm) ≪≫
        (Functor.isoWhiskerRight
          (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π₁ eπ₁)
          (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
        ((ringedToposTotalLeftPullback R B ε).associator
          (ringedToposTotalLeftPullback B Bm π₁)
          (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
        ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft
          (ringedToposPastedPullbackComp π₁ pℓ p₁ σP₁)))
    (hθ₂ :
      ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₂ e₂ =
      (Functor.isoWhiskerRight
          ((Sheaf.totalPullbackTwoMorphismComparison.{w} αR) ≪≫
            (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w}
              (RingedToposMorphism.id R) η))
          (ringedToposTotalLeftPullback R' B' ε')) ≪≫
        ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
          (ringedToposTotalLeftPullback R R' η)
          (ringedToposTotalLeftPullback R' B' ε')) ≪≫
        ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft
          (ringedToposDerivedPullbackSquareIso.{w} εm ε' η pℓ eℓ)) ≪≫
        (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
          (ringedToposTotalLeftPullback R Bm εm)
          (ringedToposTotalLeftPullback Bm B' pℓ)).symm) ≪≫
        (Functor.isoWhiskerRight
          (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π₂ eπ₂)
          (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
        ((ringedToposTotalLeftPullback R B ε).associator
          (ringedToposTotalLeftPullback B Bm π₂)
          (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
        ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft
          (ringedToposPastedPullbackComp π₂ pℓ p₂ σP₂)))
    (hγ₁ : ringedToposCotangentBaseChange.{w} F F' q₁ p₁ d₁ =
      (ringedToposPastedPullbackComp π₁ pℓ p₁ σP₁).inv.app
          (ringedToposCotangentComplex.{w} F) ≫
        (ringedToposTotalLeftPullback Bm B' pℓ).map
          (ringedToposCotangentBaseChange.{w} F Fm κ₁ π₁ dπ₁) ≫
        ringedToposCotangentBaseChange.{w} Fm F' qℓ pℓ dℓ)
    (hγ₂ : ringedToposCotangentBaseChange.{w} F F' q₂ p₂ d₂ =
      (ringedToposPastedPullbackComp π₂ pℓ p₂ σP₂).inv.app
          (ringedToposCotangentComplex.{w} F) ≫
        (ringedToposTotalLeftPullback Bm B' pℓ).map
          (ringedToposCotangentBaseChange.{w} F Fm κ₂ π₂ dπ₂) ≫
        ringedToposCotangentBaseChange.{w} Fm F' qℓ pℓ dℓ)
    (hθτ : ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π₂ eπ₂ =
      ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π₁ eπ₁ ≪≫
        τdesc)
    (hγτ :
      (ringedToposTotalLeftPullback B Bm π₁).map
          ((derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj.counit.app
            (ringedToposCotangentComplex.{w} F)) ≫
        ringedToposCotangentBaseChange.{w} F Fm κ₁ π₁ dπ₁ =
      τdesc.hom.app
          ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)) ≫
        (ringedToposTotalLeftPullback B Bm π₂).map
          ((derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj.counit.app
            (ringedToposCotangentComplex.{w} F)) ≫
        ringedToposCotangentBaseChange.{w} F Fm κ₂ π₂ dπ₂) :
    let A := (derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj
    let L := (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)
    let K := ringedToposCotangentComplex.{w} F
    (ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₁ e₁).hom.app L ≫
        (ringedToposTotalLeftPullback B B' p₁).map (A.counit.app K) ≫
          ringedToposCotangentBaseChange.{w} F F' q₁ p₁ d₁ =
      (ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₂ e₂).hom.app L ≫
        (ringedToposTotalLeftPullback B B' p₂).map (A.counit.app K) ≫
          ringedToposCotangentBaseChange.{w} F F' q₂ p₂ d₂ := by
  dsimp only
  set A := (derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj with hA
  set K := ringedToposCotangentComplex.{w} F with hK
  set L := (unboundedTotalDirectImage ε).obj K with hL
  set c : ringedToposTotalLeftPullback R R' η ≅
      (ringedToposTotalLeftPullback R R (RingedToposMorphism.id R) ⋙
        ringedToposTotalLeftPullback R R' η) :=
    (Sheaf.totalPullbackTwoMorphismComparison.{w} αR) ≪≫
      (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w}
        (RingedToposMorphism.id R) η) with hc
  set θℓ := ringedToposDerivedPullbackSquareIso.{w} εm ε' η pℓ eℓ with hθℓ
  set θπ₁ := ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π₁ eπ₁
    with hθπ₁
  set θπ₂ := ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π₂ eπ₂
    with hθπ₂
  set γℓ := ringedToposCotangentBaseChange.{w} Fm F' qℓ pℓ dℓ with hγℓ
  set γπ₁ := ringedToposCotangentBaseChange.{w} F Fm κ₁ π₁ dπ₁ with hγπ₁
  set γπ₂ := ringedToposCotangentBaseChange.{w} F Fm κ₂ π₂ dπ₂ with hγπ₂
  set θp₁ := ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₁ e₁ with hθp₁
  set θp₂ := ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₂ e₂ with hθp₂
  set pastedP₁ := ringedToposPastedPullbackComp π₁ pℓ p₁ σP₁ with hpastedP₁
  set pastedP₂ := ringedToposPastedPullbackComp π₂ pℓ p₂ σP₂ with hpastedP₂
  have hθ₁app : θp₁.hom.app L =
      (ringedToposTotalLeftPullback R' B' ε').map (c.hom.app L) ≫
        θℓ.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
        (ringedToposTotalLeftPullback Bm B' pℓ).map (θπ₁.hom.app L) ≫
        pastedP₁.hom.app ((ringedToposTotalLeftPullback R B ε).obj L) := by
    have hrest : (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R R' η)
              (ringedToposTotalLeftPullback R' B' ε')) ≪≫
            ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft θℓ) ≪≫
            (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R Bm εm)
              (ringedToposTotalLeftPullback Bm B' pℓ)).symm) ≪≫
            (Functor.isoWhiskerRight θπ₁ (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).associator
              (ringedToposTotalLeftPullback B Bm π₁)
              (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft pastedP₁)).hom.app L =
        θℓ.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
          (ringedToposTotalLeftPullback Bm B' pℓ).map (θπ₁.hom.app L) ≫
          pastedP₁.hom.app ((ringedToposTotalLeftPullback R B ε).obj L) := by
      repeat rw [Iso.trans_hom, NatTrans.comp_app]
      rw [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
        Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
      repeat rw [Functor.associator_hom_app]
      rw [Iso.symm_hom, Functor.associator_inv_app]
      simp only [Category.id_comp]
    have hstep : θp₁.hom.app L =
        (Functor.isoWhiskerRight
          ((Sheaf.totalPullbackTwoMorphismComparison.{w} αR) ≪≫
            (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w}
              (RingedToposMorphism.id R) η))
          (ringedToposTotalLeftPullback R' B' ε')).hom.app L ≫
          (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R R' η)
              (ringedToposTotalLeftPullback R' B' ε')) ≪≫
            ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft θℓ) ≪≫
            (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R Bm εm)
              (ringedToposTotalLeftPullback Bm B' pℓ)).symm) ≪≫
            (Functor.isoWhiskerRight θπ₁ (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).associator
              (ringedToposTotalLeftPullback B Bm π₁)
              (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft pastedP₁)).hom.app L := by
      rw [hθ₁, Iso.trans_hom, NatTrans.comp_app]
      congr
    rw [hstep, hrest, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
    erw [← hc]
    congr
  have hθ₂app : θp₂.hom.app L =
      (ringedToposTotalLeftPullback R' B' ε').map (c.hom.app L) ≫
        θℓ.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
        (ringedToposTotalLeftPullback Bm B' pℓ).map (θπ₂.hom.app L) ≫
        pastedP₂.hom.app ((ringedToposTotalLeftPullback R B ε).obj L) := by
    have hrest : (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R R' η)
              (ringedToposTotalLeftPullback R' B' ε')) ≪≫
            ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft θℓ) ≪≫
            (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R Bm εm)
              (ringedToposTotalLeftPullback Bm B' pℓ)).symm) ≪≫
            (Functor.isoWhiskerRight θπ₂ (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).associator
              (ringedToposTotalLeftPullback B Bm π₂)
              (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft pastedP₂)).hom.app L =
        θℓ.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
          (ringedToposTotalLeftPullback Bm B' pℓ).map (θπ₂.hom.app L) ≫
          pastedP₂.hom.app ((ringedToposTotalLeftPullback R B ε).obj L) := by
      repeat rw [Iso.trans_hom, NatTrans.comp_app]
      rw [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
        Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
      repeat rw [Functor.associator_hom_app]
      rw [Iso.symm_hom, Functor.associator_inv_app]
      simp only [Category.id_comp]
    have hstep : θp₂.hom.app L =
        (Functor.isoWhiskerRight
          ((Sheaf.totalPullbackTwoMorphismComparison.{w} αR) ≪≫
            (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w}
              (RingedToposMorphism.id R) η))
          (ringedToposTotalLeftPullback R' B' ε')).hom.app L ≫
          (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R R' η)
              (ringedToposTotalLeftPullback R' B' ε')) ≪≫
            ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft θℓ) ≪≫
            (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R Bm εm)
              (ringedToposTotalLeftPullback Bm B' pℓ)).symm) ≪≫
            (Functor.isoWhiskerRight θπ₂ (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).associator
              (ringedToposTotalLeftPullback B Bm π₂)
              (ringedToposTotalLeftPullback Bm B' pℓ)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft pastedP₂)).hom.app L := by
      rw [hθ₂, Iso.trans_hom, NatTrans.comp_app]
      congr
    rw [hstep, hrest, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
    erw [← hc]
    congr
  have hfact : ∀ {π : RingedToposMorphism B Bm} {p : RingedToposMorphism B B'}
      {θπ : (ringedToposTotalLeftPullback R R (RingedToposMorphism.id R) ⋙
          ringedToposTotalLeftPullback R Bm εm) ≅
        (ringedToposTotalLeftPullback R B ε ⋙ ringedToposTotalLeftPullback B Bm π)}
      {γπ : (ringedToposTotalLeftPullback B Bm π).obj K ⟶
        ringedToposCotangentComplex.{w} Fm}
      {θp : (ringedToposTotalLeftPullback R R' η ⋙ ringedToposTotalLeftPullback R' B' ε') ≅
        (ringedToposTotalLeftPullback R B ε ⋙ ringedToposTotalLeftPullback B B' p)}
      {γp : (ringedToposTotalLeftPullback B B' p).obj K ⟶
        ringedToposCotangentComplex.{w} F'}
      {σP : RingedToposMorphism.Iso p (π.comp pℓ)},
      θp.hom.app L =
        (ringedToposTotalLeftPullback R' B' ε').map (c.hom.app L) ≫
          θℓ.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
          (ringedToposTotalLeftPullback Bm B' pℓ).map (θπ.hom.app L) ≫
          (ringedToposPastedPullbackComp π pℓ p σP).hom.app
            ((ringedToposTotalLeftPullback R B ε).obj L) →
      γp =
        (ringedToposPastedPullbackComp π pℓ p σP).inv.app K ≫
          (ringedToposTotalLeftPullback Bm B' pℓ).map γπ ≫ γℓ →
      θp.hom.app L ≫ (ringedToposTotalLeftPullback B B' p).map (A.counit.app K) ≫ γp =
        (ringedToposTotalLeftPullback R' B' ε').map (c.hom.app L) ≫
          θℓ.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
          (ringedToposTotalLeftPullback Bm B' pℓ).map
            (θπ.hom.app L ≫ (ringedToposTotalLeftPullback B Bm π).map (A.counit.app K) ≫ γπ) ≫
          γℓ := by
    intro π p θπ γπ θp γp σP hθp hγp
    have hnat : (ringedToposPastedPullbackComp π pℓ p σP).hom.app
          ((ringedToposTotalLeftPullback R B ε).obj L) ≫
          (ringedToposTotalLeftPullback B B' p).map (A.counit.app K) =
        (ringedToposTotalLeftPullback Bm B' pℓ).map
          ((ringedToposTotalLeftPullback B Bm π).map (A.counit.app K)) ≫
          (ringedToposPastedPullbackComp π pℓ p σP).hom.app K := by
      have h := (ringedToposPastedPullbackComp π pℓ p σP).hom.naturality (A.counit.app K)
      simpa only [hK, hL, Functor.comp_map, Functor.comp_obj, Functor.id_obj] using h.symm
    have hnat' : (ringedToposPastedPullbackComp π pℓ p σP).hom.app
          ((ringedToposTotalLeftPullback R B ε).obj L) ≫
          (ringedToposTotalLeftPullback B B' p).map (A.counit.app K) ≫
          (ringedToposPastedPullbackComp π pℓ p σP).inv.app K =
        (ringedToposTotalLeftPullback Bm B' pℓ).map
          ((ringedToposTotalLeftPullback B Bm π).map (A.counit.app K)) := by
      rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id_app]
      exact Category.comp_id _
    rw [hθp, hγp]
    simp only [Category.assoc]
    rw [reassoc_of% hnat']
    rw [← reassoc_of% (Functor.map_comp (ringedToposTotalLeftPullback Bm B' pℓ)
      ((ringedToposTotalLeftPullback B Bm π).map (A.counit.app K)) γπ)]
    rw [← reassoc_of% (Functor.map_comp (ringedToposTotalLeftPullback Bm B' pℓ) (θπ.hom.app L)
      ((ringedToposTotalLeftPullback B Bm π).map (A.counit.app K) ≫ γπ))]
  have h1 := hfact hθ₁app hγ₁
  have h2 := hfact hθ₂app hγ₂
  rw [h1, h2]
  congr 1
  congr 1
  congr 1
  have hθτapp : θπ₂.hom.app L = θπ₁.hom.app L ≫ τdesc.hom.app L := by
    have h := congrArg (fun i => i.hom.app L) hθτ
    rw [Iso.trans_hom, NatTrans.comp_app] at h
    exact h
  have htail :
      (ringedToposTotalLeftPullback B Bm π₁).map (A.counit.app K) ≫ γπ₁ =
        τdesc.hom.app L ≫
          (ringedToposTotalLeftPullback B Bm π₂).map (A.counit.app K) ≫ γπ₂ := hγτ
  have hfinal :
      θπ₂.hom.app L ≫ (ringedToposTotalLeftPullback B Bm π₂).map (A.counit.app K) ≫ γπ₂ =
        θπ₁.hom.app L ≫ (ringedToposTotalLeftPullback B Bm π₁).map (A.counit.app K) ≫ γπ₁ := by
    rw [hθτapp]
    simp only [Category.assoc]
    rw [htail]
  exact congrArg (ringedToposTotalLeftPullback Bm B' pℓ).map hfinal.symm

end HodgeAtoms.Stack
