module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso

@[expose] public noncomputable section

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
  (pℓ : RingedToposMorphism B Bm) (π₁ π₂ : RingedToposMorphism Bm B')
  (p₁ p₂ : RingedToposMorphism B B')
  (qℓ : RingedToposMorphism T Tm) (κ₁ κ₂ : RingedToposMorphism Tm T')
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

/-- Pasting of pre-mate composites through an intermediate ringed topos: given two
factorizations of the source and chart squares through a common intermediate augmentation
and chart, whose square isomorphisms and cotangent base-change maps paste from the
intermediate and projection factors (`hθ₁`, `hθ₂`, `hγ₁`, `hγ₂`), and whose two projection
factors are identified by whiskering with the comparison `τfun` between the projections
(`hθτ`, `hγτ`), the two pre-mate composites
`θᵢ ≫ pullback of counit ≫ γᵢ` are equal. This is the derived-category algebra step of
homotopy invariance for presentation maps: each pre-mate composite factors as the common
intermediate pre-mate composite pulled back along the projection, followed by the projection
pre-mate composite, and the two projection composites agree by `hθτ` and `hγτ`. -/
@[blueprint "relative_dm_cotangent_homotopy_premate_paste"]
theorem ringedToposCotangentPreMateEq_of_intermediatePaste
    (e₁ : RingedToposMorphism.Iso (ε.comp p₁) (η.comp ε'))
    (e₂ : RingedToposMorphism.Iso (ε.comp p₂) (η.comp ε'))
    (eℓ : RingedToposMorphism.Iso (ε.comp pℓ) ((RingedToposMorphism.id R).comp εm))
    (eπ₁ : RingedToposMorphism.Iso (εm.comp π₁) (η.comp ε'))
    (eπ₂ : RingedToposMorphism.Iso (εm.comp π₂) (η.comp ε'))
    (d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp F'))
    (d₂ : RingedToposMorphism.Iso (F.comp p₂) (q₂.comp F'))
    (dℓ : RingedToposMorphism.Iso (F.comp pℓ) (qℓ.comp Fm))
    (dπ₁ : RingedToposMorphism.Iso (Fm.comp π₁) (κ₁.comp F'))
    (dπ₂ : RingedToposMorphism.Iso (Fm.comp π₂) (κ₂.comp F'))
    (σP₁ : RingedToposMorphism.Iso p₁ (pℓ.comp π₁))
    (σP₂ : RingedToposMorphism.Iso p₂ (pℓ.comp π₂))
    (αR : RingedToposMorphism.Iso η ((RingedToposMorphism.id R).comp η))
    (τfun : (ringedToposTotalLeftPullback Bm B' π₁) ≅ (ringedToposTotalLeftPullback Bm B' π₂))
    (hθ₁ :
      ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₁ e₁ =
      (Functor.isoWhiskerRight
          ((Sheaf.totalPullbackTwoMorphismComparison.{w} αR) ≪≫
            (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w} (RingedToposMorphism.id R) η))
          (ringedToposTotalLeftPullback R' B' ε')) ≪≫
        ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator (ringedToposTotalLeftPullback R R' η) (ringedToposTotalLeftPullback R' B' ε')) ≪≫
        ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft
          (ringedToposDerivedPullbackSquareIso.{w} εm ε' η π₁ eπ₁)) ≪≫
        (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator (ringedToposTotalLeftPullback R Bm εm) (ringedToposTotalLeftPullback Bm B' π₁)).symm) ≪≫
        (Functor.isoWhiskerRight
          (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) pℓ eℓ)
          (ringedToposTotalLeftPullback Bm B' π₁)) ≪≫
        ((ringedToposTotalLeftPullback R B ε).associator (ringedToposTotalLeftPullback B Bm pℓ) (ringedToposTotalLeftPullback Bm B' π₁)) ≪≫
        ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft
          (ringedToposPastedPullbackComp pℓ π₁ p₁ σP₁)))
    (hθ₂ :
      ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₂ e₂ =
      (Functor.isoWhiskerRight
          ((Sheaf.totalPullbackTwoMorphismComparison.{w} αR) ≪≫
            (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w} (RingedToposMorphism.id R) η))
          (ringedToposTotalLeftPullback R' B' ε')) ≪≫
        ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator (ringedToposTotalLeftPullback R R' η) (ringedToposTotalLeftPullback R' B' ε')) ≪≫
        ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft
          (ringedToposDerivedPullbackSquareIso.{w} εm ε' η π₂ eπ₂)) ≪≫
        (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator (ringedToposTotalLeftPullback R Bm εm) (ringedToposTotalLeftPullback Bm B' π₂)).symm) ≪≫
        (Functor.isoWhiskerRight
          (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) pℓ eℓ)
          (ringedToposTotalLeftPullback Bm B' π₂)) ≪≫
        ((ringedToposTotalLeftPullback R B ε).associator (ringedToposTotalLeftPullback B Bm pℓ) (ringedToposTotalLeftPullback Bm B' π₂)) ≪≫
        ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft
          (ringedToposPastedPullbackComp pℓ π₂ p₂ σP₂)))
    (hγ₁ : ringedToposCotangentBaseChange.{w} F F' q₁ p₁ d₁ =
      (ringedToposPastedPullbackComp pℓ π₁ p₁ σP₁).inv.app
          (ringedToposCotangentComplex.{w} F) ≫
        (ringedToposTotalLeftPullback Bm B' π₁).map
          (ringedToposCotangentBaseChange.{w} F Fm qℓ pℓ dℓ) ≫
        ringedToposCotangentBaseChange.{w} Fm F' κ₁ π₁ dπ₁)
    (hγ₂ : ringedToposCotangentBaseChange.{w} F F' q₂ p₂ d₂ =
      (ringedToposPastedPullbackComp pℓ π₂ p₂ σP₂).inv.app
          (ringedToposCotangentComplex.{w} F) ≫
        (ringedToposTotalLeftPullback Bm B' π₂).map
          (ringedToposCotangentBaseChange.{w} F Fm qℓ pℓ dℓ) ≫
        ringedToposCotangentBaseChange.{w} Fm F' κ₂ π₂ dπ₂)
    (hθτ : ringedToposDerivedPullbackSquareIso.{w} εm ε' η π₂ eπ₂ =
      ringedToposDerivedPullbackSquareIso.{w} εm ε' η π₁ eπ₁ ≪≫
        Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R Bm εm) τfun)
    (hγτ : ringedToposCotangentBaseChange.{w} Fm F' κ₁ π₁ dπ₁ =
      τfun.hom.app
          (ringedToposCotangentComplex.{w} Fm) ≫
        ringedToposCotangentBaseChange.{w} Fm F' κ₂ π₂ dπ₂) :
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
  set Km := ringedToposCotangentComplex.{w} Fm with hKm
  set L := (unboundedTotalDirectImage ε).obj K with hL
  set c : ringedToposTotalLeftPullback R R' η ≅
      (ringedToposTotalLeftPullback R R (RingedToposMorphism.id R) ⋙
        ringedToposTotalLeftPullback R R' η) :=
    (Sheaf.totalPullbackTwoMorphismComparison.{w} αR) ≪≫
      (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w} (RingedToposMorphism.id R)
        η) with hc
  set θℓ := ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) pℓ eℓ with hθℓ
  set θπ₁ := ringedToposDerivedPullbackSquareIso.{w} εm ε' η π₁ eπ₁ with hθπ₁
  set θπ₂ := ringedToposDerivedPullbackSquareIso.{w} εm ε' η π₂ eπ₂ with hθπ₂
  set γℓ := ringedToposCotangentBaseChange.{w} F Fm qℓ pℓ dℓ with hγℓ
  set γπ₁ := ringedToposCotangentBaseChange.{w} Fm F' κ₁ π₁ dπ₁ with hγπ₁
  set γπ₂ := ringedToposCotangentBaseChange.{w} Fm F' κ₂ π₂ dπ₂ with hγπ₂
  set θp₁ := ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₁ e₁ with hθp₁
  set θp₂ := ringedToposDerivedPullbackSquareIso.{w} ε ε' η p₂ e₂ with hθp₂
  set pastedP₁ := ringedToposPastedPullbackComp pℓ π₁ p₁ σP₁ with hpastedP₁
  set pastedP₂ := ringedToposPastedPullbackComp pℓ π₂ p₂ σP₂ with hpastedP₂
  have hθ₁app : θp₁.hom.app L =
      (ringedToposTotalLeftPullback R' B' ε').map (c.hom.app L) ≫
        θπ₁.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
        (ringedToposTotalLeftPullback Bm B' π₁).map (θℓ.hom.app L) ≫
        pastedP₁.hom.app ((ringedToposTotalLeftPullback R B ε).obj L) := by
    have hrest : (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R R' η) (ringedToposTotalLeftPullback R' B' ε')) ≪≫
            ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft θπ₁) ≪≫
            (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R Bm εm) (ringedToposTotalLeftPullback Bm B' π₁)).symm) ≪≫
            (Functor.isoWhiskerRight θℓ (ringedToposTotalLeftPullback Bm B' π₁)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).associator
              (ringedToposTotalLeftPullback B Bm pℓ) (ringedToposTotalLeftPullback Bm B' π₁)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft pastedP₁)).hom.app L =
        θπ₁.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
          (ringedToposTotalLeftPullback Bm B' π₁).map (θℓ.hom.app L) ≫
          pastedP₁.hom.app ((ringedToposTotalLeftPullback R B ε).obj L) := by
      repeat rw [Iso.trans_hom, NatTrans.comp_app]
      rw [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
        Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
      repeat rw [Functor.associator_hom_app]
      rw [Iso.symm_hom, Functor.associator_inv_app]
      simp only [Category.id_comp, Category.assoc]
    have hstep : θp₁.hom.app L =
        (Functor.isoWhiskerRight
          ((Sheaf.totalPullbackTwoMorphismComparison.{w} αR) ≪≫
            (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w}
              (RingedToposMorphism.id R) η))
          (ringedToposTotalLeftPullback R' B' ε')).hom.app L ≫
          (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R R' η) (ringedToposTotalLeftPullback R' B' ε')) ≪≫
            ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft θπ₁) ≪≫
            (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R Bm εm) (ringedToposTotalLeftPullback Bm B' π₁)).symm) ≪≫
            (Functor.isoWhiskerRight θℓ (ringedToposTotalLeftPullback Bm B' π₁)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).associator
              (ringedToposTotalLeftPullback B Bm pℓ) (ringedToposTotalLeftPullback Bm B' π₁)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft pastedP₁)).hom.app L := by
      rw [hθ₁, Iso.trans_hom, NatTrans.comp_app]
      congr
    rw [hstep, hrest, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
    erw [← hc]
    congr
  have hθ₂app : θp₂.hom.app L =
      (ringedToposTotalLeftPullback R' B' ε').map (c.hom.app L) ≫
        θπ₂.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
        (ringedToposTotalLeftPullback Bm B' π₂).map (θℓ.hom.app L) ≫
        pastedP₂.hom.app ((ringedToposTotalLeftPullback R B ε).obj L) := by
    have hrest : (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R R' η) (ringedToposTotalLeftPullback R' B' ε')) ≪≫
            ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft θπ₂) ≪≫
            (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R Bm εm) (ringedToposTotalLeftPullback Bm B' π₂)).symm) ≪≫
            (Functor.isoWhiskerRight θℓ (ringedToposTotalLeftPullback Bm B' π₂)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).associator
              (ringedToposTotalLeftPullback B Bm pℓ) (ringedToposTotalLeftPullback Bm B' π₂)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft pastedP₂)).hom.app L =
        θπ₂.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
          (ringedToposTotalLeftPullback Bm B' π₂).map (θℓ.hom.app L) ≫
          pastedP₂.hom.app ((ringedToposTotalLeftPullback R B ε).obj L) := by
      repeat rw [Iso.trans_hom, NatTrans.comp_app]
      rw [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
        Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
      repeat rw [Functor.associator_hom_app]
      rw [Iso.symm_hom, Functor.associator_inv_app]
      simp only [Category.id_comp, Category.assoc]
    have hstep : θp₂.hom.app L =
        (Functor.isoWhiskerRight
          ((Sheaf.totalPullbackTwoMorphismComparison.{w} αR) ≪≫
            (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w}
              (RingedToposMorphism.id R) η))
          (ringedToposTotalLeftPullback R' B' ε')).hom.app L ≫
          (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R R' η) (ringedToposTotalLeftPullback R' B' ε')) ≪≫
            ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).isoWhiskerLeft θπ₂) ≪≫
            (((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).associator
              (ringedToposTotalLeftPullback R Bm εm) (ringedToposTotalLeftPullback Bm B' π₂)).symm) ≪≫
            (Functor.isoWhiskerRight θℓ (ringedToposTotalLeftPullback Bm B' π₂)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).associator
              (ringedToposTotalLeftPullback B Bm pℓ) (ringedToposTotalLeftPullback Bm B' π₂)) ≪≫
            ((ringedToposTotalLeftPullback R B ε).isoWhiskerLeft pastedP₂)).hom.app L := by
      rw [hθ₂, Iso.trans_hom, NatTrans.comp_app]
      congr
    rw [hstep, hrest, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
    erw [← hc]
    congr
  have hfact : ∀ {π : RingedToposMorphism Bm B'} {p : RingedToposMorphism B B'}
      {θπ : (ringedToposTotalLeftPullback R R' η ⋙ ringedToposTotalLeftPullback R' B' ε') ≅
        (ringedToposTotalLeftPullback R Bm εm ⋙ ringedToposTotalLeftPullback Bm B' π)}
      {γπ : (ringedToposTotalLeftPullback Bm B' π).obj Km ⟶
        ringedToposCotangentComplex.{w} F'}
      {θp : (ringedToposTotalLeftPullback R R' η ⋙ ringedToposTotalLeftPullback R' B' ε') ≅
        (ringedToposTotalLeftPullback R B ε ⋙ ringedToposTotalLeftPullback B B' p)}
      {γp : (ringedToposTotalLeftPullback B B' p).obj K ⟶
        ringedToposCotangentComplex.{w} F'}
      {σP : RingedToposMorphism.Iso p (pℓ.comp π)},
      θp.hom.app L =
        (ringedToposTotalLeftPullback R' B' ε').map (c.hom.app L) ≫
          θπ.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
          (ringedToposTotalLeftPullback Bm B' π).map (θℓ.hom.app L) ≫
          (ringedToposPastedPullbackComp pℓ π p σP).hom.app
            ((ringedToposTotalLeftPullback R B ε).obj L) →
      γp =
        (ringedToposPastedPullbackComp pℓ π p σP).inv.app K ≫
          (ringedToposTotalLeftPullback Bm B' π).map γℓ ≫ γπ →
      θp.hom.app L ≫ (ringedToposTotalLeftPullback B B' p).map (A.counit.app K) ≫ γp =
        (ringedToposTotalLeftPullback R' B' ε').map (c.hom.app L) ≫
          θπ.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
          (ringedToposTotalLeftPullback Bm B' π).map
            (θℓ.hom.app L ≫ (ringedToposTotalLeftPullback B Bm pℓ).map (A.counit.app K) ≫ γℓ) ≫
          γπ := by
    intro π p θπ γπ θp γp σP hθp hγp
    have hnat : (ringedToposPastedPullbackComp pℓ π p σP).hom.app
          ((ringedToposTotalLeftPullback R B ε).obj L) ≫
          (ringedToposTotalLeftPullback B B' p).map (A.counit.app K) =
        (ringedToposTotalLeftPullback Bm B' π).map
          ((ringedToposTotalLeftPullback B Bm pℓ).map (A.counit.app K)) ≫
          (ringedToposPastedPullbackComp pℓ π p σP).hom.app K := by
      have h := (ringedToposPastedPullbackComp pℓ π p σP).hom.naturality (A.counit.app K)
      simpa only [hK, hL, Functor.comp_map, Functor.comp_obj, Functor.id_obj] using h.symm
    have hnat' : (ringedToposPastedPullbackComp pℓ π p σP).hom.app
          ((ringedToposTotalLeftPullback R B ε).obj L) ≫
          (ringedToposTotalLeftPullback B B' p).map (A.counit.app K) ≫
          (ringedToposPastedPullbackComp pℓ π p σP).inv.app K =
        (ringedToposTotalLeftPullback Bm B' π).map
          ((ringedToposTotalLeftPullback B Bm pℓ).map (A.counit.app K)) := by
      rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id_app]
      exact Category.comp_id _
    rw [hθp, hγp]
    simp only [Category.assoc]
    rw [reassoc_of% hnat']
    rw [← reassoc_of% (Functor.map_comp (ringedToposTotalLeftPullback Bm B' π)
      ((ringedToposTotalLeftPullback B Bm pℓ).map (A.counit.app K)) γℓ)]
    rw [← reassoc_of% (Functor.map_comp (ringedToposTotalLeftPullback Bm B' π) (θℓ.hom.app L)
      ((ringedToposTotalLeftPullback B Bm pℓ).map (A.counit.app K) ≫ γℓ))]
  have h1 := hfact hθ₁app hγ₁
  have h2 := hfact hθ₂app hγ₂
  rw [h1, h2]
  congr 1
  have hθτapp : θπ₂.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) =
      θπ₁.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
        τfun.hom.app ((ringedToposTotalLeftPullback R Bm εm).obj
          ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L)) := by
    have h := congrArg (fun η => η.hom.app
      ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L)) hθτ
    rw [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app] at h
    exact h
  have hnatτ : (ringedToposTotalLeftPullback Bm B' π₁).map
        (θℓ.hom.app L ≫ (ringedToposTotalLeftPullback B Bm pℓ).map (A.counit.app K) ≫ γℓ) ≫
        τfun.hom.app Km =
      τfun.hom.app ((ringedToposTotalLeftPullback R Bm εm).obj
          ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L)) ≫
        (ringedToposTotalLeftPullback Bm B' π₂).map
          (θℓ.hom.app L ≫ (ringedToposTotalLeftPullback B Bm pℓ).map (A.counit.app K) ≫ γℓ) := by
    have h := τfun.hom.naturality
      (θℓ.hom.app L ≫ (ringedToposTotalLeftPullback B Bm pℓ).map (A.counit.app K) ≫ γℓ)
    simpa only [Functor.comp_map, Functor.comp_obj] using h
  have hγτ' : γπ₁ = τfun.hom.app Km ≫ γπ₂ := hγτ
  have hfinal : θπ₂.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
        (ringedToposTotalLeftPullback Bm B' π₂).map
          (θℓ.hom.app L ≫ (ringedToposTotalLeftPullback B Bm pℓ).map (A.counit.app K) ≫ γℓ) ≫
        γπ₂ =
      θπ₁.hom.app ((ringedToposTotalLeftPullback R R (RingedToposMorphism.id R)).obj L) ≫
        (ringedToposTotalLeftPullback Bm B' π₁).map
          (θℓ.hom.app L ≫ (ringedToposTotalLeftPullback B Bm pℓ).map (A.counit.app K) ≫ γℓ) ≫
        γπ₁ := by
    rw [hθτapp]
    simp only [Category.assoc]
    rw [← reassoc_of% hnatτ, ← hγτ']
  exact hfinal.symm

end HodgeAtoms.Stack
