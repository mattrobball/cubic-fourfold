module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_simplicial_map_of_eta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.totalPullbackMapOfEta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageMapOfEta.api
import StacksFrontier.CategoryTheory.Adjunction.TransposeConjugate
import StacksFrontier.LinearAlgebra.ExteriorPower.SemilinearDerived
import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-! # Cotangent base change along a map of inverse images

Step 1d of assessment #1042 for `homotopy_projection_counit_base_change`: the
cotangent base-change map at `π` equals the derived pullback map induced by a
ring-compatible map `η` of inverse images from `π` to `σ`, applied at the
cotangent complex, followed by the cotangent map at `σ`. -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C₁ C₂ E₁ E₂ : Type w} [SmallCategory C₁] [SmallCategory C₂]
  [SmallCategory E₁] [SmallCategory E₂]
variable {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
  {M₁ : GrothendieckTopology E₁} {M₂ : GrothendieckTopology E₂}
variable [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [M₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify M₁ AddCommGrpCat.{w}] [M₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [M₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify M₂ AddCommGrpCat.{w}] [M₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {B : Sheaf J₁ CommRingCat.{w}} {Bm : Sheaf J₂ CommRingCat.{w}}
  {T : Sheaf M₁ CommRingCat.{w}} {Tm : Sheaf M₂ CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]

omit [M₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify M₁ AddCommGrpCat.{w}] [M₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [M₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify M₂ AddCommGrpCat.{w}] [M₂.WEqualsLocallyBijective AddCommGrpCat.{w}] in
set_option backward.isDefEq.respectTransparency false in
/-- The cotangent base-change map at `π` is the derived pullback map induced
by `η` at the cotangent complex followed by the cotangent map at `σ`. -/
theorem ringedToposCotangentBaseChange_eq_mapOfEta_comp
    {F : RingedToposMorphism T B} {Fm : RingedToposMorphism Tm Bm}
    {π σ : RingedToposMorphism B Bm} {κ : RingedToposMorphism T Tm}
    (η : π.geometric.L ⟶ σ.geometric.L)
    (hη : (sheafCompose J₁ (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction σ.geometric).homEquiv B Bm
          σ.structureMap) ≫
      (conjugateEquiv σ.geometric.adj π.geometric.adj η).app
        ((sheafCompose J₂ (forget CommRingCat.{w})).obj Bm) =
      (sheafCompose J₁ (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv B Bm
          π.structureMap))
    (eπ : RingedToposMorphism.Iso (F.comp π) (κ.comp Fm))
    (aσ : (Sheaf.ringedInverseImage σ.geometric).obj
        ((Sheaf.ringedInverseImage F.geometric).obj T) ⟶
      (Sheaf.ringedInverseImage Fm.geometric).obj Tm)
    (commσ : (Sheaf.ringedInverseImage σ.geometric).map F.structureMap ≫
      σ.structureMap = aσ ≫ Fm.structureMap)
    (hα : ∀ {V : C₁} {U : C₂}
      (p : (π.geometric.L.obj ((presheafToSheaf J₁ (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections σ.geometric aσ
          ((η.app ((presheafToSheaf J₁ (Type w)).obj (yoneda.obj V))).hom.app
            (op U) p) =
        cotangentPulledBackRingSections π.geometric
          (RingedToposMorphism.squareBaseRingMap F Fm κ π eπ).1 p)
    (hβ : ∀ {V : C₁} {U : C₂}
      (p : (π.geometric.L.obj ((presheafToSheaf J₁ (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections σ.geometric σ.structureMap
          ((η.app ((presheafToSheaf J₁ (Type w)).obj (yoneda.obj V))).hom.app
            (op U) p) =
        cotangentPulledBackRingSections π.geometric π.structureMap p) :
    ringedToposCotangentBaseChange F Fm κ π eπ =
      (ringedToposTotalLeftPullbackMapOfEta η hη).app (ringedToposCotangentComplex F) ≫
        ringedToposCotangentMap F.structureMap Fm.structureMap σ aσ commσ := by
  let Fπ := modulePullback B Bm π
  let adjπ := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction B Bm π
  let Hπ := modulePullback_preserves_kflat_and_quasi_iso B Bm π
  letI : Fπ.Additive := Hπ.choose
  let aπ := (RingedToposMorphism.squareBaseRingMap F Fm κ π eπ).1
  let commπ := (RingedToposMorphism.squareBaseRingMap F Fm κ π eπ).2
  let kπ := (ringedToposCotangentSimplicialMap_exists F.structureMap Fm.structureMap π
    aπ commπ).choose
  let s := cotangentSimplicialModuleOfSheafMap.{w} F.structureMap
  let t := cotangentSimplicialModuleOfSheafMap.{w} Fm.structureMap
  let lπ : s ⋙ Fπ ⟶ t := (adjπ.whiskerRight _).homEquiv s t |>.symm kπ
  let Eπ := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso Fπ
  let Lc := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let mπ := (Eπ.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map lπ
  let nπ := (HomologicalComplex.mapExtendCanonicalIso Fπ Lc
      ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map mπ
  let Gπ := Fπ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B))
    (ComplexShape.up ℤ)
  letI : Gπ.HasLeftDerivedFunctor W := Hπ.choose_spec.2
  let K := cotangentCochainComplexOfSheafMap.{w} F.structureMap
  let Fσ := modulePullback B Bm σ
  let adjσ := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction B Bm σ
  let Hσ := modulePullback_preserves_kflat_and_quasi_iso B Bm σ
  letI : Fσ.Additive := Hσ.choose
  let kσ := (ringedToposCotangentSimplicialMap_exists F.structureMap Fm.structureMap σ
    aσ commσ).choose
  let lσ : s ⋙ Fσ ⟶ t := (adjσ.whiskerRight _).homEquiv s t |>.symm kσ
  let Eσ := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso Fσ
  let mσ := (Eσ.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map lσ
  let nσ := (HomologicalComplex.mapExtendCanonicalIso Fσ Lc
      ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map mσ
  let Gσ := Fσ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  letI : Gσ.HasLeftDerivedFunctor W := Hσ.choose_spec.2
  have hk : kπ = kσ ≫ Functor.whiskerLeft t (moduleDirectImageMapOfEta η hη) :=
    cotangentSimplicialMap_comp_moduleDirectImageMapOfEta η hη aπ aσ commπ commσ hα hβ
  have hl : lπ = Functor.whiskerLeft s (modulePullbackMapOfEta η hη) ≫ lσ := by
    ext X : 1
    rw [Stacks.CategoryTheory.Adjunction.whiskerRight_homEquiv_symm_app, hk]
    have happ : (kσ ≫ Functor.whiskerLeft t (moduleDirectImageMapOfEta η hη)).app X =
        kσ.app X ≫ (moduleDirectImageMapOfEta η hη).app (t.obj X) := rfl
    rw [happ, ← modulePullbackMapOfEta_conjugateEquiv_apply η hη]
    erw [Stacks.CategoryTheory.homEquiv_symm_conjugateEquiv]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
    congr 1
  have hE : (Eπ.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map
        (Functor.whiskerLeft s (modulePullbackMapOfEta η hη)) =
      ((modulePullbackMapOfEta η hη).mapHomologicalComplex
        (ComplexShape.down ℕ)).app Lc ≫ (Eσ.app s).hom := by
    ext n : 1
    show ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
        Fπ).hom.app s).f n ≫
        ((AlgebraicTopology.alternatingFaceMapComplex _).map
          (Functor.whiskerLeft s (modulePullbackMapOfEta η hη))).f n =
      (((modulePullbackMapOfEta η hη).mapHomologicalComplex
          (ComplexShape.down ℕ)).app
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj s)).f n ≫
        ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
          Fσ).hom.app s).f n
    simp [AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso]
    rw [Category.comp_id]
  have hm : mπ = ((modulePullbackMapOfEta η hη).mapHomologicalComplex
        (ComplexShape.down ℕ)).app Lc ≫ mσ := by
    show (Eπ.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map lπ =
      ((modulePullbackMapOfEta η hη).mapHomologicalComplex
        (ComplexShape.down ℕ)).app Lc ≫
        ((Eσ.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map lσ)
    rw [hl, Functor.map_comp, ← Category.assoc, hE, Category.assoc]
  have hn : nπ = ((modulePullbackMapOfEta η hη).mapHomologicalComplex
        (ComplexShape.up ℤ)).app (Lc.extend ComplexShape.embeddingDownNat) ≫ nσ := by
    calc nπ = (HomologicalComplex.mapExtendCanonicalIso Fπ Lc
            ComplexShape.embeddingDownNat).hom ≫
          HomologicalComplex.extendMap
            (((modulePullbackMapOfEta η hη).mapHomologicalComplex
              (ComplexShape.down ℕ)).app Lc) ComplexShape.embeddingDownNat ≫
          (ComplexShape.embeddingDownNat.extendFunctor _).map mσ := by
          show (HomologicalComplex.mapExtendCanonicalIso Fπ Lc
              ComplexShape.embeddingDownNat).hom ≫
              (ComplexShape.embeddingDownNat.extendFunctor _).map mπ = _
          rw [hm, Functor.map_comp]
          simp only [ComplexShape.Embedding.extendFunctor_map]
      _ = ((modulePullbackMapOfEta η hη).mapHomologicalComplex
            (ComplexShape.up ℤ)).app (Lc.extend ComplexShape.embeddingDownNat) ≫
          ((HomologicalComplex.mapExtendCanonicalIso Fσ Lc
            ComplexShape.embeddingDownNat).hom ≫
            (ComplexShape.embeddingDownNat.extendFunctor _).map mσ) := by
          conv_rhs => rw [← Category.assoc]
          rw [HomologicalComplex.mapExtendCanonicalIso_natTrans]
          rfl
      _ = ((modulePullbackMapOfEta η hη).mapHomologicalComplex
            (ComplexShape.up ℤ)).app (Lc.extend ComplexShape.embeddingDownNat) ≫ nσ :=
        rfl
  have hfac : Functor.whiskerLeft DerivedCategory.Qh
        (ringedToposTotalLeftPullbackMapOfEta η hη) ≫
        (Gσ.totalLeftDerivedCounit DerivedCategory.Qh W) =
      (Gπ.totalLeftDerivedCounit DerivedCategory.Qh W) ≫
        Functor.whiskerRight
          ((modulePullbackMapOfEta η hη).mapHomotopyCategory (ComplexShape.up ℤ))
          DerivedCategory.Qh :=
    ringedToposTotalLeftPullbackMapOfEta_fac η hη
  have hfacapp := NatTrans.congr_app hfac ((HomotopyCategory.quotient _ _).obj K)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hfacapp
  have hnatΛ := (ringedToposTotalLeftPullbackMapOfEta η hη).naturality
    ((DerivedCategory.quotientCompQhIso _).inv.app K)
  have hhom : (DerivedCategory.quotientCompQhIso _).hom.app
        ((Fπ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Lc.extend ComplexShape.embeddingDownNat)) ≫
        DerivedCategory.Q.map
          (((modulePullbackMapOfEta η hη).mapHomologicalComplex
            (ComplexShape.up ℤ)).app (Lc.extend ComplexShape.embeddingDownNat)) =
      (Functor.whiskerRight
          ((modulePullbackMapOfEta η hη).mapHomotopyCategory (ComplexShape.up ℤ))
          DerivedCategory.Qh).app ((HomotopyCategory.quotient _ _).obj K) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          ((Fσ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (Lc.extend ComplexShape.embeddingDownNat)) := by
    have hnat := (DerivedCategory.quotientCompQhIso _).hom.naturality
      (((modulePullbackMapOfEta η hη).mapHomologicalComplex
        (ComplexShape.up ℤ)).app (Lc.extend ComplexShape.embeddingDownNat))
    rw [← hnat]
    congr 1
  have hmapπ := ringedToposCotangentMap_def F.structureMap Fm.structureMap π
    (RingedToposMorphism.squareBaseRingMap F Fm κ π eπ).1
    (RingedToposMorphism.squareBaseRingMap F Fm κ π eπ).2
  have hmapσ := ringedToposCotangentMap_def F.structureMap Fm.structureMap σ aσ commσ
  calc ringedToposCotangentBaseChange F Fm κ π eπ
      = (ringedToposTotalLeftPullback B Bm π).map
            ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
          (Gπ.totalLeftDerivedCounit DerivedCategory.Qh W).app
            ((HomotopyCategory.quotient _ _).obj K) ≫
          (DerivedCategory.quotientCompQhIso _).hom.app
            ((Fπ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (Lc.extend ComplexShape.embeddingDownNat)) ≫
          DerivedCategory.Q.map nπ := by
        erw [ringedToposCotangentBaseChange_def, hmapπ]
        rfl
    _ = (ringedToposTotalLeftPullback B Bm π).map
            ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
          (Gπ.totalLeftDerivedCounit DerivedCategory.Qh W).app
            ((HomotopyCategory.quotient _ _).obj K) ≫
          (DerivedCategory.quotientCompQhIso _).hom.app
            ((Fπ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (Lc.extend ComplexShape.embeddingDownNat)) ≫
          DerivedCategory.Q.map
            (((modulePullbackMapOfEta η hη).mapHomologicalComplex
                (ComplexShape.up ℤ)).app (Lc.extend ComplexShape.embeddingDownNat) ≫
              nσ) := by
        rw [hn]
    _ = (ringedToposTotalLeftPullback B Bm π).map
            ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
          (Gπ.totalLeftDerivedCounit DerivedCategory.Qh W).app
            ((HomotopyCategory.quotient _ _).obj K) ≫
          (Functor.whiskerRight
              ((modulePullbackMapOfEta η hη).mapHomotopyCategory (ComplexShape.up ℤ))
              DerivedCategory.Qh).app ((HomotopyCategory.quotient _ _).obj K) ≫
          (DerivedCategory.quotientCompQhIso _).hom.app
            ((Fσ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (Lc.extend ComplexShape.embeddingDownNat)) ≫
          DerivedCategory.Q.map nσ := by
        rw [Functor.map_comp, reassoc_of% hhom]
    _ = (ringedToposTotalLeftPullbackMapOfEta η hη).app (DerivedCategory.Q.obj K) ≫
          ((ringedToposTotalLeftPullback B Bm σ).map
              ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
            (Gσ.totalLeftDerivedCounit DerivedCategory.Qh W).app
              ((HomotopyCategory.quotient _ _).obj K) ≫
            (DerivedCategory.quotientCompQhIso _).hom.app
              ((Fσ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                (Lc.extend ComplexShape.embeddingDownNat)) ≫
            DerivedCategory.Q.map nσ) := by
        simp only [← reassoc_of% hfacapp, reassoc_of% hnatΛ]
    _ = (ringedToposTotalLeftPullbackMapOfEta η hη).app
            (ringedToposCotangentComplex F) ≫
          ringedToposCotangentMap F.structureMap Fm.structureMap σ aσ commσ := by
        erw [← hmapσ]
        rfl

end HodgeAtoms.Stack
