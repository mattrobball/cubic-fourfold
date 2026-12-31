module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import Mathlib.CategoryTheory.Sites.Point.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_equalizer_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import Mathlib.CategoryTheory.Filtered.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- Any two parallel chart-lift morphisms admit a common refinement equalizing them: a
chart-lift `w` and a morphism from their common target to `w` such that both composites
with that morphism agree. -/
@[blueprint "relative_cotangent_stalk_chart_lift_equalization"]
theorem chartLiftEqualization (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ∀ {k c : ChartLift hS f hf a p} (s s' : k ⟶ c), ∃ w : ChartLift hS f hf a p,
      ∃ t : c ⟶ w, s ≫ t = s' ≫ t := by
  intro k c s s'
  have hcompg : ∀ {k₁ k₂ k₃ : ChartLift hS f hf a p} (h₁ : k₁ ⟶ k₂) (h₂ : k₂ ⟶ k₃),
      (h₁ ≫ h₂).g = h₂.g ≫ h₁.g := fun _ _ => rfl
  have hcompete : ∀ {k₁ k₂ k₃ : ChartLift hS f hf a p} (h₁ : k₁ ⟶ k₂) (h₂ : k₂ ⟶ k₃),
      (h₁ ≫ h₂).etale = h₂.etale ≫ h₁.etale := fun _ _ => rfl
  obtain ⟨c₁, t₁, hobj, htmap⟩ := chartLiftFunctor_exists_map_eq hS f hf a c
    (IsFiltered.coeq ((chartLiftFunctor hS f hf a p).map s) ((chartLiftFunctor hS f hf a p).map s'))
    (IsFiltered.coeqHom ((chartLiftFunctor hS f hf a p).map s) ((chartLiftFunctor hS f hf a p).map s'))
  have hb : (chartLiftFunctor hS f hf a p).map s ≫
        IsFiltered.coeqHom ((chartLiftFunctor hS f hf a p).map s) ((chartLiftFunctor hS f hf a p).map s') =
      (chartLiftFunctor hS f hf a p).map s' ≫
        IsFiltered.coeqHom ((chartLiftFunctor hS f hf a p).map s) ((chartLiftFunctor hS f hf a p).map s') :=
    IsFiltered.coeq_condition _ _
  have hF : (chartLiftFunctor hS f hf a p).map (s ≫ t₁) =
      (chartLiftFunctor hS f hf a p).map (s' ≫ t₁) := by
    apply (cancel_mono (eqToHom hobj)).mp
    calc (chartLiftFunctor hS f hf a p).map (s ≫ t₁) ≫ eqToHom hobj
        = (chartLiftFunctor hS f hf a p).map s ≫
            IsFiltered.coeqHom ((chartLiftFunctor hS f hf a p).map s) ((chartLiftFunctor hS f hf a p).map s') := by
          rw [Functor.map_comp, Category.assoc, htmap]
      _ = (chartLiftFunctor hS f hf a p).map s' ≫
            IsFiltered.coeqHom ((chartLiftFunctor hS f hf a p).map s) ((chartLiftFunctor hS f hf a p).map s') := hb
      _ = (chartLiftFunctor hS f hf a p).map (s' ≫ t₁) ≫ eqToHom hobj := by
          rw [Functor.map_comp, Category.assoc, htmap]
  have hg : (s ≫ t₁).g = (s' ≫ t₁).g := chartLiftFunctor_map hS f hf a hF
  have hpushL : ∀ (h : k ⟶ c₁)
      (hw : c₁.lift.liftedMap.hom ≫ h.etale.φ.hom =
        ((SimplicialSpaceEtaleSite.source).map h.g).hom ≫ k.lift.liftedMap.hom)
      (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (pt : (ofAlgSpace c₁.U.obj.left).toSchPseudofunctor.obj ⟨T⟩),
      ((c₁.lift.comparison ≪≫
          Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom c₁.lift.liftedMap.hom) h.etale.iso ≪≫
          (Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso
            (show (HodgeAtoms.Stack.ofPresheafHom c₁.lift.liftedMap.hom ≫
                  HodgeAtoms.Stack.ofPresheafHom h.etale.φ.hom) ≅
                (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h.g).hom ≫
                  HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom) from
              CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw)
            (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app ⟨T⟩).toNatTrans.app pt =
        (c₁.lift.comparison.hom.as.app ⟨T⟩).toNatTrans.app pt ≫
          (h.etale.iso.hom.as.app ⟨T⟩).toNatTrans.app
            (((HodgeAtoms.Stack.ofPresheafHom c₁.lift.liftedMap.hom).app ⟨T⟩).toFunctor.obj pt) ≫
          ((CategoryTheory.Iso.hom (Bicategory.whiskerRightIso
              (show (HodgeAtoms.Stack.ofPresheafHom c₁.lift.liftedMap.hom ≫
                    HodgeAtoms.Stack.ofPresheafHom h.etale.φ.hom) ≅
                  (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h.g).hom ≫
                    HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom) from
                CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw)
              (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))).as.app ⟨T⟩).toNatTrans.app pt := by
    intro h hw T pt
    dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.whiskerRight_app, Cat.associator_inv_app]
    simp only [eqToHom_refl]
    erw [Category.id_comp]
    rfl
  have hpushR : ∀ (h : k ⟶ c₁) (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (pt : (ofAlgSpace c₁.U.obj.left).toSchPseudofunctor.obj ⟨T⟩),
      ((relativeCechEtaleAugmentationNaturality hS f hf a h.g ≪≫
          Bicategory.whiskerLeftIso
            (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h.g).hom)
            k.lift.comparison ≪≫
          (Bicategory.associator _ _ _).symm).hom.as.app ⟨T⟩).toNatTrans.app pt =
        ((relativeCechEtaleAugmentationNaturality hS f hf a h.g).hom.as.app ⟨T⟩).toNatTrans.app pt ≫
          (k.lift.comparison.hom.as.app ⟨T⟩).toNatTrans.app
            (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h.g).hom).app ⟨T⟩).toFunctor.obj pt) := by
    intro h T pt
    dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.associator_inv_app]
    simp only [eqToHom_refl]
    erw [Category.comp_id]
    rfl
  have hwR : ∀ (h : k ⟶ c₁)
      (hw : c₁.lift.liftedMap.hom ≫ h.etale.φ.hom =
        ((SimplicialSpaceEtaleSite.source).map h.g).hom ≫ k.lift.liftedMap.hom)
      (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (pt : (ofAlgSpace c₁.U.obj.left).toSchPseudofunctor.obj ⟨T⟩),
      ((Bicategory.whiskerRightIso
          (show (HodgeAtoms.Stack.ofPresheafHom c₁.lift.liftedMap.hom ≫
                HodgeAtoms.Stack.ofPresheafHom h.etale.φ.hom) ≅
              (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map h.g).hom ≫
                HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom) from
            CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw)
          (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app ⟨T⟩).toNatTrans.app pt =
        (k.V.v.app ⟨T⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw).hom.as.app ⟨T⟩).toNatTrans.app pt) := by
    intro h hw T pt
    dsimp only [Bicategory.whiskerRightIso_hom]
    erw [Cat.whiskerRight_app]
  have hαhom : ∀ {V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (e : V' ⟶ k.V)
      (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : V'.V.obj.obj T),
      (e.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = (e.α T x).hom := by
    intro V' e T x
    exact (congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom e.iso ⟨T⟩)).symm
  have hαinv : ∀ {V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (e : V' ⟶ k.V)
      (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : V'.V.obj.obj T),
      (e.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = (e.α T x).inv := by
    intro V' e T x
    exact (congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_inv e.iso ⟨T⟩)).symm
  have hαcomp : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : c₁.V.V.obj.obj T),
      (((s≫t₁).etale.iso.symm ≪≫ (s'≫t₁).etale.iso).hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk x)) =
        ((s≫t₁).etale.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          ((s'≫t₁).etale.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
    intro T x
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    erw [Cat.Hom₂.comp_app]
  have hhomMk_comp : ∀ {T : AlgebraicGeometry.Scheme.{u}ᵒᵖ} {a b c : k.V.V.obj.obj T}
      (e : a = b) (e' : b = c),
      Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T)
          (M := ULift.up (Discrete.mk a)) (N := ULift.up (Discrete.mk b)) e ≫
        Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T)
          (M := ULift.up (Discrete.mk b)) (N := ULift.up (Discrete.mk c)) e' =
        Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T)
          (M := ULift.up (Discrete.mk a)) (N := ULift.up (Discrete.mk c)) (e.trans e') := by
    intro T a b c e e'
    show eqToHom _ ≫ eqToHom _ = eqToHom _
    exact eqToHom_trans _ _
  -- Locus condition for `c₁.lift.liftedMap`, from the two `hComparison` equations.
  have hlocus_m : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (y : c₁.U.obj.left.obj.obj T),
      ∃ hh : (s≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y) =
          (s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y),
        (((s≫t₁).etale.iso.symm ≪≫ (s'≫t₁).etale.iso).hom.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk (c₁.lift.liftedMap.hom.app T y))) =
          (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk hh) := by
    intro T y
    have hw₁ : c₁.lift.liftedMap.hom ≫ (s≫t₁).etale.φ.hom =
        ((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom ≫ k.lift.liftedMap.hom :=
      congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj c₁.U ⟶ k.V.V => φ.hom) (s≫t₁).hSquare.symm
    have hw₂ : c₁.lift.liftedMap.hom ≫ (s'≫t₁).etale.φ.hom =
        ((SimplicialSpaceEtaleSite.source).map (s'≫t₁).g).hom ≫ k.lift.liftedMap.hom :=
      congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj c₁.U ⟶ k.V.V => φ.hom) (s'≫t₁).hSquare.symm
    have eq₁ : (s≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y) =
        k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y) :=
      congrArg (fun ψ => ψ.app T y) hw₁
    have eq₂ : (s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y) =
        k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s'≫t₁).g).hom.app T y) :=
      congrArg (fun ψ => ψ.app T y) hw₂
    have hP : k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y) =
        k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s'≫t₁).g).hom.app T y) :=
      congrArg (fun gg => k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map gg).hom.app T y)) hg
    have hc₁ := congrArg (fun iso => (iso.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) (s≫t₁).hComparison
    rw [hpushL (s≫t₁) hw₁ T ⟨⟨y⟩⟩, hpushR (s≫t₁) T ⟨⟨y⟩⟩, hwR (s≫t₁) hw₁ T ⟨⟨y⟩⟩] at hc₁
    have hc₂ := congrArg (fun iso => (iso.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) (s'≫t₁).hComparison
    rw [hpushL (s'≫t₁) hw₂ T ⟨⟨y⟩⟩, hpushR (s'≫t₁) T ⟨⟨y⟩⟩, hwR (s'≫t₁) hw₂ T ⟨⟨y⟩⟩] at hc₂
    have hcompIso₁ : ((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw₁).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ =
        Pseudofunctor.ofPresheaf.homMk eq₁ := Subsingleton.elim _ _
    have hcompIso₂ : ((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw₂).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ =
        Pseudofunctor.ofPresheaf.homMk eq₂ := Subsingleton.elim _ _
    rw [hcompIso₁] at hc₁
    rw [hcompIso₂] at hc₂
    have hRgen : ∀ {g₁ g₂ : c₁.U ⟶ k.U} (hgg : g₁ = g₂),
        (((relativeCechEtaleAugmentationNaturality hS f hf a g₁).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ ≫
          (k.lift.comparison.hom.as.app ⟨T⟩).toNatTrans.app
            (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map g₁).hom).app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩)) =
        ((((relativeCechEtaleAugmentationNaturality hS f hf a g₂).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ ≫
          (k.lift.comparison.hom.as.app ⟨T⟩).toNatTrans.app
            (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map g₂).hom).app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩)) ≫
          (k.V.v.app ⟨T⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T)
              (M := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map g₂).hom.app T y))))
              (N := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map g₁).hom.app T y))))
              (congrArg (fun gg => k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map gg).hom.app T y)) hgg).symm)) := by
      intro g₁ g₂ hgg
      subst hgg
      have hm : ∀ {a : k.V.V.obj.obj T} (e : a = a), (k.V.v.app ⟨T⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T)
            (M := ULift.up (Discrete.mk a)) (N := ULift.up (Discrete.mk a)) e) = 𝟙 _ := by
        intro a ea
        have he : (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T)
            (M := ULift.up (Discrete.mk a)) (N := ULift.up (Discrete.mk a)) ea) = 𝟙 _ := by
          change eqToHom _ = 𝟙 _
          exact eqToHom_refl _ _
        rw [he]
        exact CategoryTheory.Functor.map_id _ _
      exact (Category.comp_id _).symm.trans (congrArg _ (hm _).symm)
    have hR := hRgen hg
    have hC : ((c₁.lift.comparison.inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) ≫
        ((c₁.lift.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) = 𝟙 _ := by
      have hcc := congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) c₁.lift.comparison.inv_hom_id
      dsimp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app] at hcc
      exact hcc
    have hQ2 : (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (N := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s'≫t₁).g).hom.app T y)))) eq₂) ≫
          (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s'≫t₁).g).hom.app T y)))) (N := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) hP.symm) =
        (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (N := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) (eq₂.trans hP.symm)) :=
      (CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _ (hhomMk_comp eq₂ hP.symm))
    have hstep : ((c₁.lift.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) ≫
          (((s≫t₁).etale.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (c₁.lift.liftedMap.hom.app T y))) ≫
            (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (N := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) eq₁)) =
        ((c₁.lift.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) ≫
          (((s'≫t₁).etale.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (c₁.lift.liftedMap.hom.app T y))) ≫
            (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (N := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) (eq₂.trans hP.symm))) := by
      refine hc₁.trans (hR.trans ((congrArg (· ≫ _) hc₂.symm).trans ?_))
      erw [Category.assoc, Category.assoc]
      exact congrArg (fun m => ((c₁.lift.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) ≫
        (((s'≫t₁).etale.iso.hom.as.app ⟨T⟩).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom c₁.lift.liftedMap.hom).app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩) ≫ m)) hQ2
    have hE : ((s≫t₁).etale.α T (c₁.lift.liftedMap.hom.app T y)).hom ≫
          (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (N := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) eq₁) =
        ((s'≫t₁).etale.α T (c₁.lift.liftedMap.hom.app T y)).hom ≫
          (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (N := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) (eq₂.trans hP.symm)) := by
      have hcancel := congrArg (fun m => ((c₁.lift.comparison.inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩) ≫ m) hstep
      simp only [← Category.assoc, hC, Category.id_comp] at hcancel
      rw [← hαhom, ← hαhom]
      exact hcancel
    have hvcomp : ∀ {a b : k.V.V.obj.obj T} (e : a = b),
        (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk a)) (N := ULift.up (Discrete.mk b)) e) ≫
          (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk b)) (N := ULift.up (Discrete.mk a)) e.symm) = 𝟙 _ := by
      intro a b e
      exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
        ((congrArg _ (hhomMk_comp e e.symm)).trans
          ((congrArg _ (by
            change eqToHom _ = 𝟙 _
            exact eqToHom_refl _ _)).trans (CategoryTheory.Functor.map_id _ _)))
    refine ⟨eq₁.trans (hP.trans eq₂.symm), ?_⟩
    rw [hαcomp, hαinv, hαhom]
    calc ((s≫t₁).etale.α T (c₁.lift.liftedMap.hom.app T y)).inv ≫
          ((s'≫t₁).etale.α T (c₁.lift.liftedMap.hom.app T y)).hom
        = (((s≫t₁).etale.α T (c₁.lift.liftedMap.hom.app T y)).inv ≫
            (((s'≫t₁).etale.α T (c₁.lift.liftedMap.hom.app T y)).hom ≫
              (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (N := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) (eq₂.trans hP.symm)))) ≫
            (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) (N := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (eq₂.trans hP.symm).symm) :=
          ((Category.assoc _ _ _).trans (congrArg _
            ((Category.assoc _ _ _).trans ((congrArg _ (hvcomp (eq₂.trans hP.symm))).trans
              (Category.comp_id _))))).symm
      _ = (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (N := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) eq₁) ≫
            (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) (N := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (eq₂.trans hP.symm).symm) := by
          rw [← hE]
          exact congrArg (fun m => m ≫ (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk (k.lift.liftedMap.hom.app T (((SimplicialSpaceEtaleSite.source).map (s≫t₁).g).hom.app T y)))) (N := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (eq₂.trans hP.symm).symm))
            (((s≫t₁).etale.α T (c₁.lift.liftedMap.hom.app T y)).inv_hom_id_assoc _)
      _ = (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (N := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (c₁.lift.liftedMap.hom.app T y)))) (eq₁.trans (hP.trans eq₂.symm))) :=
          (CategoryTheory.Functor.map_comp _ _ _).symm.trans
            (congrArg _ (hhomMk_comp eq₁ (eq₂.trans hP.symm).symm))
  obtain ⟨Z, i, hi_etale, hi_point, hi_univ⟩ := chartEqualizerLocus k.V (s≫t₁).etale.φ (s'≫t₁).etale.φ
    ((s≫t₁).etale.iso.symm ≪≫ (s'≫t₁).etale.iso)
  obtain ⟨l, hl, -⟩ := hi_univ c₁.lift.liftedMap hlocus_m
  have hφ12 : i ≫ (s≫t₁).etale.φ = i ≫ (s'≫t₁).etale.φ := by
    apply ObjectProperty.hom_ext
    ext T z
    obtain ⟨hhz, -⟩ := hi_point T z
    exact hhz
  let Vw : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    { V := Z
      v := (HodgeAtoms.Stack.ofPresheafHom i.hom).vcomp c₁.V.v
      isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff i).mp hi_etale) c₁.V.isEtale }
  let et2 : Vw ⟶ c₁.V := (⟨i, Iso.refl _⟩ : EtaleSiteHom Vw c₁.V)
  have sqw : (SimplicialSpaceEtaleSite.source).map (𝟙 c₁.U) ≫ c₁.lift.liftedMap = l ≫ et2.φ := by
    rw [CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans hl.symm
  let baseIso := relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 c₁.U) ≪≫
    Bicategory.whiskerLeftIso
      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 c₁.U)).hom)
      c₁.lift.comparison ≪≫ (Bicategory.associator _ _ _).symm
  let transport := Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom l.hom) et2.iso ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso
      (show (HodgeAtoms.Stack.ofPresheafHom l.hom ≫
            HodgeAtoms.Stack.ofPresheafHom et2.φ.hom) ≅
          (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 c₁.U)).hom ≫
            HodgeAtoms.Stack.ofPresheafHom c₁.lift.liftedMap.hom) from
        CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
          (show l.hom ≫ et2.φ.hom = ((SimplicialSpaceEtaleSite.source).map (𝟙 c₁.U)).hom ≫
              c₁.lift.liftedMap.hom from
            congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj c₁.U ⟶ c₁.V.V => φ.hom) sqw.symm))
      (c₁.V.v : (ofAlgSpace c₁.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  let w : ChartLift hS f hf a p :=
    ⟨c₁.U, c₁.x, Vw, ⟨l, baseIso ≪≫ transport.symm⟩⟩
  let c2 : chartLiftCommaObj hS f hf a p w ⟶ chartLiftCommaObj hS f hf a p c₁ :=
    { left := ⟨𝟙 c₁.U, by show p.fiber.map (𝟙 c₁.U) c₁.x = c₁.x; simp⟩, right := et2, w := sqw }
  let t2 : c₁ ⟶ w :=
    (⟨⟨c2.op⟩, (Iso.trans_assoc baseIso transport.symm transport).trans
      ((congrArg (Iso.trans baseIso) (Iso.symm_self_id transport)).trans
        (Iso.trans_refl baseIso))⟩ : chartLiftHom hS f hf a c₁ w)
  have ht2g : t2.g = 𝟙 c₁.U := rfl
  have ht2et : t2.etale = et2 := rfl
  refine ⟨w, t₁ ≫ t2, ?_⟩
  apply chartLiftHom_ext hS f hf a
  · show (s ≫ (t₁ ≫ t2)).g = (s' ≫ (t₁ ≫ t2)).g
    rw [hcompg s (t₁ ≫ t2), hcompg s' (t₁ ≫ t2), hcompg t₁ t2, ht2g, Category.id_comp]
    rw [hcompg s t₁, hcompg s' t₁] at hg
    exact hg
  · show (s ≫ (t₁ ≫ t2)).etale = (s' ≫ (t₁ ≫ t2)).etale
    rw [← Category.assoc s t₁ t2, ← Category.assoc s' t₁ t2, hcompete (s ≫ t₁) t2, hcompete (s' ≫ t₁) t2]
    apply EtaleSiteHom.ext_α
    · rw [EtaleSiteHom.comp_φ, EtaleSiteHom.comp_φ]
      exact hφ12
    · intro T z
      have hαhom_gen : ∀ {V' W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (e : V' ⟶ W)
          (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : V'.V.obj.obj T),
          (e.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = (e.α T x).hom := by
        intro V' W e T x
        exact (congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
          (Pseudofunctor.StrongTrans.isoApp_hom e.iso ⟨T⟩)).symm
      have hαet2 : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (z : Z.obj.obj T), (et2.α T z).hom = 𝟙 _ := by
        intro T z
        rw [← hαhom_gen et2 T z]
        rfl
      have hαcomp1 : ((t2.etale ≫ (s≫t₁).etale).α T z).hom =
          ((s≫t₁).etale.α T (i.hom.app T z)).hom := by
        show ((et2 ≫ (s≫t₁).etale).α T z).hom = ((s≫t₁).etale.α T (i.hom.app T z)).hom
        rw [etaleSiteHom_α_comp, Iso.trans_hom, hαet2]
        exact Category.id_comp _
      have hαcomp2 : ((t2.etale ≫ (s'≫t₁).etale).α T z).hom =
          ((s'≫t₁).etale.α T (i.hom.app T z)).hom := by
        show ((et2 ≫ (s'≫t₁).etale).α T z).hom = ((s'≫t₁).etale.α T (i.hom.app T z)).hom
        rw [etaleSiteHom_α_comp, Iso.trans_hom, hαet2]
        exact Category.id_comp _
      rw [hαcomp1, hαcomp2]
      obtain ⟨hhz, hαeqz⟩ := hi_point T z
      have heq : ((s≫t₁).etale.α T (i.hom.app T z)).hom ≫
            (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s≫t₁).etale.φ.hom.app T (i.hom.app T z)))) (N := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (i.hom.app T z)))) hhz) =
          ((s'≫t₁).etale.α T (i.hom.app T z)).hom := by
        have hαi : ((s≫t₁).etale.α T (i.hom.app T z)).inv ≫
              ((s'≫t₁).etale.α T (i.hom.app T z)).hom =
            (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk ((s≫t₁).etale.φ.hom.app T (i.hom.app T z)))) (N := ULift.up (Discrete.mk ((s'≫t₁).etale.φ.hom.app T (i.hom.app T z)))) hhz) := by
          exact ((congrArg (fun m => m ≫ ((s'≫t₁).etale.α T (i.hom.app T z)).hom)
              (hαinv (s≫t₁).etale T (i.hom.app T z)).symm).trans
            (congrArg (fun m => ((s≫t₁).etale.iso.inv.as.app ⟨T⟩).toNatTrans.app
                (ULift.up (Discrete.mk (i.hom.app T z))) ≫ m)
              (hαhom (s'≫t₁).etale T (i.hom.app T z)).symm)).trans
            ((hαcomp T (i.hom.app T z)).symm.trans hαeqz)
        exact (congrArg _ hαi).symm.trans (((s≫t₁).etale.α T (i.hom.app T z)).hom_inv_id_assoc _)
      have aux : ∀ {y₁ y₂ : k.V.V.obj.obj T} (E : y₁ = y₂)
          {B : (X.toSchPseudofunctor.obj ⟨T⟩ : Type (u + 1))}
          (f : B ⟶ (k.V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y₁)))
          (g : B ⟶ (k.V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y₂))),
          f ≫ (k.V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T) (M := ULift.up (Discrete.mk y₁)) (N := ULift.up (Discrete.mk y₂)) E) = g → HEq f g := by
        intro y₁ y₂ E B f g hf
        subst E
        subst hf
        refine heq_of_eq ?_
        have hm1 : (k.V.v.app ⟨T⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T)
              (M := ULift.up (Discrete.mk y₁)) (N := ULift.up (Discrete.mk y₁)) (Eq.refl y₁)) = 𝟙 _ := by
          have he : (Pseudofunctor.ofPresheaf.homMk.{u + 1} (P := k.V.V.obj) (X := T)
              (M := ULift.up (Discrete.mk y₁)) (N := ULift.up (Discrete.mk y₁)) (Eq.refl y₁)) = 𝟙 _ := by
            change eqToHom _ = 𝟙 _
            exact eqToHom_refl _ _
          rw [he]
          exact CategoryTheory.Functor.map_id _ _
        rw [hm1, Category.comp_id]
      exact aux hhz _ _ heq

end HodgeAtoms.Stack
