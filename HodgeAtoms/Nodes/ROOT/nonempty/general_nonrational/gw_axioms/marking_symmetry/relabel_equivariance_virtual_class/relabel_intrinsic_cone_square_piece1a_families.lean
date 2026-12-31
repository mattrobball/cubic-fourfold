module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.marked_map_pull_reindex

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

lemma markedCurveFamilies_hom_ext {T : Scheme.{u}} {n : ℕ}
    {X Y : (markedCurveFamilies.{u} n).obj ⟨op T⟩} {f g : X ⟶ Y}
    (h : f.hom.iso.hom.1.left.hom = g.hom.iso.hom.1.left.hom) : f = g := by
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply MarkedCurveFamily.hom_ext
  exact h

lemma markedCurveFamilies_eqToHom_left_hom {a : LocallyDiscrete Scheme.{u}ᵒᵖ} {n : ℕ}
    {X Y : (markedCurveFamilies.{u} n).obj a} (h : X = Y) :
    (eqToHom h).hom.iso.hom.1.left.hom =
      eqToHom (congrArg (fun Z : (markedCurveFamilies.{u} n).obj a =>
        Z.obj.of.space.left.obj) h) := by
  subst h
  rfl

lemma markedCurveFamilies_id_left_hom {a : LocallyDiscrete Scheme.{u}ᵒᵖ} {n : ℕ}
    (X : (markedCurveFamilies.{u} n).obj a) :
    ((𝟙 X : X ⟶ X)).hom.iso.hom.1.left.hom =
      𝟙 (X.obj.of.space.left.obj) := by
  rw [ObjectProperty.FullSubcategory.id_hom]
  rfl

lemma markedCurveFamilies_comp_left_hom {a : LocallyDiscrete Scheme.{u}ᵒᵖ} {n : ℕ}
    {X Y Z : (markedCurveFamilies.{u} n).obj a} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.iso.hom.1.left.hom =
      f.hom.iso.hom.1.left.hom ≫ g.hom.iso.hom.1.left.hom := by
  rw [ObjectProperty.FullSubcategory.comp_hom, coreCategory_comp_iso,
    Iso.trans_hom, MarkedCurveFamily.comp_left_hom]

lemma pullback_map_conj_eqToHom {C₁ C₂ C₁' C₂' T S : SchemePresheaf.{u}}
    (p₁ : C₁ ⟶ S) (p₂ : C₂ ⟶ S) (p₁' : C₁' ⟶ S) (p₂' : C₂' ⟶ S) (h : T ⟶ S)
    (u : C₁ ⟶ C₂) (u' : C₁' ⟶ C₂')
    (w : u ≫ p₂ = p₁) (w' : u' ≫ p₂' = p₁')
    (h1 : C₁' = C₁) (h2 : C₂' = C₂)
    (hp1 : HEq p₁' p₁) (hp2 : HEq p₂' p₂)
    (hu : u' = eqToHom h1 ≫ u ≫ eqToHom h2.symm) :
    eqToHom (by subst h1; cases hp1; rfl) ≫
      pullback.map p₁ h p₂ h u (𝟙 T) (𝟙 S) (by rw [Category.comp_id, w]) (by simp) ≫
      eqToHom (by subst h2; cases hp2; rfl) =
    pullback.map p₁' h p₂' h u' (𝟙 T) (𝟙 S) (by rw [Category.comp_id, w']) (by simp) := by
  subst h1 h2
  cases hp1
  cases hp2
  subst hu
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

lemma pullback_fst_conj_eqToHom {C₁ C₂ S : SchemePresheaf.{u}}
    (p₁ : C₁ ⟶ S) (p₂ : C₂ ⟶ S) (f : S ⟶ S)
    (hC : C₁ = C₂) (hp : HEq p₁ p₂) :
    eqToHom (by subst hC; cases hp; rfl) ≫ pullback.fst p₂ f =
      pullback.fst p₁ f ≫ eqToHom hC := by
  subst hC
  cases hp
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

lemma pullback_comp_conj_eqToHom {T₀ T₁ T₂ : Scheme.{u}} {n : ℕ}
    (a : T₁ ⟶ T₀) (b : T₂ ⟶ T₁) (F₁ F₂ : MarkedCurveFamily T₀ n)
    (hsp : F₁.space = F₂.space) :
    eqToHom (show (F₁.pullback (b ≫ a)).space.left.obj =
        (F₂.pullback (b ≫ a)).space.left.obj from by
      cases F₁ with | mk s₁ m₁ hm₁ he₁ =>
      cases F₂ with | mk s₂ m₂ hm₂ he₂ =>
      dsimp only at hsp
      subst hsp
      rfl) ≫
      ((MarkedCurveFamily.pullbackCompIso a b n).hom.app F₂).1.left.hom =
    ((MarkedCurveFamily.pullbackCompIso a b n).hom.app F₁).1.left.hom ≫
      eqToHom (show ((F₁.pullback a).pullback b).space.left.obj =
          ((F₂.pullback a).pullback b).space.left.obj from by
        cases F₁ with | mk s₁ m₁ hm₁ he₁ =>
        cases F₂ with | mk s₂ m₂ hm₂ he₂ =>
        dsimp only at hsp
        subst hsp
        rfl) := by
  cases F₁ with | mk s₁ m₁ hm₁ he₁ =>
  cases F₂ with | mk s₂ m₂ hm₂ he₂ =>
  dsimp only at hsp
  subst hsp
  rfl

lemma reindexFibrePullObjEq (n : ℕ) (σ : Equiv.Perm (Fin n))
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (X : (markedCurveFamilies.{u} n).obj a) :
    (MarkedCurveSections.reindexFibreFunctor σ b.as.unop).obj
        (((markedCurveFamilies.{u} n).map f).toFunctor.obj X) =
      ((markedCurveFamilies.{u} n).map f).toFunctor.obj
        ((MarkedCurveSections.reindexFibreFunctor σ a.as.unop).obj X) := by
  rw [MarkedCurveSections.reindexFibreFunctor_obj, MarkedCurveSections.reindexFibreFunctor_obj]
  rfl

/-- On morphisms, the map of `markedCurveFamilies n` along `f` underlying the projection chain
is the pullback map of the underlying algebraic spaces. Naming this once keeps the boundary
crossing within a single declaration's heartbeat budget. -/
lemma markedCurveFamiliesPullbackMapLeftHom (n : ℕ) {a b : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : a ⟶ b) {X Y : (markedCurveFamilies.{u} n).obj a} (φ : X ⟶ Y) :
    (((markedCurveFamilies.{u} n).map f).toFunctor.map φ).hom.iso.hom.1.left.hom =
      pullback.map X.obj.of.space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.as.unop))
        Y.obj.of.space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.as.unop))
        φ.hom.iso.hom.1.left.hom (𝟙 _) (𝟙 _)
        (by
          rw [Category.comp_id]
          exact (congrArg InducedCategory.Hom.hom (Over.w φ.hom.iso.hom.1)).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) := rfl

lemma markedCurveFamiliesReindex_naturality (n : ℕ) (σ : Equiv.Perm (Fin n))
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    {X Y : (markedCurveFamilies.{u} n).obj a} (φ : X ⟶ Y) :
    (MarkedCurveSections.reindexFibreFunctor σ b.as.unop).map
        (((markedCurveFamilies.{u} n).map f).toFunctor.map φ) ≫
      (eqToIso (reindexFibrePullObjEq n σ f Y)).hom =
    (eqToIso (reindexFibrePullObjEq n σ f X)).hom ≫
      ((markedCurveFamilies.{u} n).map f).toFunctor.map
        ((MarkedCurveSections.reindexFibreFunctor σ a.as.unop).map φ) := by
  apply markedCurveFamilies_hom_ext
  simp only [eqToIso.hom]
  conv_lhs =>
    rw [ObjectProperty.FullSubcategory.comp_hom, coreCategory_comp_iso, Iso.trans_hom,
      MarkedCurveFamily.comp_left_hom]
  conv_rhs =>
    rw [ObjectProperty.FullSubcategory.comp_hom, coreCategory_comp_iso, Iso.trans_hom,
      MarkedCurveFamily.comp_left_hom]
  erw [MarkedCurveSections.reindexFibreFunctor_map_left_hom,
    markedCurveFamilies_eqToHom_left_hom, markedCurveFamilies_eqToHom_left_hom]
  have hX := MarkedCurveSections.reindexFibreFunctor_obj σ a.as.unop X
  have hY := MarkedCurveSections.reindexFibreFunctor_obj σ a.as.unop Y
  have hXf := MarkedCurveSections.reindexFibreFunctor_obj σ b.as.unop
    (((markedCurveFamilies.{u} n).map f).toFunctor.obj X)
  have hYf := MarkedCurveSections.reindexFibreFunctor_obj σ b.as.unop
    (((markedCurveFamilies.{u} n).map f).toFunctor.obj Y)
  have hMapR := markedCurveFamiliesPullbackMapLeftHom n f
    ((MarkedCurveSections.reindexFibreFunctor σ a.as.unop).map φ)
  have hMapL := markedCurveFamiliesPullbackMapLeftHom n f φ
  rw [hMapR, hMapL]
  have hStep := pullback_map_conj_eqToHom
    X.obj.of.space.hom.hom Y.obj.of.space.hom.hom
    ((MarkedCurveSections.reindexFibreFunctor σ a.as.unop).obj X).obj.of.space.hom.hom
    ((MarkedCurveSections.reindexFibreFunctor σ a.as.unop).obj Y).obj.of.space.hom.hom
    (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.as.unop))
    φ.hom.iso.hom.1.left.hom
    ((MarkedCurveSections.reindexFibreFunctor σ a.as.unop).map φ).hom.iso.hom.1.left.hom
    (by
      rw [← InducedCategory.comp_hom]
      exact congrArg InducedCategory.Hom.hom (Over.w φ.hom.iso.hom.1))
    (by
      rw [← InducedCategory.comp_hom]
      exact congrArg InducedCategory.Hom.hom
        (Over.w ((MarkedCurveSections.reindexFibreFunctor σ a.as.unop).map φ).hom.iso.hom.1))
    (by rw [hX])
    (by rw [hY])
    (by rw [hX])
    (by rw [hY])
    (MarkedCurveSections.reindexFibreFunctor_map_left_hom σ a.as.unop φ)
  rw [← hStep]
  simp only [Category.assoc, eqToHom_trans]
  have hbc :
      congrArg (fun Z : (markedCurveFamilies.{u} n).obj b => Z.obj.of.space.left.obj) hXf =
        (congrArg (fun Z : (markedCurveFamilies.{u} n).obj b =>
          Z.obj.of.space.left.obj) (reindexFibrePullObjEq n σ f X)).trans
          (congrArg (fun Z : (markedCurveFamilies.{u} n).obj b =>
            Z.obj.of.space.left.obj) ((reindexFibrePullObjEq n σ f X).symm.trans hXf)) :=
    Subsingleton.elim _ _
  have hL_eq :
      eqToHom (congrArg (fun Z : (markedCurveFamilies.{u} n).obj b => Z.obj.of.space.left.obj)
          hXf) =
        eqToHom (congrArg (fun Z : (markedCurveFamilies.{u} n).obj b =>
          Z.obj.of.space.left.obj) (reindexFibrePullObjEq n σ f X)) ≫
          eqToHom (congrArg (fun Z : (markedCurveFamilies.{u} n).obj b =>
            Z.obj.of.space.left.obj) ((reindexFibrePullObjEq n σ f X).symm.trans hXf)) := by
    rw [hbc, eqToHom_trans]
  rw [hL_eq, Category.assoc]


/-- The naturality isomorphism of `markedCurveFamiliesReindex` at an arrow `f`. -/
def markedCurveFamiliesReindexNatIso (n : ℕ) (σ : Equiv.Perm (Fin n))
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) :
    (((markedCurveFamilies.{u} n).map f).toFunctor ⋙
        MarkedCurveSections.reindexFibreFunctor σ b.as.unop) ≅
      (MarkedCurveSections.reindexFibreFunctor σ a.as.unop ⋙
        ((markedCurveFamilies.{u} n).map f).toFunctor) :=
  NatIso.ofComponents
    (fun X => eqToIso (reindexFibrePullObjEq n σ f X))
    (markedCurveFamiliesReindex_naturality n σ f)
end HodgeAtoms.Stack
