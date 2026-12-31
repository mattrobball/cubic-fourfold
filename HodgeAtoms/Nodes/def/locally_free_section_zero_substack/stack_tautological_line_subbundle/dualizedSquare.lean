module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso.api
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation3 (prettyPrint := false) "δ[" A ", " B "] " f:max =>
  (ObjectProperty.homMk ((MonoidalClosed.pre
      (InducedCategory.Hom.hom (show A ⟶ B from f))).app (𝟙_ _)) :
    FiniteLocallyFreeSheaf.dual B ⟶ FiniteLocallyFreeSheaf.dual A)

/-- A braided monoidal functor intertwines the double-dual map with the comparison of duals,
stated for objects only equal to the images. -/
theorem doubleDual_square {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] [MonoidalClosed C]
    [MonoidalClosed D] (F : C ⥤ D) [F.Braided] (Y : C) (W W' : D) (hW : W = F.obj Y)
    (hW' : W' = F.obj ((ihom Y).obj (𝟙_ C)))
    (p : W' ⟶ (ihom W).obj (𝟙_ D))
    (hp : p = eqToHom hW' ≫ (F.ihomComparison Y).app (𝟙_ C) ≫
      (ihom (F.obj Y)).map (Functor.OplaxMonoidal.η F) ≫
        eqToHom (congrArg (fun M => (ihom M).obj (𝟙_ D)) hW.symm))
    {Z : D} (hZ' : F.obj ((ihom ((ihom Y).obj (𝟙_ C))).obj (𝟙_ C)) = Z)
    (hT : (ihom (F.obj ((ihom Y).obj (𝟙_ C)))).obj (𝟙_ D) = (ihom W').obj (𝟙_ D)) :
    (eqToHom hW ≫ F.map (TauCeti.doubleDualMap Y) ≫ eqToHom hZ') ≫
      (eqToHom hZ'.symm ≫ (F.ihomComparison ((ihom Y).obj (𝟙_ C))).app (𝟙_ C) ≫
        (ihom (F.obj ((ihom Y).obj (𝟙_ C)))).map (Functor.OplaxMonoidal.η F) ≫ eqToHom hT) =
    TauCeti.doubleDualMap W ≫ (MonoidalClosed.pre p).app (𝟙_ D) := by
  subst hW hW'
  subst hp
  have key := F.map_doubleDualMap_comp_ihomComparison_app Y
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc, eqToHom_trans_assoc]
  exact key

/-- Pullback of modules intertwines the double-dual identification with the pullback-dual
comparison. -/
theorem pullback_evalIso_pullbackDualIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : FiniteLocallyFreeSheaf Y) :
    (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.evalIso V).hom ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso f V.dual).hom =
    (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback f).obj V)).hom ≫
      δ[((FiniteLocallyFreeSheaf.pullback f).obj V.dual),
        (((FiniteLocallyFreeSheaf.pullback f).obj V).dual)]
        (FiniteLocallyFreeSheaf.pullbackDualIso f V).hom := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, FiniteLocallyFreeSheaf.evalIso_hom_hom,
    FiniteLocallyFreeSheaf.evalIso_hom_hom, FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom]
  have hp := FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom f V
  rw [← Scheme.Modules.pullback_η] at hp ⊢
  rw [ObjectProperty.homMk_hom]
  exact doubleDual_square (Scheme.Modules.pullback f) V.obj _ _
    (FiniteLocallyFreeSheaf.pullback_obj_obj f V)
    (FiniteLocallyFreeSheaf.pullback_obj_obj f V.dual) _ hp _ _

/-- The dual functor applied to the opposite of a morphism is the `δ` construction on it. -/
theorem dualFunctor_map_op_eq {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (g : A ⟶ B) :
    FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op B) (Y := Opposite.op A) g.op =
      δ[A, B] g := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.dualFunctor_map_hom]
  rfl

/-- The square of tautological inclusions follows from the dual square of quotients. -/
theorem dualized_square {X Y : Scheme.{u}} (F : Y ⟶ X)
    {L V Ed O : FiniteLocallyFreeSheaf X} {L' V' Ed' O' : FiniteLocallyFreeSheaf Y}
    (iE : L ⟶ V) (iE' : L' ⟶ V') (pE : Ed ≅ V.dual) (pE' : Ed' ≅ V'.dual)
    (Q : Ed ⟶ O) (Q' : Ed' ⟶ O') (lO : L ≅ O.dual) (lO' : L' ≅ O'.dual)
    (dinc : δ[L, V] iE =
      pE.inv ≫ Q ≫ (FiniteLocallyFreeSheaf.evalIso O).hom ≫ δ[L, O.dual] lO.hom)
    (dinc' : δ[L', V'] iE' =
      pE'.inv ≫ Q' ≫ (FiniteLocallyFreeSheaf.evalIso O').hom ≫ δ[L', O'.dual] lO'.hom)
    (c : (FiniteLocallyFreeSheaf.pullback F).obj V ≅ V')
    (ψ : (FiniteLocallyFreeSheaf.pullback F).obj O ≅ O')
    (r : (FiniteLocallyFreeSheaf.pullback F).obj Ed ⟶ Ed')
    (hQ : (FiniteLocallyFreeSheaf.pullback F).map Q ≫ ψ.hom = r ≫ Q')
    (hr : (FiniteLocallyFreeSheaf.pullback F).map pE.hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F V).hom ≫
        δ[V', (FiniteLocallyFreeSheaf.pullback F).obj V] c.inv = r ≫ pE'.hom) :
    ((FiniteLocallyFreeSheaf.pullback F).map lO.hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F O).hom ≫
        δ[O', (FiniteLocallyFreeSheaf.pullback F).obj O] ψ.inv ≫ lO'.inv) ≫ iE' =
      (FiniteLocallyFreeSheaf.pullback F).map iE ≫ c.hom := by
  have dcomp : ∀ {Z : Scheme.{u}} {A B C : FiniteLocallyFreeSheaf Z} (f : A ⟶ B) (g : B ⟶ C),
      δ[A, C] (f ≫ g) = δ[B, C] g ≫ δ[A, B] f := by
    intro Z A B C f g
    apply ObjectProperty.hom_ext
    simp
  have did : ∀ {Z : Scheme.{u}} (A : FiniteLocallyFreeSheaf Z), δ[A, A] (𝟙 A) = 𝟙 A.dual := by
    intro Z A
    apply ObjectProperty.hom_ext
    simp
  have dinv : ∀ {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (i : A ≅ B),
      δ[A, B] i.hom ≫ δ[B, A] i.inv = 𝟙 B.dual := by
    intro Z A B i
    rw [← dcomp, Iso.inv_hom_id, did]
  have nat : ∀ {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (f : A ⟶ B),
      f ≫ (FiniteLocallyFreeSheaf.evalIso B).hom =
        (FiniteLocallyFreeSheaf.evalIso A).hom ≫ δ[B.dual, A.dual] (δ[A, B] f) := by
    intro Z A B f
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.evalIso_hom_hom]
    exact TauCeti.doubleDualMap_naturality f.hom
  have dconv : ∀ {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (f : A ⟶ B),
      FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op B) (Y := Opposite.op A) f.op =
        δ[A, B] f := by
    intro Z A B f
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    rfl
  have dnat : ∀ {A B : FiniteLocallyFreeSheaf X} (f : A ⟶ B),
      (FiniteLocallyFreeSheaf.pullback F).map (δ[A, B] f) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso F A).hom =
        (FiniteLocallyFreeSheaf.pullbackDualIso F B).hom ≫
          δ[(FiniteLocallyFreeSheaf.pullback F).obj A, (FiniteLocallyFreeSheaf.pullback F).obj B]
            ((FiniteLocallyFreeSheaf.pullback F).map f) := by
    intro A B f
    rw [← dconv, ← dconv]
    exact FiniteLocallyFreeSheaf.pullbackDualIso_naturality F f
  have faithful : ∀ {A B : FiniteLocallyFreeSheaf Y} (a b : A ⟶ B),
      δ[A, B] a = δ[A, B] b → a = b := by
    intro A B a b h
    have ha := nat a
    have hb := nat b
    rw [h] at ha
    exact (cancel_mono (FiniteLocallyFreeSheaf.evalIso B).hom).1 (ha.trans hb.symm)
  have dincF : δ[(FiniteLocallyFreeSheaf.pullback F).obj L,
        (FiniteLocallyFreeSheaf.pullback F).obj V]
        ((FiniteLocallyFreeSheaf.pullback F).map iE) =
      (FiniteLocallyFreeSheaf.pullbackDualIso F V).inv ≫
        (FiniteLocallyFreeSheaf.pullback F).map (δ[L, V] iE) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F L).hom := by
    rw [dnat iE, Iso.inv_hom_id_assoc]
  have dlO : δ[(FiniteLocallyFreeSheaf.pullback F).obj L,
        (FiniteLocallyFreeSheaf.pullback F).obj O.dual]
        ((FiniteLocallyFreeSheaf.pullback F).map lO.hom) =
      (FiniteLocallyFreeSheaf.pullbackDualIso F O.dual).inv ≫
        (FiniteLocallyFreeSheaf.pullback F).map (δ[L, O.dual] lO.hom) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F L).hom := by
    rw [dnat lO.hom, Iso.inv_hom_id_assoc]
  have hcoh := pullback_evalIso_pullbackDualIso F O
  have hev : (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback F).obj O)).hom ≫
        δ[(FiniteLocallyFreeSheaf.pullback F).obj O.dual,
          ((FiniteLocallyFreeSheaf.pullback F).obj O).dual]
          (FiniteLocallyFreeSheaf.pullbackDualIso F O).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F O.dual).inv =
      (FiniteLocallyFreeSheaf.pullback F).map (FiniteLocallyFreeSheaf.evalIso O).hom := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    exact hcoh.symm
  have h1 : pE'.inv ≫ Q' ≫ ψ.inv =
      δ[(FiniteLocallyFreeSheaf.pullback F).obj V, V'] c.hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F V).inv ≫
        (FiniteLocallyFreeSheaf.pullback F).map pE.inv ≫
        (FiniteLocallyFreeSheaf.pullback F).map Q := by
    have hcc : δ[V', (FiniteLocallyFreeSheaf.pullback F).obj V] c.inv ≫
        δ[(FiniteLocallyFreeSheaf.pullback F).obj V, V'] c.hom = 𝟙 _ := dinv c.symm
    have hpp : (FiniteLocallyFreeSheaf.pullback F).map pE.hom ≫
        (FiniteLocallyFreeSheaf.pullback F).map pE.inv = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id]
      exact CategoryTheory.Functor.map_id _ _
    have hr' : r = (FiniteLocallyFreeSheaf.pullback F).map pE.hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F V).hom ≫
        δ[V', (FiniteLocallyFreeSheaf.pullback F).obj V] c.inv ≫ pE'.inv := by
      have h := congrArg (fun m => m ≫ pE'.inv) hr
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
      exact h.symm
    have hQ' : (FiniteLocallyFreeSheaf.pullback F).map Q = r ≫ Q' ≫ ψ.inv := by
      have h := congrArg (fun m => m ≫ ψ.inv) hQ
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
      exact h
    rw [hQ', hr']
    simp only [Category.assoc]
    have hcan : δ[(FiniteLocallyFreeSheaf.pullback F).obj V, V'] c.hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F V).inv ≫
        (FiniteLocallyFreeSheaf.pullback F).map pE.inv ≫
        (FiniteLocallyFreeSheaf.pullback F).map pE.hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F V).hom ≫
        δ[V', (FiniteLocallyFreeSheaf.pullback F).obj V] c.inv = 𝟙 _ := by
      have hpp' : (FiniteLocallyFreeSheaf.pullback F).map pE.inv ≫
          (FiniteLocallyFreeSheaf.pullback F).map pE.hom = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id]
        exact CategoryTheory.Functor.map_id _ _
      have hcc' : δ[(FiniteLocallyFreeSheaf.pullback F).obj V, V'] c.hom ≫
          δ[V', (FiniteLocallyFreeSheaf.pullback F).obj V] c.inv = 𝟙 _ := dinv c
      rw [reassoc_of% hpp', Iso.inv_hom_id_assoc, hcc']
    rw [reassoc_of% hcan]
  apply faithful
  rw [dcomp, dcomp, dcomp, dcomp, dcomp, dinc', dincF, dinc, dlO]
  simp only [Functor.map_comp, Category.assoc]
  have hl : δ[L', O'.dual] lO'.hom ≫ δ[O'.dual, L'] lO'.inv = 𝟙 _ := dinv lO'
  rw [reassoc_of% hl, ← reassoc_of% (nat ψ.inv), reassoc_of% hev, reassoc_of% h1]

end HodgeAtoms.Stack
