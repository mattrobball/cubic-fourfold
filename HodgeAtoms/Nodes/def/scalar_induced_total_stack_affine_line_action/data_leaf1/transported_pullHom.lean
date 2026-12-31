module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom.api

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

open Pseudofunctor.CoGrothendieck Pseudofunctor.LocallyDiscreteOpToCat

private theorem eq_of_comp_cartesianLift {B : Type uc} [Category.{vc} B]
    {F : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v, u}}
    {V W : B} (f : V ⟶ W) (p : F.obj ⟨op W⟩) {E : F.CoGrothendieck}
    {r s : E ⟶ domainCartesianLift p f} (hbase : r.base = s.base)
    (h : r ≫ cartesianLift p f = s ≫ cartesianLift p f) : r = s := by
  let : (forget F).IsHomLift r.base r := IsHomLift.map _ r
  let : (forget F).IsHomLift s.base s := IsHomLift.map _ s
  let : (forget F).IsHomLift r.base s := hbase.symm ▸ (inferInstance :
    (forget F).IsHomLift s.base s)
  let := isStronglyCartesian_homCartesianLift (F := F) p f
  exact Functor.IsStronglyCartesian.ext (forget F) f (cartesianLift p f) r.base h

set_option backward.isDefEq.respectTransparency false in
/-- pullHom compatibility of the transported morphism. -/
@[blueprint "transported_pullHom"]
theorem transportedPullHom {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P) (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    {Y' Y : X.CoGrothendieck} (g : Y' ⟶ Y)
    (q : Y ⟶ (⟨S, x⟩ : X.CoGrothendieck))
    (q' : Y' ⟶ (⟨S, x⟩ : X.CoGrothendieck)) (hq : g ≫ q = q')
    {i₁ i₂ : R.arrows.category}
    (f₁ : Y ⟶ domainCartesianLift x i₁.obj.hom) (f₂ : Y ⟶ domainCartesianLift x i₂.obj.hom)
    (hf₁ : f₁ ≫ cartesianLift x i₁.obj.hom = q) (hf₂ : f₂ ≫ cartesianLift x i₂.obj.hom = q)
    (gf₁ : Y' ⟶ domainCartesianLift x i₁.obj.hom) (gf₂ : Y' ⟶ domainCartesianLift x i₂.obj.hom)
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (transportedHom X P R D x e Y q i₁ i₂ f₁ f₂ hf₁ hf₂) g gf₁ gf₂ hgf₁ hgf₂ =
      transportedHom X P R D x e Y' q' i₁ i₂ gf₁ gf₂ (by simp [← hgf₁, Category.assoc, hf₁, hq]) (by simp [← hgf₂, Category.assoc, hf₂, hq]) := by
  subst q' gf₁ gf₂
  have hb₁ : f₁.base ≫ i₁.obj.hom = q.base := congrArg Hom.base hf₁
  have hb₂ : f₂.base ≫ i₂.obj.hom = q.base := congrArg Hom.base hf₂
  have hb₁' : (g.base ≫ f₁.base) ≫ i₁.obj.hom = g.base ≫ q.base := by
    rw [Category.assoc, hb₁]
  have hb₂' : (g.base ≫ f₂.base) ≫ i₂.obj.hom = g.base ≫ q.base := by
    rw [Category.assoc, hb₂]
  let δ := D.hom q.base f₁.base f₂.base hb₁ hb₂
  let δ' := D.hom (g.base ≫ q.base) (g.base ≫ f₁.base) (g.base ≫ f₂.base) hb₁' hb₂'
  have hD : pullHom δ g.base (g.base ≫ f₁.base) (g.base ≫ f₂.base) rfl rfl = δ' :=
    D.pullHom_hom g.base q.base (g.base ≫ q.base) rfl f₁.base f₂.base hb₁ hb₂ _ _ rfl rfl
  let A₁ : (totalStack P).CoGrothendieck := ⟨i₁.obj.left, D.obj i₁⟩
  let A₂ : (totalStack P).CoGrothendieck := ⟨i₂.obj.left, D.obj i₂⟩
  let B₁ := domainCartesianLift (F := totalStack P) (D.obj i₁) f₁.base
  let B₁' := domainCartesianLift (F := totalStack P) (D.obj i₁) (g.base ≫ f₁.base)
  let l : B₁ ⟶ A₁ := cartesianLift (D.obj i₁) f₁.base
  let l' : B₁' ⟶ A₁ := cartesianLift (D.obj i₁) (g.base ≫ f₁.base)
  let d : B₁ ⟶ A₂ := ⟨f₂.base, δ⟩
  let d' : B₁' ⟶ A₂ := ⟨g.base ≫ f₂.base, δ'⟩
  let k : B₁' ⟶ B₁ := ⟨g.base, ((totalStack P).mapComp' f₁.base.op.toLoc
    g.base.op.toLoc (g.base ≫ f₁.base).op.toLoc rfl).hom.toNatTrans.app (D.obj i₁)⟩
  have hk₁ : k ≫ l = l' := by
    have h := mk_pullHom (𝟙 (((totalStack P).map f₁.base.op.toLoc).toFunctor.obj
      (D.obj i₁))) g.base (g.base ≫ f₁.base) (g.base ≫ f₁.base) rfl rfl
    rw [pullHom_id'] at h
    exact h.symm
  have hk₂ : k ≫ d = d' := by
    have h := mk_pullHom δ g.base (g.base ≫ f₁.base) (g.base ≫ f₂.base) rfl rfl
    rw [hD] at h
    exact h.symm
  have h₁' : (g ≫ f₁) ≫ cartesianLift x i₁.obj.hom = g ≫ q := by
    rw [Category.assoc, hf₁]
  have h₂' : (g ≫ f₂) ≫ cartesianLift x i₂.obj.hom = g ≫ q := by
    rw [Category.assoc, hf₂]
  obtain ⟨r, hrbase, hr₁, hr₂⟩ :=
    transportedHom_comparison_factor X P R D x e q f₁ f₂ hf₁ hf₂
  obtain ⟨r', hrbase', hr₁', hr₂'⟩ :=
    transportedHom_comparison_factor X P R D x e (g ≫ q) (g ≫ f₁) (g ≫ f₂) h₁' h₂'
  let K := totalStackComparison P
  let p₁ := transportedObj X P R D x e i₁
  let p₂ := transportedObj X P R D x e i₂
  let E := domainCartesianLift (F := P) p₁ f₁
  let E' := domainCartesianLift (F := P) p₁ (g ≫ f₁)
  let s : E' ⟶ E := ⟨g, (P.mapComp' f₁.op.toLoc g.op.toLoc (g ≫ f₁).op.toLoc
    rfl).hom.toNatTrans.app p₁⟩
  let z := transportedHom X P R D x e Y q i₁ i₂ f₁ f₂ hf₁ hf₂
  let z' := transportedHom X P R D x e Y' (g ≫ q) i₁ i₂ (g ≫ f₁) (g ≫ f₂) h₁' h₂'
  let m₁ := (ι X i₁.obj.left).map (e.hom.hom i₁)
  let m₂ := (ι X i₂.obj.left).map (e.hom.hom i₂)
  let M₁ := cartesianLift (F := P) (D.obj i₁).fiber m₁
  let M₂ := cartesianLift (F := P) (D.obj i₂).fiber m₂
  let L₁ := cartesianLift (F := P) p₁ f₁
  let L₁' := cartesianLift (F := P) p₁ (g ≫ f₁)
  let L₂ : E ⟶ ⟨domainCartesianLift x i₂.obj.hom, p₂⟩ := ⟨f₂, z⟩
  let L₂' : E' ⟶ ⟨domainCartesianLift x i₂.obj.hom, p₂⟩ := ⟨g ≫ f₂, z'⟩
  let L₂pull : E' ⟶ ⟨domainCartesianLift x i₂.obj.hom, p₂⟩ :=
    ⟨g ≫ f₂, pullHom z g (g ≫ f₁) (g ≫ f₂) rfl rfl⟩
  change r ≫ K.map l = L₁ ≫ M₁ at hr₁
  change r' ≫ K.map l' = L₁' ≫ M₁ at hr₁'
  change r ≫ K.map d = L₂ ≫ M₂ at hr₂
  change r' ≫ K.map d' = L₂' ≫ M₂ at hr₂'
  have hs₁ : s ≫ L₁ = L₁' := by
    have h := mk_pullHom (𝟙 ((P.map f₁.op.toLoc).toFunctor.obj p₁))
      g (g ≫ f₁) (g ≫ f₁) rfl rfl
    rw [pullHom_id'] at h
    exact h.symm
  have hs₂ : s ≫ L₂ = L₂pull :=
    (mk_pullHom z g (g ≫ f₁) (g ≫ f₂) rfl rfl).symm
  have hKl : K.map k ≫ K.map l = K.map l' := by rw [← K.map_comp, hk₁]
  have hKd : K.map k ≫ K.map d = K.map d' := by rw [← K.map_comp, hk₂]
  have hsrl : (s ≫ r) ≫ K.map l = (r' ≫ K.map k) ≫ K.map l := calc
    (s ≫ r) ≫ K.map l = (s ≫ L₁) ≫ M₁ := by simp only [Category.assoc, hr₁]
    _ = L₁' ≫ M₁ := by rw [hs₁]
    _ = (r' ≫ K.map k) ≫ K.map l := by simp only [Category.assoc, hKl, hr₁']
  let c := cartesianLift (F := X) (D.obj i₁).base f₁.base
  have hlP : K.map l = cartesianLift (F := P) (D.obj i₁).fiber c := by
    rw [totalStackComparison_factor]
    change (coGrothendieckPrecomp (ι X Y.base) P).map (𝟙 _) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hkb : (K.map k).base.base = g.base := by
    have h := CategoryTheory.Functor.congr_hom (totalStackComparison_over P) k
    change (K.map k).base =
      𝟙 _ ≫ (Pseudofunctor.CoGrothendieck.map (totalStackProj P)).map k ≫ 𝟙 _ at h
    simp only [Category.id_comp, Category.comp_id] at h
    exact congrArg Hom.base h
  have hb : (s ≫ r).base.base = (r' ≫ K.map k).base.base := by
    change g.base ≫ r.base.base = r'.base.base ≫ (K.map k).base.base
    rw [hrbase, hrbase', hkb, Category.comp_id, Category.id_comp]
  rw [hlP] at hsrl
  have hbase : (s ≫ r).base = (r' ≫ K.map k).base :=
    eq_of_comp_cartesianLift f₁.base (D.obj i₁).base hb (congrArg Hom.base hsrl)
  have hsr : s ≫ r = r' ≫ K.map k :=
    eq_of_comp_cartesianLift c (D.obj i₁).fiber hbase hsrl
  have hL₂ : L₂pull ≫ M₂ = L₂' ≫ M₂ := calc
    L₂pull ≫ M₂ = (s ≫ L₂) ≫ M₂ := by rw [hs₂]
    _ = (s ≫ r) ≫ K.map d := by simp only [Category.assoc, hr₂]
    _ = (r' ≫ K.map k) ≫ K.map d := by rw [hsr]
    _ = L₂' ≫ M₂ := by simp only [Category.assoc, hKd, hr₂']
  have h : L₂pull = L₂' := eq_of_comp_cartesianLift m₂ (D.obj i₂).fiber
    (r := L₂pull) (s := L₂') rfl hL₂
  change L₂pull.fiber = L₂'.fiber
  exact (Hom.congr h).trans (Category.comp_id _)

end HodgeAtoms.Stack
