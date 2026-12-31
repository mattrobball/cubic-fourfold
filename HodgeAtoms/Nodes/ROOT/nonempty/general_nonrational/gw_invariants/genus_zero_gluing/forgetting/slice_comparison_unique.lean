module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.summand_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The identity strong transformation of a slice pseudofunctor is coherently compared with the
identity strong transformation of the slice extension, at arbitrary universe levels. -/
theorem IsCoherentSliceComparison.idAll
    {C : Type u₁} [Category.{v₁} C] {B : C}
    {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1}} :
    IsCoherentSliceComparison (rfl : sliceExtension F = sliceExtension F) rfl (𝟙 F)
      (𝟙 (sliceExtension F)) := by
  refine ⟨fun R g => Iso.refl _, fun R R' f g x => ?_⟩
  simp only [Iso.refl_hom,
    CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct_id_naturality_inv,
    Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Cat.Hom₂.comp_app]
  erw [CategoryTheory.Functor.map_id]
  have hobj : (inclFibre (F := F) R' (f ≫ g)).obj ((F.map (Over.homMk f rfl).op.toLoc).toFunctor.obj x) =
      ((sliceExtension F).map f.op.toLoc).toFunctor.obj ((inclFibre (F := F) R g).obj x) :=
    (pullObj_mk (F := F) (w₁ := g) (f₁ := (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)) x).trans rfl
  cases hobj
  erw [CategoryTheory.Functor.map_id]
  simp
  exact CategoryTheory.Functor.map_id (inclFibre (F := F) R' (f ≫ g))
    ((F.map (Over.homMk f rfl).op.toLoc).toFunctor.obj x)

set_option backward.isDefEq.respectTransparency false in
lemma iso_of_isCoherentSliceComparison_nat
    {C : Type u₁} [Category.{v₁} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {fSlice gSlice : F ⟶ G} (α : fSlice ≅ gSlice)
    {fLeft gLeft : sliceExtension F ⟶ sliceExtension G}
    (cf : ∀ (R : C) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (fLeft.app ⟨op R⟩).toFunctor ≅
        (fSlice.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (cg : ∀ (R : C) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (gLeft.app ⟨op R⟩).toFunctor ≅
        (gSlice.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hcf : ∀ (R R' : C) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cf R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((fSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map
          (((fSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x) =
      ((fLeft.naturality f.op.toLoc).inv.toNatTrans).app ((inclFibre (F := F) R g).obj x) ≫
        (fLeft.app ⟨op R'⟩).toFunctor.map
          (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (cf R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    (hcg : ∀ (R R' : C) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cg R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((gSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map
          (((gSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x) =
      ((gLeft.naturality f.op.toLoc).inv.toNatTrans).app ((inclFibre (F := F) R g).obj x) ≫
        (gLeft.app ⟨op R'⟩).toFunctor.map
          (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (cg R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    (R R' : C) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    let compMk (T : C) (h : T ⟶ S) :
        inclFibre (F := F) T h ⋙ (fLeft.app ⟨op T⟩).toFunctor ≅
          inclFibre (F := F) T h ⋙ (gLeft.app ⟨op T⟩).toFunctor :=
      cf T h ≪≫
        Functor.isoWhiskerRight
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op (Over.mk h)⟩)) _ ≪≫
        (cg T h).symm
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    (compMk R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x) ≫
        (gLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) =
      (fLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        ((sliceExtension G).map f.op.toLoc).toFunctor.map ((compMk R g).hom.app x) := by
  intro compMk fOver
  have hpullG : ∀ {y₁ y₂ : G.obj ⟨op (Over.mk g)⟩} (v : y₁ ⟶ y₂),
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((inclFibre (F := G) R g).map v) =
        (inclFibre (F := G) R' (f ≫ g)).map ((G.map fOver.op.toLoc).toFunctor.map v) := by
    intro y₁ y₂ v
    have h := isoP_hom_inducedPull_inclMap (F := G) fOver v
    rw [isoP_homMk_hom (F := G) f y₁, isoP_homMk_hom (F := G) f y₂] at h
    exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))
  have hcf' : ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cf R g).hom.app x) ≫
      (inclFibre (F := G) R' (f ≫ g)).map ((fSlice.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
    (fLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
      (cf R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x) := by
    have h := hcf R R' f g x
    dsimp only [eqToIso.hom, eqToHom_refl] at h
    erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  have hcg' : ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cg R g).hom.app x) ≫
      (inclFibre (F := G) R' (f ≫ g)).map ((gSlice.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
    (gLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
      (cg R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x) := by
    have h := hcg R R' f g x
    dsimp only [eqToIso.hom, eqToHom_refl] at h
    erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  have hαInv :
      (G.map fOver.op.toLoc).toFunctor.map ((α.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x) ≫
        (gSlice.naturality fOver.op.toLoc).inv.toNatTrans.app x =
      (fSlice.naturality fOver.op.toLoc).inv.toNatTrans.app x ≫
        (α.hom.as.app ⟨op (Over.mk (f ≫ g))⟩).toNatTrans.app
          ((F.map fOver.op.toLoc).toFunctor.obj x) := by
    have h1 :
        (fSlice.naturality fOver.op.toLoc).inv ≫
          (F.map fOver.op.toLoc ◁ α.hom.as.app ⟨op (Over.mk (f ≫ g))⟩) ≫
          (gSlice.naturality fOver.op.toLoc).hom =
        α.hom.as.app ⟨op (Over.mk g)⟩ ▷ G.map fOver.op.toLoc := by
      rw [α.hom.as.naturality, Iso.inv_hom_id_assoc]
    have h2 :
        (α.hom.as.app ⟨op (Over.mk g)⟩ ▷ G.map fOver.op.toLoc) ≫
          (gSlice.naturality fOver.op.toLoc).inv =
        (fSlice.naturality fOver.op.toLoc).inv ≫
          (F.map fOver.op.toLoc ◁ α.hom.as.app ⟨op (Over.mk (f ≫ g))⟩) := by
      rw [← h1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h3 := congrArg (fun τ => τ.toNatTrans.app x) h2
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] using h3
  have hcgInv :
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cg R g).inv.app x) ≫
        (gLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) =
      (inclFibre (F := G) R' (f ≫ g)).map ((gSlice.naturality fOver.op.toLoc).inv.toNatTrans.app x) ≫
        (cg R' (f ≫ g)).inv.app ((F.map fOver.op.toLoc).toFunctor.obj x) := by
    have h1 := congrArg
      (fun k => ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cg R g).inv.app x) ≫ k ≫
        (cg R' (f ≫ g)).inv.app ((F.map fOver.op.toLoc).toFunctor.obj x))
      hcg'
    simp only [Category.assoc, Iso.hom_inv_id_app] at h1
    erw [Category.comp_id] at h1
    rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp] at h1
    exact h1.symm
  have hcomp_apply : ∀ (T : C) (h : T ⟶ S) (z : F.obj ⟨op (Over.mk h)⟩),
      (compMk T h).hom.app z =
        (cf T h).hom.app z ≫
          (inclFibre (F := G) T h).map ((α.hom.as.app ⟨op (Over.mk h)⟩).toNatTrans.app z) ≫
          (cg T h).inv.app z := fun T h z => by
    simp only [compMk, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hInvGoal :
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((compMk R g).hom.app x) ≫
        (gLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) =
      (fLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        (compMk R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x) := by
    rw [hcomp_apply R g x, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc, hcgInv, hpullG,
      ← CategoryTheory.Functor.map_comp_assoc, hαInv,
      CategoryTheory.Functor.map_comp_assoc, ← Category.assoc, hcf',
      hcomp_apply R' (f ≫ g), Category.assoc]
  have hnatF : (fLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
      (fLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) = 𝟙 _ :=
    congrArg (fun τ => τ.toNatTrans.app ((inclFibre (F := F) R g).obj x))
      (fLeft.naturality f.op.toLoc).hom_inv_id
  have hnatG : (gLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
      (gLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) = 𝟙 _ :=
    congrArg (fun τ => τ.toNatTrans.app ((inclFibre (F := F) R g).obj x))
      (gLeft.naturality f.op.toLoc).inv_hom_id
  calc
    (compMk R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x) ≫
        (gLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x)
        = ((fLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
          (fLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x)) ≫
          (compMk R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x) ≫
          (gLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) := by
      exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) hnatF.symm)
    _ = (fLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
          ((fLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
          (compMk R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x)) ≫
          (gLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) := by
      rw [Category.assoc, Category.assoc]
    _ = (fLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
          (((sliceExtension G).map f.op.toLoc).toFunctor.map ((compMk R g).hom.app x) ≫
          (gLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x)) ≫
          (gLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) := by
      rw [← hInvGoal]
    _ = _ := by
      rw [Category.assoc, hnatG]
      exact congrArg (_ ≫ ·) (Category.comp_id _)


lemma iso_of_isCoherentSliceComparison
    {C : Type u₁} [Category.{v₁} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {S₁ S₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    (h₁ : S₁ = sliceExtension F) (h₂ : S₂ = sliceExtension G)
    {fSlice gSlice : F ⟶ G} (α : fSlice ≅ gSlice)
    {fLeft gLeft : S₁ ⟶ S₂}
    (hf : IsCoherentSliceComparison h₁ h₂ fSlice fLeft)
    (hg : IsCoherentSliceComparison h₁ h₂ gSlice gLeft) :
    Nonempty (fLeft ≅ gLeft) := by
  subst h₁; subst h₂
  dsimp only [IsCoherentSliceComparison] at hf hg
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cg, hcg⟩ := hg
  let compMk (R : C) (g : R ⟶ S) :
      inclFibre (F := F) R g ⋙ (fLeft.app ⟨op R⟩).toFunctor ≅
        inclFibre (F := F) R g ⋙ (gLeft.app ⟨op R⟩).toFunctor :=
    cf R g ≪≫
      Functor.isoWhiskerRight
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op (Over.mk g)⟩)) _ ≪≫
      (cg R g).symm
  let appObjIso (R : C) (a : (sliceExtension F).obj ⟨op R⟩) :
      (fLeft.app ⟨op R⟩).toFunctor.obj a ≅ (gLeft.app ⟨op R⟩).toFunctor.obj a :=
    (fLeft.app ⟨op R⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta a).symm) ≪≫
      (compMk R (SliceExtension.g a)).app ((SliceExtension.base_eq a).symm ▸ a.1.fiber) ≪≫
      (gLeft.app ⟨op R⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta a))
  have appObjIso_mk (R : C) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
      (appObjIso R ((inclFibre (F := F) R g).obj x)).hom = ((compMk R g).hom).app x := by
    let y : (sliceExtension F).obj ⟨op R⟩ := (inclFibre (F := F) R g).obj x
    change (fLeft.app ⟨op R⟩).toFunctor.map (𝟙 y) ≫ ((compMk R g).hom).app x ≫
      (gLeft.app ⟨op R⟩).toFunctor.map (𝟙 y) = _
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  let cmpIso (R : C) : (fLeft.app ⟨op R⟩).toFunctor ≅ (gLeft.app ⟨op R⟩).toFunctor :=
    NatIso.ofComponents (appObjIso R) (fun {x y} φ => by
      clear hcf hcg
      match x, y, φ with
      | ⟨⟨⟨_, _, g₁⟩, x⟩, rfl⟩, ⟨⟨⟨_, _, g₂⟩, y⟩, rfl⟩, φ =>
        have hgEq : g₁ = g₂ := by
          have hfac : φ.1.base.left = 𝟙 R := by
            have h := @IsHomLift.fac _ _ _ _ (totalProj F) _ _ _ _ (𝟙 R) φ.1 φ.2
            dsimp only [eqToHom_refl] at h
            erw [Category.id_comp, Category.comp_id] at h
            exact h.symm
          have hw : φ.1.base.left ≫ g₂ = g₁ := φ.1.base.w
          exact (hw.symm.trans (congrArg (· ≫ g₂) hfac)).trans (Category.id_comp g₂)
        subst hgEq
        change (fLeft.app ⟨op R⟩).toFunctor.map φ ≫ (appObjIso R ((inclFibre (F := F) R g₁).obj y)).hom =
          (appObjIso R ((inclFibre (F := F) R g₁).obj x)).hom ≫ (gLeft.app ⟨op R⟩).toFunctor.map φ
        rw [appObjIso_mk, appObjIso_mk]
        obtain ⟨u, rfl⟩ := (inclFibre (F := F) R g₁).map_surjective φ
        exact (compMk R g₁).hom.naturality u)
  have hCmpNat : ∀ (c : ∀ T : C, (fLeft.app ⟨op T⟩).toFunctor ≅ (gLeft.app ⟨op T⟩).toFunctor)
      (hc : ∀ (T : C) (h : T ⟶ S) (z : F.obj ⟨op (Over.mk h)⟩),
        (c T).hom.app ((inclFibre (F := F) T h).obj z) = (compMk T h).hom.app z)
      (R R' : C) (f : R' ⟶ R),
      ((sliceExtension F).map f.op.toLoc ◁ (Cat.Hom.isoMk (c R')).hom) ≫
          (gLeft.naturality f.op.toLoc).hom =
        (fLeft.naturality f.op.toLoc).hom ≫
          ((Cat.Hom.isoMk (c R)).hom ▷ (sliceExtension G).map f.op.toLoc) := by
    intro c hc R R' f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext p
    match p with
    | ⟨⟨⟨_, _, g⟩, x⟩, rfl⟩ =>
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      have hnat := iso_of_isCoherentSliceComparison_nat α cf cg hcf hcg R R' f g x
      have h1 : (c R').hom.app (((sliceExtension F).map f.op.toLoc).toFunctor.obj
          ((inclFibre (F := F) R g).obj x)) =
          (compMk R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x) :=
        hc R' (f ≫ g) _
      have h2 := hc R g x
      change (c R').hom.app (((sliceExtension F).map f.op.toLoc).toFunctor.obj
          ((inclFibre (F := F) R g).obj x)) ≫
          (gLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) =
        (fLeft.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
          ((sliceExtension G).map f.op.toLoc).toFunctor.map
            ((c R).hom.app ((inclFibre (F := F) R g).obj x))
      rw [h1, h2]
      exact hnat
  exact ⟨Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk (cmpIso a.as.unop))
    (fun {a b} u => match a, b, u with
      | ⟨⟨R⟩⟩, ⟨⟨R'⟩⟩, ⟨⟨f⟩⟩ => hCmpNat cmpIso appObjIso_mk R R' f)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The induced transformation `sliceExtensionMap α` is coherently compared with `α`. -/
theorem sliceMap_isCoherentSliceComparison
    {C : Type u₁} [Category.{v₁} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (α : F ⟶ G) :
    IsCoherentSliceComparison rfl rfl α (sliceExtensionMap α) := by
  refine ⟨fun R g => eqToIso (sliceMap_inclFibre_eq α R g), fun R R' f g x => ?_⟩
  dsimp only []
  have h := (summandStrictBaseChange_iff.mp
    (sliceMap_summandStrictBaseChange α (sliceMap_inclFibre_eq α))) R' R f g x
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, Iso.symm_inv,
    CategoryTheory.eqToIso.inv, CategoryTheory.eqToIso.hom,
    Functor.mapIso_inv, Category.assoc] at h'
  simp only [Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h'
  simp only [CategoryTheory.eqToIso.hom,
    CategoryTheory.eqToHom_app, CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_refl,
    CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.id_comp, ← h', ← Category.assoc,
    CategoryTheory.eqToHom_trans]
  cat_disch

end HodgeAtoms.Stack
