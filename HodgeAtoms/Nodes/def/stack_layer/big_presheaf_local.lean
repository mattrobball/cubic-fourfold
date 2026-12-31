module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import HodgeAtoms.Nodes.«def».stack_layer.module_restriction_composite
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.FullyFaithful
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FpqcEffectiveUnconditional
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.CanonicalSchemeTransition
import StacksFrontier.AlgebraicGeometry.FormalGeometry.DerivedCompletionRinged.SheafifiedCechAugmentation
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.Over

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Stacks.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

variable {T : Scheme.{u}} (M : PresheafOfModules.{u} T.bigRingCatSheaf.obj)

/-- Composite restriction along `Over.map` is restriction along the composite. -/
private def bigOverMapIso {X Y : Scheme.{u}} (g : Y ⟶ X) (f : X ⟶ T) (q : Y ⟶ T)
    (h : g ≫ f = q) : Over.map q ≅ Over.map g ⋙ Over.map f :=
  NatIso.ofComponents (fun W => Over.isoMk (Iso.refl W.left) (by simp [h]))

/-- Restricting a module on the big site twice is restricting it along the composite. -/
private def bigRestrictCompIso {X Y : Scheme.{u}} (g : Y ⟶ X) (f : X ⟶ T) (q : Y ⟶ T)
    (h : g ≫ f = q) :
    (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback g).hom).obj
        ((PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M) ≅
      (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback q).hom).obj M :=
  modulePushforwardCompIso (bigOverMapIso g f q h)
    (Scheme.bigRingCatSheafPullback f).hom (Scheme.bigRingCatSheafPullback g).hom
    (Scheme.bigRingCatSheafPullback q).hom
    (fun W r => by
      rw [Scheme.bigRingCatSheafPullback_hom_app, Scheme.bigRingCatSheafPullback_hom_app,
        Scheme.bigRingCatSheafPullback_hom_app]
      change (Scheme.Hom.appTop (𝟙 W.unop.left)).hom r = r
      rw [Scheme.Hom.id_appTop]
      rfl)
    (fun W r => by
      rw [Scheme.bigRingCatSheafPullback_hom_app, Scheme.bigRingCatSheafPullback_hom_app,
        Scheme.bigRingCatSheafPullback_hom_app]
      change (Scheme.Hom.appTop (𝟙 W.unop.left)).hom r = r
      rw [Scheme.Hom.id_appTop]
      rfl) M

private lemma bigRestrictCompIso_hom_app {X Y : Scheme.{u}} (g : Y ⟶ X) (f : X ⟶ T)
    (q : Y ⟶ T) (h : g ≫ f = q) (W : Over Y) (x : M.obj (op ((Over.map f).obj ((Over.map g).obj W)))) :
    (bigRestrictCompIso M g f q h).hom.app (op W) x =
      M.presheaf.map ((bigOverMapIso g f q h).hom.app W).op x :=
  modulePushforwardCompIso_hom_app_apply _ _ _ _ _ _ M _ _

/-- The value of a local chart of `M` on a section over a scheme `V` over `T` which factors
through the chart. -/
private def bigChartValue {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    {V : Scheme.{u}} (g : V ⟶ X) (w : V ⟶ T) (h : g ≫ f = w)
    (x : Γ((Scheme.Modules.pullback g).obj L, ⊤)) : M.obj (op (Over.mk w)) :=
  M.presheaf.map (Over.homMk (𝟙 V) (by simp [h]) : Over.mk w ⟶ (Over.map f).obj (Over.mk g)).op
    (e.inv.app (op (Over.mk g)) x)

private lemma bigChartValue_congr {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    {V : Scheme.{u}} {g g' : V ⟶ X} (hg : g = g') (w : V ⟶ T) (h : g ≫ f = w)
    (h' : g' ≫ f = w) (x : Γ((Scheme.Modules.pullback g).obj L, ⊤)) :
    bigChartValue M f e g w h x =
      bigChartValue M f e g' w h' (((Scheme.Modules.pullbackCongr hg).hom.app L).app ⊤ x) := by
  subst hg
  rfl

private lemma bigChartValue_smul {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    {V : Scheme.{u}} (g : V ⟶ X) (w : V ⟶ T) (h : g ≫ f = w) (r : Γ(V, ⊤))
    (x : Γ((Scheme.Modules.pullback g).obj L, ⊤)) :
    bigChartValue M f e g w h (r • x) =
      (show T.bigRingCatSheaf.obj.obj (op (Over.mk w)) from r) • bigChartValue M f e g w h x := by
  have h₀ : (Scheme.bigRingCatSheafPullback f).hom.app (op (Over.mk g)) r = r := by
    rw [Scheme.bigRingCatSheafPullback_hom_app]
    rfl
  have h₁ : e.inv.app (op (Over.mk g)) (r • x : Γ((Scheme.Modules.pullback g).obj L, ⊤)) =
      (show T.bigRingCatSheaf.obj.obj (op ((Over.map f).obj (Over.mk g))) from r) •
        (show M.obj (op ((Over.map f).obj (Over.mk g))) from e.inv.app (op (Over.mk g)) x) := by
    refine ((e.inv.app (op (Over.mk g))).hom.map_smul r x).trans ?_
    exact congrArg (fun s : T.bigRingCatSheaf.obj.obj (op ((Over.map f).obj (Over.mk g))) =>
      s • (show M.obj (op ((Over.map f).obj (Over.mk g))) from e.inv.app (op (Over.mk g)) x)) h₀
  refine (congrArg (fun t => M.presheaf.map (Over.homMk (𝟙 V) (by simp [h]) :
    Over.mk w ⟶ (Over.map f).obj (Over.mk g)).op t) h₁).trans ?_
  refine (M.map_smul _ _ _).trans ?_
  refine congrArg (fun s : T.bigRingCatSheaf.obj.obj (op (Over.mk w)) =>
    s • bigChartValue M f e g w h x) ?_
  change (Scheme.Hom.appTop (𝟙 V)).hom r = r
  rw [Scheme.Hom.id_appTop]
  rfl

private lemma bigChartValue_map {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    {V : Scheme.{u}} (g : V ⟶ X) (w w' : V ⟶ T) (hw : w' = w) (h : g ≫ f = w)
    (x : Γ((Scheme.Modules.pullback g).obj L, ⊤)) :
    M.presheaf.map (Over.homMk (𝟙 V) (by simp [hw]) : Over.mk w' ⟶ Over.mk w).op
        (bigChartValue M f e g w h x) =
      bigChartValue M f e g w' (h.trans hw.symm) x := by
  subst hw
  change M.presheaf.map (𝟙 (Over.mk w')).op _ = _
  rw [op_id, M.presheaf.map_id]
  rfl

private lemma modules_app_of_comp_eq {X : Scheme.{u}} {A B C D E : X.Modules} (α : A ⟶ B)
    (β : B ⟶ C) (γ : A ⟶ D) (δ : D ⟶ E) (ε : E ⟶ C) (h : α ≫ β = γ ≫ δ ≫ ε) (s : Γ(A, ⊤)) :
    β.app ⊤ (α.app ⊤ s) = ε.app ⊤ (δ.app ⊤ (γ.app ⊤ s)) :=
  congrArg (fun φ : A ⟶ C => Scheme.Modules.Hom.app φ ⊤ s) h

private lemma pullbackId_inv_pullbackComp_hom_apply {V X : Scheme.{u}} (g : V ⟶ X)
    (L : X.Modules) (h : 𝟙 V ≫ g = g) (y : Γ((Scheme.Modules.pullback g).obj L, ⊤)) :
    ((Scheme.Modules.pullbackCongr h).hom.app L).app ⊤
      (((Scheme.Modules.pullbackComp (𝟙 V) g).hom.app L).app ⊤
        (((Scheme.Modules.pullbackId V).inv.app ((Scheme.Modules.pullback g).obj L)).app ⊤ y)) =
      y := by
  have key : (Scheme.Modules.pullbackId V).inv.app ((Scheme.Modules.pullback g).obj L) ≫
      (Scheme.Modules.pullbackComp (𝟙 V) g).hom.app L ≫
        (Scheme.Modules.pullbackCongr h).hom.app L = 𝟙 _ := by
    have h1 := Scheme.Modules.pseudofunctor_right_unitality_app g L
    rw [← cancel_epi ((Scheme.Modules.pullbackId V).hom.app ((Scheme.Modules.pullback g).obj L)),
      Iso.hom_inv_id_app_assoc, Category.comp_id,
      ← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 V) g).inv.app L),
      Iso.inv_hom_id_app_assoc]
    refine Eq.trans ?_ h1.symm
    simp [Scheme.Modules.pullbackCongr, eqToHom_app]
  exact congrArg (fun φ : (Scheme.Modules.pullback g).obj L ⟶ (Scheme.Modules.pullback g).obj L =>
    Scheme.Modules.Hom.app φ ⊤ y) key

private lemma pullbackComp_assoc_apply {W Y' Y X : Scheme.{u}} (w : W ⟶ Y') (a : Y' ⟶ Y)
    (b : Y ⟶ X) (L : X.Modules) (h : w ≫ a ≫ b = (w ≫ a) ≫ b)
    (s : Γ((Scheme.Modules.pullback w).obj ((Scheme.Modules.pullback (a ≫ b)).obj L), ⊤)) :
    ((Scheme.Modules.pullbackCongr h).hom.app L).app ⊤
        (((Scheme.Modules.pullbackComp w (a ≫ b)).hom.app L).app ⊤ s) =
      ((Scheme.Modules.pullbackComp (w ≫ a) b).hom.app L).app ⊤
        (((Scheme.Modules.pullbackComp w a).hom.app ((Scheme.Modules.pullback b).obj L)).app ⊤
          ((((Scheme.Modules.pullback w).map
            ((Scheme.Modules.pullbackComp a b).inv.app L))).app ⊤ s)) := by
  have key : (Scheme.Modules.pullbackComp w (a ≫ b)).hom.app L ≫
        (Scheme.Modules.pullbackCongr h).hom.app L =
      (Scheme.Modules.pullback w).map ((Scheme.Modules.pullbackComp a b).inv.app L) ≫
        (Scheme.Modules.pullbackComp w a).hom.app ((Scheme.Modules.pullback b).obj L) ≫
          (Scheme.Modules.pullbackComp (w ≫ a) b).hom.app L := by
    have h1 := Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
      w a b (k := w ≫ a) rfl L
    rw [← cancel_mono ((Scheme.Modules.pullbackComp (w ≫ a) b).inv.app L)]
    simp only [Category.assoc, Iso.hom_inv_id_app]
    refine h1.trans ?_
    simp [Scheme.Modules.pullbackCongr]
  exact modules_app_of_comp_eq _ _ _ _ _ key s

/-- The chart of `M` over `X`, pulled back along `g : Y ⟶ X`. -/
private def bigChartIso {X Y : Scheme.{u}} (f : X ⟶ T) (g : Y ⟶ X) (q : Y ⟶ T)
    (h : g ≫ f = q) {L : X.Modules}
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf) :
    ((Scheme.Modules.pullback g).obj L).bigPresheaf ≅
      (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback q).hom).obj M :=
  (Scheme.Modules.bigPresheafPullbackIso g L).symm ≪≫
    (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback g).hom).mapIso e.symm ≪≫
      bigRestrictCompIso M g f q h

private lemma bigChartIso_hom_app {X Y : Scheme.{u}} (f : X ⟶ T) (g : Y ⟶ X) (q : Y ⟶ T)
    (h : g ≫ f = q) {L : X.Modules}
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    (W : Over Y) (s : Γ((Scheme.Modules.pullback W.hom).obj
      ((Scheme.Modules.pullback g).obj L), ⊤)) :
    (bigChartIso M f g q h e).hom.app (op W) s =
      bigChartValue M f e (W.hom ≫ g) (W.hom ≫ q) (by simp [h])
        (((Scheme.Modules.pullbackComp W.hom g).hom.app L).app ⊤ s) := by
  change (bigRestrictCompIso M g f q h).hom.app (op W) (e.inv.app (op ((Over.map g).obj W))
    ((Scheme.Modules.bigPresheafPullbackIso g L).inv.app (op W) s)) = _
  rw [Scheme.Modules.bigPresheafPullbackIso_inv_app_apply]
  exact bigRestrictCompIso_hom_app M g f q h W _

/-- Charts are compatible with further pullback. -/
private lemma bigChartIso_comp {X Y Y' : Scheme.{u}} (f : X ⟶ T) (b : Y ⟶ X) (a : Y' ⟶ Y)
    (q : Y ⟶ T) (q' : Y' ⟶ T) (h : b ≫ f = q) (h' : a ≫ q = q') {L : X.Modules}
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf) :
    bigChartIso M f (a ≫ b) q' (by simp [h, h']) e =
      (Scheme.bigPresheafFunctor Y').mapIso ((Scheme.Modules.pullbackComp a b).symm.app L) ≪≫
        (Scheme.Modules.bigPresheafPullbackIso a ((Scheme.Modules.pullback b).obj L)).symm ≪≫
        (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback a).hom).mapIso
          (bigChartIso M f b q h e) ≪≫
        bigRestrictCompIso M a q q' h' := by
  apply Iso.ext
  apply PresheafOfModules.hom_ext
  intro W
  ext s
  let W' : Over Y' := W.unop
  let s₁ := (((Scheme.Modules.pullback W'.hom).map
    ((Scheme.Modules.pullbackComp a b).inv.app L))).app ⊤ s
  let s₂ := ((Scheme.Modules.pullbackComp W'.hom a).hom.app
    ((Scheme.Modules.pullback b).obj L)).app ⊤ s₁
  have h₁ : ((Scheme.bigPresheafFunctor Y').map
      ((Scheme.Modules.pullbackComp a b).inv.app L)).app (op W') s = s₁ :=
    Scheme.bigPresheafFunctor_map_app_apply _ _ _
  have h₂ : (Scheme.Modules.bigPresheafPullbackIso a ((Scheme.Modules.pullback b).obj L)).inv.app
      (op W') s₁ = s₂ :=
    Scheme.Modules.bigPresheafPullbackIso_inv_app_apply _ _ _ _
  have h₃ := bigChartIso_hom_app M f b q h e ((Over.map a).obj W') s₂
  change (bigChartIso M f (a ≫ b) q' _ e).hom.app (op W') s =
    (bigRestrictCompIso M a q q' h').hom.app (op W')
      ((bigChartIso M f b q h e).hom.app (op ((Over.map a).obj W'))
        ((Scheme.Modules.bigPresheafPullbackIso a ((Scheme.Modules.pullback b).obj L)).inv.app
          (op W') (((Scheme.bigPresheafFunctor Y').map
            ((Scheme.Modules.pullbackComp a b).inv.app L)).app (op W') s)))
  rw [h₁, h₂]
  refine Eq.trans ?_ (congrArg (fun t => (bigRestrictCompIso M a q q' h').hom.app (op W') t) h₃).symm
  refine (bigChartIso_hom_app M f (a ≫ b) q' _ e W' s).trans ?_
  refine Eq.trans ?_ (bigRestrictCompIso_hom_app M a q q' h' W' _).symm
  refine Eq.trans ?_ (bigChartValue_map M f e ((W'.hom ≫ a) ≫ b) ((W'.hom ≫ a) ≫ q)
    (W'.hom ≫ q') (by simp [← h']) (by simp [h]) _).symm
  have hg : W'.hom ≫ a ≫ b = (W'.hom ≫ a) ≫ b := (Category.assoc _ _ _).symm
  refine (bigChartValue_congr M f e hg (W'.hom ≫ q') (by simp [h, h'])
    (by simp [h, h']) _).trans ?_
  exact congrArg _ (pullbackComp_assoc_apply W'.hom a b L hg s)

/-- The chart at the identity test scheme. -/
private lemma bigChartIso_hom_app_one {X Y : Scheme.{u}} (f : X ⟶ T) (g : Y ⟶ X) (q : Y ⟶ T)
    (h : g ≫ f = q) {L : X.Modules}
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    (y : Γ((Scheme.Modules.pullback g).obj L, ⊤)) :
    M.presheaf.map (Over.homMk (𝟙 Y) (by simp) : Over.mk q ⟶ Over.mk (𝟙 Y ≫ q)).op
      ((bigChartIso M f g q h e).hom.app (op (Over.mk (𝟙 Y)))
        (((Scheme.Modules.pullbackId Y).inv.app ((Scheme.Modules.pullback g).obj L)).app ⊤ y)) =
      bigChartValue M f e g q h y := by
  have hg : 𝟙 Y ≫ g = g := Category.id_comp _
  refine (congrArg (fun t => M.presheaf.map (Over.homMk (𝟙 Y) (by simp) :
      Over.mk q ⟶ Over.mk (𝟙 Y ≫ q)).op t)
    (bigChartIso_hom_app M f g q h e (Over.mk (𝟙 Y)) _)).trans ?_
  refine (bigChartValue_map M f e (𝟙 Y ≫ g) (𝟙 Y ≫ q) q (by simp) (by simp [h]) _).trans ?_
  refine (bigChartValue_congr M f e hg q (by simp [h]) h _).trans ?_
  exact congrArg _ (pullbackId_inv_pullbackComp_hom_apply g L hg y)

/-- A morphism between chart modules which intertwines two charts preserves chart values. -/
private lemma bigChartValue_eq_of_map {X X' Y : Scheme.{u}} (f : X ⟶ T) (f' : X' ⟶ T)
    (g : Y ⟶ X) (g' : Y ⟶ X') (q : Y ⟶ T) (h : g ≫ f = q) (h' : g' ≫ f' = q)
    {L : X.Modules} {L' : X'.Modules}
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    (e' : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f').hom).obj M ≅
      L'.bigPresheaf)
    (φ : (Scheme.Modules.pullback g).obj L ⟶ (Scheme.Modules.pullback g').obj L')
    (hφ : (Scheme.bigPresheafFunctor Y).map φ =
      (bigChartIso M f g q h e).hom ≫ (bigChartIso M f' g' q h' e').inv)
    (y : Γ((Scheme.Modules.pullback g).obj L, ⊤)) :
    bigChartValue M f e g q h y = bigChartValue M f' e' g' q h' (φ.app ⊤ y) := by
  have hθ : (bigChartIso M f g q h e).hom =
      (Scheme.bigPresheafFunctor Y).map φ ≫ (bigChartIso M f' g' q h' e').hom :=
    ((Iso.eq_comp_inv _).1 hφ).symm
  rw [← bigChartIso_hom_app_one M f g q h e, ← bigChartIso_hom_app_one M f' g' q h' e', hθ]
  have hn : ((Scheme.bigPresheafFunctor Y).map φ).app (op (Over.mk (𝟙 Y)))
      (((Scheme.Modules.pullbackId Y).inv.app ((Scheme.Modules.pullback g).obj L)).app ⊤ y) =
      ((Scheme.Modules.pullbackId Y).inv.app ((Scheme.Modules.pullback g').obj L')).app ⊤
        (φ.app ⊤ y) := by
    refine (Scheme.bigPresheafFunctor_map_app_apply _ _ _).trans ?_
    exact congrArg (fun ψ : (Scheme.Modules.pullback g).obj L ⟶
        (Scheme.Modules.pullback (𝟙 Y)).obj ((Scheme.Modules.pullback g').obj L') =>
          Scheme.Modules.Hom.app ψ ⊤ y)
      ((Scheme.Modules.pullbackId Y).inv.naturality φ).symm
  exact congrArg (fun t => M.presheaf.map (Over.homMk (𝟙 Y) (by simp) :
    Over.mk q ⟶ Over.mk (𝟙 Y ≫ q)).op
      ((bigChartIso M f' g' q h' e').hom.app (op (Over.mk (𝟙 Y))) t)) hn

/-- The pull-back of a morphism of descent data for modules. -/
private lemma modulePullback_pullHom {Y Y' X₁ X₂ : Scheme.{u}} (g : Y' ⟶ Y) (f₁ : Y ⟶ X₁)
    (f₂ : Y ⟶ X₂) (L₁ : X₁.Modules) (L₂ : X₂.Modules)
    (φ : (Scheme.Modules.pullback f₁).obj L₁ ⟶ (Scheme.Modules.pullback f₂).obj L₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulePullbackPseudofunctor)
        (M₁ := L₁) (M₂ := L₂) (f₁ := f₁) (f₂ := f₂) φ g (g ≫ f₁) (g ≫ f₂) rfl rfl =
      (Scheme.Modules.pullbackComp g f₁).inv.app L₁ ≫ (Scheme.Modules.pullback g).map φ ≫
        (Scheme.Modules.pullbackComp g f₂).hom.app L₂ := by
  unfold Pseudofunctor.LocallyDiscreteOpToCat.pullHom
  erw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

private lemma comp_transport_transition {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Z : C} (t₁ : X ≅ Z) (t₂ : Y ≅ Z) {X' Y' W A B : D} (P : F.obj X ≅ X')
    (Q : F.obj Y ≅ Y') (r : F.obj Z ≅ W) (a : A ⟶ X') (b : Y' ⟶ B) :
    a ≫ (P.inv ≫ F.map (t₁.hom ≫ t₂.inv) ≫ Q.hom) ≫ b =
      (a ≫ (P.symm ≪≫ F.mapIso t₁ ≪≫ r).hom) ≫ (Q.symm ≪≫ F.mapIso t₂ ≪≫ r).inv ≫ b := by
  simp

/-- A transition between two charts pulls back to the transition between the pulled back
charts. -/
private lemma bigPresheafFunctor_map_transition_pullback {X₁ X₂ Y Y' : Scheme.{u}}
    (a₁ : X₁ ⟶ T) (a₂ : X₂ ⟶ T) (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂) (g : Y' ⟶ Y) (q : Y ⟶ T)
    (q' : Y' ⟶ T) (h₁ : f₁ ≫ a₁ = q) (h₂ : f₂ ≫ a₂ = q) (hq : g ≫ q = q')
    {L₁ : X₁.Modules} {L₂ : X₂.Modules}
    (e₁ : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback a₁).hom).obj M ≅
      L₁.bigPresheaf)
    (e₂ : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback a₂).hom).obj M ≅
      L₂.bigPresheaf)
    (φ : (Scheme.Modules.pullback f₁).obj L₁ ⟶ (Scheme.Modules.pullback f₂).obj L₂)
    (hφ : (Scheme.bigPresheafFunctor Y).map φ =
      (bigChartIso M a₁ f₁ q h₁ e₁).hom ≫ (bigChartIso M a₂ f₂ q h₂ e₂).inv) :
    (Scheme.bigPresheafFunctor Y').map
        ((Scheme.Modules.pullbackComp g f₁).inv.app L₁ ≫ (Scheme.Modules.pullback g).map φ ≫
          (Scheme.Modules.pullbackComp g f₂).hom.app L₂) =
      (bigChartIso M a₁ (g ≫ f₁) q' (by simp [h₁, hq]) e₁).hom ≫
        (bigChartIso M a₂ (g ≫ f₂) q' (by simp [h₂, hq]) e₂).inv := by
  have hn := Scheme.Modules.bigPresheafPullbackIso_hom_naturality g φ
  have hn' := (Iso.inv_comp_eq _).2 hn
  rw [Functor.map_comp, Functor.map_comp, ← hn', hφ,
    bigChartIso_comp M a₁ f₁ g q q' h₁ hq e₁, bigChartIso_comp M a₂ f₂ g q q' h₂ hq e₂]
  exact comp_transport_transition _ _ _ _ _ _ _ _

/-- The transitions of the canonical descent datum of a module. -/
private lemma canonicalDescent_hom {I : Type*} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ T)
    (N : (SheafOfModules.isQuasicoherent T.ringCatSheaf).FullSubcategory) {V : Scheme.{u}}
    (w : V ⟶ T) (i j : I) (g : V ⟶ X i) (k : V ⟶ X j) (hg : g ≫ f i = w) (hk : k ≫ f j = w) :
    ((canonicalDescentFunctor f).obj N).obj.hom w g k hg hk =
      (Stacks.AlgebraicGeometry.modulesPullbackFactorIso (f i) g w hg N.obj).inv ≫
        (Stacks.AlgebraicGeometry.modulesPullbackFactorIso (f j) k w hk N.obj).hom := by
  have key : ∀ (i : I) (g : V ⟶ X i) (hg : g ≫ f i = w) (h' : (f i).op.toLoc ≫ g.op.toLoc =
      w.op.toLoc),
      (Cat.Hom.toNatIso (modulePullbackPseudofunctor.mapComp' (f i).op.toLoc g.op.toLoc
        w.op.toLoc h')).app N.obj =
          Stacks.AlgebraicGeometry.modulesPullbackFactorIso (f i) g w hg N.obj := by
    intro i g hg h'
    subst hg
    apply Iso.ext
    erw [Pseudofunctor.mapComp'_eq_mapComp]
    change (Scheme.Modules.pullbackComp g (f i)).inv.app N.obj = _
    erw [Stacks.AlgebraicGeometry.modulesPullbackFactorIso_eq]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl, Category.id_comp]
    rfl
  rw [← key i g hg (by rw [← hg]; rfl), ← key j k hk (by rw [← hk]; rfl)]
  rfl

private lemma transition_cancel {C : Type*} [Category* C] {W X X' Y Y' : C} (u : W ≅ X)
    (v : W ≅ Y) (a : X ≅ X') (b : Y ≅ Y') :
    (u ≪≫ a).hom ≫ a.inv ≫ (u.inv ≫ v.hom) ≫ b.hom = (v ≪≫ b).hom := by
  simp

/-- The coordinates of a quasi-coherent module in a chart, along a factorisation. -/
private def chartCoordinate (N : T.Modules) {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (ψ : (Scheme.Modules.pullback f).obj N ≅ L) {V : Scheme.{u}} (w : V ⟶ T) (g : V ⟶ X)
    (h : g ≫ f = w) :
    (Scheme.Modules.pullback w).obj N ≅ (Scheme.Modules.pullback g).obj L :=
  Stacks.AlgebraicGeometry.modulesPullbackFactorIso f g w h N ≪≫
    (Scheme.Modules.pullback g).mapIso ψ

/-- The comparison of the big-site module of `N` with `M` over a chart. -/
private def chartCompare (N : T.Modules) {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (ψ : (Scheme.Modules.pullback f).obj N ≅ L)
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf) :
    (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj N.bigPresheaf ≅
      (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M :=
  Scheme.Modules.bigPresheafPullbackIso f N ≪≫
    (Scheme.bigPresheafFunctor X).mapIso ψ ≪≫ e.symm

/-- The value in `M` of a section of the big-site module of `N`, through a chart. -/
private def chartValue (N : T.Modules) {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (ψ : (Scheme.Modules.pullback f).obj N ≅ L)
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    (W : Over T) (g : W.left ⟶ X) (h : g ≫ f = W.hom) (x : N.bigPresheaf.obj (op W)) :
    M.obj (op W) :=
  bigChartValue M f e g W.hom h ((chartCoordinate N f ψ W.hom g h).hom.app ⊤ x)

private lemma chartValue_formula (N : T.Modules) {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (ψ : (Scheme.Modules.pullback f).obj N ≅ L)
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    {V : Scheme.{u}} (g : V ⟶ X) (x : N.bigPresheaf.obj (op (Over.mk (g ≫ f)))) :
    chartValue M N f ψ e (Over.mk (g ≫ f)) g rfl x =
      M.presheaf.map (Over.homMk (𝟙 V) (by simp) :
          Over.mk (g ≫ f) ⟶ (Over.map f).obj (Over.mk g)).op
        ((chartCompare M N f ψ e).hom.app (op (Over.mk g)) x) := by
  have h₃ : ((Scheme.Modules.pullbackCongr (rfl : g ≫ f = g ≫ f)).hom.app N).app ⊤ x = x := by
    simp [Scheme.Modules.pullbackCongr]
    rfl
  change M.presheaf.map (Over.homMk (𝟙 V) _ :
        Over.mk (g ≫ f) ⟶ (Over.map f).obj (Over.mk g)).op (e.inv.app (op (Over.mk g))
      (((Scheme.Modules.pullback g).map ψ.hom).app ⊤
        (((Scheme.Modules.pullbackComp g f).inv.app N).app ⊤
          (((Scheme.Modules.pullbackCongr (rfl : g ≫ f = g ≫ f)).hom.app N).app ⊤ x)))) =
    M.presheaf.map (Over.homMk (𝟙 V) _ :
        Over.mk (g ≫ f) ⟶ (Over.map f).obj (Over.mk g)).op (e.inv.app (op (Over.mk g))
      (((Scheme.bigPresheafFunctor X).map ψ.hom).app (op (Over.mk g))
        ((Scheme.Modules.bigPresheafPullbackIso f N).hom.app (op (Over.mk g)) x)))
  refine congrArg (fun t => M.presheaf.map (Over.homMk (𝟙 V) (by simp) :
    Over.mk (g ≫ f) ⟶ (Over.map f).obj (Over.mk g)).op (e.inv.app (op (Over.mk g)) t)) ?_
  refine (congrArg (fun t => ((Scheme.Modules.pullback g).map ψ.hom).app ⊤
    (((Scheme.Modules.pullbackComp g f).inv.app N).app ⊤ t)) h₃).trans ?_
  exact ((Scheme.bigPresheafFunctor_map_app_apply ψ.hom (Over.mk g) _).trans
    (congrArg (fun t => ((Scheme.Modules.pullback g).map ψ.hom).app ⊤ t)
      (Scheme.Modules.bigPresheafPullbackIso_hom_app_apply f N (Over.mk g) x))).symm

private lemma chartValue_eq (N : T.Modules) {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (ψ : (Scheme.Modules.pullback f).obj N ≅ L)
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    (W : Over T) (g : W.left ⟶ X) (h : g ≫ f = W.hom) (x : N.bigPresheaf.obj (op W))
    (θ : (Over.map f).obj (Over.mk g) ⟶ W) (κ : W ⟶ (Over.map f).obj (Over.mk g))
    (hθ : θ.left = 𝟙 _) (hκ : κ.left = 𝟙 _) :
    chartValue M N f ψ e W g h x =
      M.presheaf.map κ.op ((chartCompare M N f ψ e).hom.app (op (Over.mk g))
        (N.bigPresheaf.presheaf.map θ.op x)) := by
  have main : ∀ (V : Scheme.{u}) (w : V ⟶ T) (g : V ⟶ X) (h : g ≫ f = w)
      (x : N.bigPresheaf.obj (op (Over.mk w)))
      (θ : (Over.map f).obj (Over.mk g) ⟶ Over.mk w)
      (κ : Over.mk w ⟶ (Over.map f).obj (Over.mk g)), θ.left = 𝟙 V → κ.left = 𝟙 V →
      chartValue M N f ψ e (Over.mk w) g h x =
        M.presheaf.map κ.op ((chartCompare M N f ψ e).hom.app (op (Over.mk g))
          (N.bigPresheaf.presheaf.map θ.op x)) := by
    intro V w g h x θ κ hθ hκ
    subst h
    have h₁ : θ = 𝟙 _ := Over.OverMorphism.ext hθ
    have h₂ : κ = (Over.homMk (𝟙 V) (by simp) :
        Over.mk (g ≫ f) ⟶ (Over.map f).obj (Over.mk g)) := Over.OverMorphism.ext hκ
    have h₃ : N.bigPresheaf.presheaf.map θ.op x = x := by
      rw [h₁]
      exact ConcreteCategory.congr_hom (N.bigPresheaf.presheaf.map_id _) x
    rw [h₂]
    exact (chartValue_formula M N f ψ e g x).trans
      (congrArg (fun t => M.presheaf.map (Over.homMk (𝟙 V) (by simp) :
        Over.mk (g ≫ f) ⟶ (Over.map f).obj (Over.mk g)).op
          ((chartCompare M N f ψ e).hom.app (op (Over.mk g)) t)) h₃.symm)
  exact main W.left W.hom g h x θ κ hθ hκ

private lemma chartValue_naturality (N : T.Modules) {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (ψ : (Scheme.Modules.pullback f).obj N ≅ L)
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    (W W' : Over T) (m : W' ⟶ W) (g : W.left ⟶ X) (hg : g ≫ f = W.hom)
    (hg' : (m.left ≫ g) ≫ f = W'.hom) (x : N.bigPresheaf.obj (op W)) :
    chartValue M N f ψ e W' (m.left ≫ g) hg' (N.bigPresheaf.presheaf.map m.op x) =
      M.presheaf.map m.op (chartValue M N f ψ e W g hg x) := by
  let θ : (Over.map f).obj (Over.mk g) ⟶ W := Over.homMk (𝟙 _) (by simp [hg])
  let θ' : (Over.map f).obj (Over.mk (m.left ≫ g)) ⟶ W' :=
    Over.homMk (𝟙 _) (by simpa using hg'.symm)
  let κ : W ⟶ (Over.map f).obj (Over.mk g) := Over.homMk (𝟙 _) (by simp [hg])
  let κ' : W' ⟶ (Over.map f).obj (Over.mk (m.left ≫ g)) :=
    Over.homMk (𝟙 _) (by simpa using hg')
  let μ : Over.mk (m.left ≫ g) ⟶ Over.mk g := Over.homMk m.left rfl
  have e₁ : θ' ≫ m = (Over.map f).map μ ≫ θ :=
    Over.OverMorphism.ext (by
      change 𝟙 _ ≫ m.left = m.left ≫ 𝟙 _
      simp)
  have e₂ : κ' ≫ (Over.map f).map μ = m ≫ κ :=
    Over.OverMorphism.ext (by
      change 𝟙 _ ≫ m.left = m.left ≫ 𝟙 _
      simp)
  have c₁ : N.bigPresheaf.presheaf.map m.op ≫ N.bigPresheaf.presheaf.map θ'.op =
      N.bigPresheaf.presheaf.map θ.op ≫
        N.bigPresheaf.presheaf.map ((Over.map f).map μ).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, e₁]
  have n₁ : N.bigPresheaf.presheaf.map θ'.op (N.bigPresheaf.presheaf.map m.op x) =
      N.bigPresheaf.presheaf.map ((Over.map f).map μ).op
        (N.bigPresheaf.presheaf.map θ.op x) := ConcreteCategory.congr_hom c₁ x
  have n₂ : (chartCompare M N f ψ e).hom.app (op (Over.mk (m.left ≫ g)))
        (N.bigPresheaf.presheaf.map ((Over.map f).map μ).op
          (N.bigPresheaf.presheaf.map θ.op x)) =
      M.presheaf.map ((Over.map f).map μ).op
        ((chartCompare M N f ψ e).hom.app (op (Over.mk g))
          (N.bigPresheaf.presheaf.map θ.op x)) :=
    PresheafOfModules.naturality_apply (chartCompare M N f ψ e).hom μ.op _
  have c₂ : M.presheaf.map ((Over.map f).map μ).op ≫ M.presheaf.map κ'.op =
      M.presheaf.map κ.op ≫ M.presheaf.map m.op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, e₂]
  refine (chartValue_eq M N f ψ e W' (m.left ≫ g) hg' (N.bigPresheaf.presheaf.map m.op x)
    θ' κ' rfl rfl).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => M.presheaf.map m.op t)
    (chartValue_eq M N f ψ e W g hg x θ κ rfl rfl)).symm
  refine (congrArg (fun t => M.presheaf.map κ'.op
    ((chartCompare M N f ψ e).hom.app (op (Over.mk (m.left ≫ g))) t)) n₁).trans ?_
  refine (congrArg (fun t => M.presheaf.map κ'.op t) n₂).trans ?_
  exact ConcreteCategory.congr_hom c₂ _

private lemma chartValue_smul (N : T.Modules) {X : Scheme.{u}} (f : X ⟶ T) {L : X.Modules}
    (ψ : (Scheme.Modules.pullback f).obj N ≅ L)
    (e : (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f).hom).obj M ≅
      L.bigPresheaf)
    (W : Over T) (g : W.left ⟶ X) (h : g ≫ f = W.hom)
    (r : T.bigRingCatSheaf.obj.obj (op W)) (x : N.bigPresheaf.obj (op W)) :
    chartValue M N f ψ e W g h (r • x : N.bigPresheaf.obj (op W)) =
      r • chartValue M N f ψ e W g h x := by
  have hσ : (chartCoordinate N f ψ W.hom g h).hom.app ⊤
        (show Γ((Scheme.Modules.pullback W.hom).obj N, ⊤) from
          (show Γ(W.left, ⊤) from r) •
            (show Γ((Scheme.Modules.pullback W.hom).obj N, ⊤) from x)) =
      (show Γ(W.left, ⊤) from r) • (chartCoordinate N f ψ W.hom g h).hom.app ⊤ x :=
    Scheme.Modules.Hom.app_smul _ _ _
  exact (congrArg (bigChartValue M f e g W.hom h) hσ).trans
    (bigChartValue_smul M f e g W.hom h _ _)

/-- Sections of a sheaf of abelian groups which agree on a covering sieve are equal. -/
private lemma eq_of_covering_sieve {C : Type*} [Category* C] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (hP : Presheaf.IsSheaf J P) {X : C} (S : Sieve X)
    (hS : S ∈ J X) (x y : P.obj (op X))
    (h : ∀ ⦃V : C⦄ (v : V ⟶ X), S v → P.map v.op x = P.map v.op y) : x = y := by
  let m : P.obj (op X) → (AddCommGrpCat.of (ULift.{u} ℤ) ⟶ P.obj (op X)) := fun z =>
    AddCommGrpCat.ofHom ((zmultiplesHom (P.obj (op X)) z).comp AddEquiv.ulift.toAddMonoidHom)
  have key : m x = m y := by
    refine (hP (AddCommGrpCat.of (ULift.{u} ℤ)) S hS).isSeparatedFor.ext fun V v hv => ?_
    change m x ≫ P.map v.op = m y ≫ P.map v.op
    apply ConcreteCategory.hom_ext
    intro n
    change P.map v.op (n.down • x) = P.map v.op (n.down • y)
    rw [map_zsmul, map_zsmul, h v hv]
  have h₁ := ConcreteCategory.congr_hom key (ULift.up 1)
  change (1 : ℤ) • x = (1 : ℤ) • y at h₁
  simpa using h₁

/-- A module sheaf on the big site with compatible charts is the big-site module. -/
private lemma nonempty_iso_bigPresheaf_of_charts (N : T.Modules) [N.IsQuasicoherent]
    (J : GrothendieckTopology Scheme.{u}) (hM : Presheaf.IsSheaf (J.over T) M.presheaf)
    (hJ : J ≤ Scheme.fpqcTopology) (𝒰 : PreZeroHypercover.{u} T)
    (h𝒰J : Sieve.generate 𝒰.presieve₀ ∈ J T) (L : ∀ i, (𝒰.X i).Modules)
    (ψ : ∀ i, (Scheme.Modules.pullback (𝒰.f i)).obj N ≅ L i)
    (e : ∀ i, (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback (𝒰.f i)).hom).obj M ≅
      (L i).bigPresheaf)
    (indep : ∀ (W : Over T) (i j : 𝒰.I₀) (g : W.left ⟶ 𝒰.X i) (k : W.left ⟶ 𝒰.X j)
      (hg : g ≫ 𝒰.f i = W.hom) (hk : k ≫ 𝒰.f j = W.hom) (x : N.bigPresheaf.obj (op W)),
      chartValue M N (𝒰.f i) (ψ i) (e i) W g hg x =
        chartValue M N (𝒰.f j) (ψ j) (e j) W k hk x) :
    Nonempty (M ≅ N.bigPresheaf) := by
  let a : ∀ (W : Over T) (i : 𝒰.I₀) (g : W.left ⟶ 𝒰.X i) (_ : g ≫ 𝒰.f i = W.hom),
      N.bigPresheaf.presheaf.obj (op W) ≅ M.presheaf.obj (op W) :=
    fun W i g h =>
      ((Scheme.Modules.toPresheaf W.left).mapIso
          (chartCoordinate N (𝒰.f i) (ψ i) W.hom g h)).app (op ⊤) ≪≫
        ((PresheafOfModules.toPresheaf _).mapIso (e i).symm).app (op (Over.mk g)) ≪≫
          M.presheaf.mapIso (Iso.op (show W ≅ (Over.map (𝒰.f i)).obj (Over.mk g) from
            Over.isoMk (Iso.refl W.left) (by simp [h])))
  have ha : ∀ (W : Over T) (i : 𝒰.I₀) (g : W.left ⟶ 𝒰.X i) (h : g ≫ 𝒰.f i = W.hom)
      (x : N.bigPresheaf.obj (op W)),
      (a W i g h).hom x = chartValue M N (𝒰.f i) (ψ i) (e i) W g h x :=
    fun W i g h x => rfl
  let P : ObjectProperty (Over T) := fun W => ∃ i, ∃ g : W.left ⟶ 𝒰.X i, g ≫ 𝒰.f i = W.hom
  have dense : P.ι.IsCoverDense (J.over T) := by
    refine ⟨fun W => ?_⟩
    rw [GrothendieckTopology.mem_over_iff]
    refine J.superset_covering ?_ (J.pullback_stable W.hom h𝒰J)
    intro V v hv
    obtain ⟨Z, b, c, ⟨i⟩, hbc⟩ := hv
    rw [Sieve.overEquiv_iff]
    exact ⟨⟨⟨Over.mk (v ≫ W.hom), i, b, hbc⟩, 𝟙 _, Over.homMk v, Category.id_comp _⟩⟩
  have hN : Presheaf.IsSheaf (J.over T) N.bigPresheaf.presheaf :=
    N.isSheaf_bigPresheaf_of_le hJ
  let comp : ∀ V : P.FullSubcategory,
      N.bigPresheaf.presheaf.obj (op V.obj) ≅ M.presheaf.obj (op V.obj) :=
    fun V => a V.obj V.property.choose V.property.choose_spec.choose
      V.property.choose_spec.choose_spec
  let iso : P.ι.op ⋙ N.bigPresheaf.presheaf ≅ P.ι.op ⋙ M.presheaf :=
    NatIso.ofComponents (fun V => comp V.unop) (fun {V V'} m => by
      apply ConcreteCategory.hom_ext
      intro x
      have hg' : (m.unop.hom.left ≫ V.unop.property.choose_spec.choose) ≫
          𝒰.f V.unop.property.choose = V'.unop.obj.hom := by
        rw [Category.assoc, V.unop.property.choose_spec.choose_spec]
        exact Over.w m.unop.hom
      change (comp V'.unop).hom (N.bigPresheaf.presheaf.map m.unop.hom.op x) =
        M.presheaf.map m.unop.hom.op ((comp V.unop).hom x)
      refine (ha V'.unop.obj V'.unop.property.choose V'.unop.property.choose_spec.choose
        V'.unop.property.choose_spec.choose_spec _).trans ((indep _ _ _ _ _ _ hg' _).trans ?_)
      exact (chartValue_naturality M N (𝒰.f V.unop.property.choose) (ψ V.unop.property.choose)
        (e V.unop.property.choose) V.unop.obj V'.unop.obj m.unop.hom
        V.unop.property.choose_spec.choose V.unop.property.choose_spec.choose_spec hg' x).trans
        (congrArg (M.presheaf.map m.unop.hom.op)
          (ha V.unop.obj V.unop.property.choose V.unop.property.choose_spec.choose
            V.unop.property.choose_spec.choose_spec x).symm))
  let τ := Functor.IsCoverDense.presheafIso (K := J.over T) (G := P.ι)
    (ℱ := ⟨_, hN⟩) (ℱ' := ⟨_, hM⟩) iso
  have hτ : ∀ (V : P.FullSubcategory) (x : N.bigPresheaf.presheaf.obj (op V.obj)),
      τ.hom.app (op V.obj) x = (comp V).hom x := by
    intro V x
    have h := Functor.IsCoverDense.sheafHom_restrict_eq (K := J.over T) (G := P.ι)
      (ℱ := N.bigPresheaf.presheaf) (ℱ' := ⟨_, hM⟩) iso.hom
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) x
  have lin : ∀ (W : (Over T)ᵒᵖ) (r : T.bigRingCatSheaf.obj.obj W)
      (x : N.bigPresheaf.obj W),
      τ.hom.app W (r • x : N.bigPresheaf.obj W) =
        r • (show M.obj W from τ.hom.app W x) := by
    intro W r x
    have comp_smul : ∀ (Z : P.FullSubcategory) (s : T.bigRingCatSheaf.obj.obj (op Z.obj))
        (y : N.bigPresheaf.obj (op Z.obj)),
        (comp Z).hom (s • y : N.bigPresheaf.obj (op Z.obj)) =
          s • (show M.obj (op Z.obj) from (comp Z).hom y) := fun Z s y =>
      (ha Z.obj Z.property.choose Z.property.choose_spec.choose
        Z.property.choose_spec.choose_spec (s • y)).trans
        ((chartValue_smul M N (𝒰.f Z.property.choose) (ψ Z.property.choose)
          (e Z.property.choose) Z.obj Z.property.choose_spec.choose
          Z.property.choose_spec.choose_spec s y).trans
          (congrArg (s • ·) (ha Z.obj Z.property.choose Z.property.choose_spec.choose
            Z.property.choose_spec.choose_spec y).symm))
    refine eq_of_covering_sieve (J.over T) M.presheaf hM _ (dense.is_cover W.unop) _ _
      fun V v hv => ?_
    obtain ⟨⟨Z, l, mp, fac⟩⟩ := hv
    subst fac
    have nat : ∀ y : N.bigPresheaf.presheaf.obj W,
        M.presheaf.map mp.op (τ.hom.app W y) =
          (comp Z).hom (N.bigPresheaf.presheaf.map mp.op y) := fun y =>
      (NatTrans.naturality_apply τ.hom mp.op y).symm.trans (hτ Z _)
    have key : M.presheaf.map mp.op (τ.hom.app W (r • x : N.bigPresheaf.obj W)) =
        M.presheaf.map mp.op (r • (show M.obj W from τ.hom.app W x) : M.obj W) := by
      have hN₁ : N.bigPresheaf.presheaf.map mp.op (r • x : N.bigPresheaf.obj W) =
          (show N.bigPresheaf.obj (op Z.obj) from
            (show T.bigRingCatSheaf.obj.obj (op Z.obj) from
              T.bigRingCatSheaf.obj.map mp.op r) •
              (show N.bigPresheaf.obj (op Z.obj) from
                N.bigPresheaf.presheaf.map mp.op x)) :=
        N.bigPresheaf.map_smul mp.op r x
      refine (nat _).trans ?_
      rw [hN₁]
      refine (comp_smul Z _ _).trans ?_
      rw [← nat x]
      exact (M.map_smul mp.op r (show M.obj W from τ.hom.app W x)).symm
    change M.presheaf.map (l ≫ mp).op _ = M.presheaf.map (l ≫ mp).op _
    rw [op_comp, M.presheaf.map_comp]
    exact congrArg (fun t => M.presheaf.map l.op t) key
  let F : N.bigPresheaf ⟶ M := PresheafOfModules.homMk τ.hom lin
  have : IsIso ((PresheafOfModules.toPresheaf _).map F) := by
    change IsIso τ.hom
    infer_instance
  have : IsIso F := isIso_of_reflects_iso F (PresheafOfModules.toPresheaf _)
  exact ⟨(asIso F).symm⟩

/-- Charts of a module on the big site over an fpqc cover descend to a quasi-coherent module. -/
private lemma exists_descended_module (𝒰 : PreZeroHypercover.{u} T)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage T)
    (L : ∀ i, (𝒰.X i).Modules) [∀ i, (L i).IsQuasicoherent]
    (e : ∀ i, (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback (𝒰.f i)).hom).obj M ≅
      (L i).bigPresheaf) :
    ∃ (N : T.Modules) (_ : N.IsQuasicoherent)
      (ψ : ∀ i, (Scheme.Modules.pullback (𝒰.f i)).obj N ≅ L i),
      ∀ (W : Over T) (i j : 𝒰.I₀) (g : W.left ⟶ 𝒰.X i) (k : W.left ⟶ 𝒰.X j)
        (hg : g ≫ 𝒰.f i = W.hom) (hk : k ≫ 𝒰.f j = W.hom) (x : N.bigPresheaf.obj (op W)),
        chartValue M N (𝒰.f i) (ψ i) (e i) W g hg x =
          chartValue M N (𝒰.f j) (ψ j) (e j) W k hk x := by
  let hom : ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ T) ⦃i j : 𝒰.I₀⦄ (f₁ : Y ⟶ 𝒰.X i) (f₂ : Y ⟶ 𝒰.X j)
      (_ : f₁ ≫ 𝒰.f i = q) (_ : f₂ ≫ 𝒰.f j = q),
      (Scheme.Modules.pullback f₁).obj (L i) ⟶ (Scheme.Modules.pullback f₂).obj (L j) :=
    fun Y q i j f₁ f₂ h₁ h₂ => (Scheme.bigPresheafFunctorFullyFaithful Y).preimage
      ((bigChartIso M (𝒰.f i) f₁ q h₁ (e i)).hom ≫ (bigChartIso M (𝒰.f j) f₂ q h₂ (e j)).inv)
  have hom_map : ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ T) ⦃i j : 𝒰.I₀⦄ (f₁ : Y ⟶ 𝒰.X i)
      (f₂ : Y ⟶ 𝒰.X j) (h₁ : f₁ ≫ 𝒰.f i = q) (h₂ : f₂ ≫ 𝒰.f j = q),
      (Scheme.bigPresheafFunctor Y).map (hom q f₁ f₂ h₁ h₂) =
        (bigChartIso M (𝒰.f i) f₁ q h₁ (e i)).hom ≫
          (bigChartIso M (𝒰.f j) f₂ q h₂ (e j)).inv :=
    fun Y q i j f₁ f₂ h₁ h₂ => (Scheme.bigPresheafFunctorFullyFaithful Y).map_preimage _
  let D₀ : modulePullbackPseudofunctor.DescentData 𝒰.f :=
    { obj := L
      hom := fun Y q i j f₁ f₂ h₁ h₂ => hom q f₁ f₂ h₁ h₂
      pullHom_hom := by
        intro Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        subst hgf₁ hgf₂
        refine (modulePullback_pullHom g f₁ f₂ (L i₁) (L i₂) _).trans ?_
        apply (Scheme.bigPresheafFunctorFullyFaithful Y').map_injective
        exact (bigPresheafFunctor_map_transition_pullback M (𝒰.f i₁) (𝒰.f i₂) f₁ f₂ g q q'
          hf₁ hf₂ hq (e i₁) (e i₂) _ (hom_map q f₁ f₂ hf₁ hf₂)).trans
          (hom_map q' (g ≫ f₁) (g ≫ f₂) _ _).symm
      hom_self := fun Y q i g hg =>
        (Scheme.bigPresheafFunctorFullyFaithful Y).map_injective
          ((hom_map q g g hg hg).trans
            ((Iso.hom_inv_id _).trans
              ((Scheme.bigPresheafFunctor Y).map_id ((Scheme.Modules.pullback g).obj (L i))).symm))
      hom_comp := fun Y q i₁ i₂ i₃ f₁ f₂ f₃ h₁ h₂ h₃ =>
        (Scheme.bigPresheafFunctorFullyFaithful Y).map_injective
          ((Functor.map_comp _ _ _).trans
            ((congrArg₂ (· ≫ ·) (hom_map q f₁ f₂ h₁ h₂) (hom_map q f₂ f₃ h₂ h₃)).trans
              ((Stacks.CategoryTheory.Iso.comp_inv_comp_hom_comp _ _ _).trans
                (hom_map q f₁ f₃ h₁ h₃).symm))) }
  let D : QuasicoherentDescentData 𝒰.f :=
    ⟨D₀, fun i => show (L i).IsQuasicoherent from inferInstance⟩
  have heff : D.IsEffective :=
    QuasicoherentDescentData.isEffective_fpqcPrecoverage 𝒰 h𝒰 D
  obtain ⟨N, φ, hφ⟩ := (QuasicoherentDescentData.isEffective_iff_exists_iso D).1 heff
  let ψ : ∀ i, (Scheme.Modules.pullback (𝒰.f i)).obj N.obj ≅ L i := fun i => φ i
  refine ⟨N.obj, N.property, ψ, fun W i j g k hg hk x => ?_⟩
  have hD : hom W.hom g k hg hk =
      (Scheme.Modules.pullback g).map (ψ i).inv ≫
        (((canonicalDescentFunctor 𝒰.f).obj N).obj.hom W.hom g k hg hk) ≫
          (Scheme.Modules.pullback k).map (ψ j).hom := hφ W.hom g k hg hk
  have hc := canonicalDescent_hom 𝒰.f N W.hom i j g k hg hk
  have hσ : (chartCoordinate N.obj (𝒰.f i) (ψ i) W.hom g hg).hom ≫ hom W.hom g k hg hk =
      (chartCoordinate N.obj (𝒰.f j) (ψ j) W.hom k hk).hom := by
    refine (congrArg (fun t => (chartCoordinate N.obj (𝒰.f i) (ψ i) W.hom g hg).hom ≫ t)
      (hD.trans (congrArg (fun t => (Scheme.Modules.pullback g).map (ψ i).inv ≫ t ≫
        (Scheme.Modules.pullback k).map (ψ j).hom) hc))).trans ?_
    exact transition_cancel (Stacks.AlgebraicGeometry.modulesPullbackFactorIso (𝒰.f i) g W.hom hg N.obj)
      (Stacks.AlgebraicGeometry.modulesPullbackFactorIso (𝒰.f j) k W.hom hk N.obj)
      ((Scheme.Modules.pullback g).mapIso (ψ i))
      ((Scheme.Modules.pullback k).mapIso (ψ j))
  refine (bigChartValue_eq_of_map M (𝒰.f i) (𝒰.f j) g k W.hom hg hk (e i) (e j)
    (hom W.hom g k hg hk) (hom_map W.hom g k hg hk) _).trans ?_
  exact congrArg _ (congrArg (fun t : (Scheme.Modules.pullback W.hom).obj N.obj ⟶
    (Scheme.Modules.pullback k).obj (L j) => Scheme.Modules.Hom.app t ⊤ x) hσ)

/-- **The big-site modules of quasi-coherent modules form an fpqc-local class.** A sheaf of
modules on the big site of `T` which on the members of an fpqc cover is the big-site module of a
quasi-coherent module is the big-site module of a quasi-coherent module on `T`. -/
@[blueprint "big_presheaf_essential_image_local"]
theorem exists_bigPresheaf_iso_of_cover (J : GrothendieckTopology Scheme.{u})
    (hM : Presheaf.IsSheaf (J.over T) M.presheaf) (hJ : J ≤ Scheme.fpqcTopology)
    (𝒰 : PreZeroHypercover.{u} T) (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage T)
    (h𝒰J : Sieve.generate 𝒰.presieve₀ ∈ J T)
    (L : ∀ i, (𝒰.X i).Modules) [∀ i, (L i).IsQuasicoherent]
    (e : ∀ i, (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback (𝒰.f i)).hom).obj M ≅
      (L i).bigPresheaf) :
    ∃ N : T.Modules, N.IsQuasicoherent ∧ Nonempty (M ≅ N.bigPresheaf) ∧
      ∀ i, Nonempty ((Scheme.Modules.pullback (𝒰.f i)).obj N ≅ L i) := by
  obtain ⟨N, hq, ψ, indep⟩ := exists_descended_module M 𝒰 h𝒰 L e
  have := hq
  exact ⟨N, hq, nonempty_iso_bigPresheaf_of_charts M N J hM hJ 𝒰 h𝒰J L ψ e indep,
    fun i => ⟨ψ i⟩⟩

end HodgeAtoms.Stack
