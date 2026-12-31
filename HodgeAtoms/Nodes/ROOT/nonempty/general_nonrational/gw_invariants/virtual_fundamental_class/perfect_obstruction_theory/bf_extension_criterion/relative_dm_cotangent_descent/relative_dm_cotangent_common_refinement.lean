module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.two_fibre_product_fst_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

@[expose] public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- A scheme morphism with a base-change-stable property `P` induces a representable morphism of
scheme stacks with property `HoldsViaSome P`. -/
lemma schemeMap_isRepresentableWith {V T0 : Scheme.{u}} (v0 : V ⟶ T0)
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange] (hPv0 : P v0) :
    IsRepresentableWith (HoldsViaSome P)
      (SchemeMap v0 : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T0).toSchPseudofunctor) := by
  refine ⟨(schemeStack V).isGroupoid, (schemeStack T0).isGroupoid, ?_⟩
  intro T t
  let t' : T ⟶ T0 := yoneda.preimage (homOfStrongTrans t)
  have ht' : yoneda.map t' = homOfStrongTrans t := yoneda.map_preimage _
  let et : (SchemeMap t' : (schemeStack T).toSchPseudofunctor ⟶
      (schemeStack T0).toSchPseudofunctor) ≅ t :=
    eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) ht') ≪≫
      mapNatTransHomOfStrongTransIso t
  let Q : Scheme.{u} := pullback v0 t'
  have thinT0 : ∀ (b : Scheme.{u}ᵒᵖ) (x y : (schemeStack T0).toSchPseudofunctor.obj ⟨b⟩)
      (α β : x ⟶ y), α = β := fun b x y α β => by
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj T0).obj b)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj T0).obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  have thinV : ∀ (b : Scheme.{u}ᵒᵖ) (x y : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩)
      (α β : x ⟶ y), α = β := fun b x y α β => by
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj V).obj b)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj V).obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  have thinT : ∀ (b : Scheme.{u}ᵒᵖ) (x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
      (α β : x ⟶ y), α = β := fun b x y α β => by
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  have thinQ : ∀ (b : Scheme.{u}ᵒᵖ) (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Q)).obj ⟨b⟩)
      (α β : x ⟶ y), α = β := fun b x y α β => by
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj Q).obj b)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj Q).obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  let etApp (b : Scheme.{u}ᵒᵖ) (y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
      ((SchemeMap t' : (schemeStack T).toSchPseudofunctor ⟶
          (schemeStack T0).toSchPseudofunctor).app ⟨b⟩).toFunctor.obj y ≅
        (t.app ⟨b⟩).toFunctor.obj y :=
    (Cat.Hom.toNatIso
      ((TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u, u + 1}
          (⟨b⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        SchPseudofunctor.{u} ⥤ᵖ Cat.{u, u + 1}).map₂Iso et)).app y
  let eqv (b : Scheme.{u}ᵒᵖ) :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Q)).obj ⟨b⟩ ⥤
        CategoricalPullback
          ((SchemeMap v0 : (schemeStack V).toSchPseudofunctor ⟶
              (schemeStack T0).toSchPseudofunctor).app ⟨b⟩).toFunctor
          (t.app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        { fst := (ULift.up (Discrete.mk (x.down.as ≫ pullback.fst v0 t')) :
            (schemeStack V).toSchPseudofunctor.obj ⟨b⟩)
          snd := (ULift.up (Discrete.mk (x.down.as ≫ pullback.snd v0 t')) :
            (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
          iso :=
            eqToIso (show ((SchemeMap v0 : (schemeStack V).toSchPseudofunctor ⟶
                (schemeStack T0).toSchPseudofunctor).app ⟨b⟩).toFunctor.obj
                (ULift.up (Discrete.mk (x.down.as ≫ pullback.fst v0 t'))) =
                ((SchemeMap t' : (schemeStack T).toSchPseudofunctor ⟶
                (schemeStack T0).toSchPseudofunctor).app ⟨b⟩).toFunctor.obj
                (ULift.up (Discrete.mk (x.down.as ≫ pullback.snd v0 t'))) by
              change ULift.up (Discrete.mk ((x.down.as ≫ pullback.fst v0 t') ≫ v0)) =
                ULift.up (Discrete.mk ((x.down.as ≫ pullback.snd v0 t') ≫ t'))
              rw [Category.assoc, Category.assoc, pullback.condition]) ≪≫
            etApp b (ULift.up (Discrete.mk (x.down.as ≫ pullback.snd v0 t'))) }
      map := fun {x y} k => by
        obtain rfl : x = y := by
          rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
          exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k)
        exact 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun {x y z} k l => by
        obtain rfl : x = y := by
          rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
          exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k)
        obtain rfl : x = z := by
          rcases x with ⟨⟨x⟩⟩; rcases z with ⟨⟨z⟩⟩
          exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom l)
        simp }
  have heqv : ∀ b, (eqv b).IsEquivalence := fun b => by
    have : (eqv b).Faithful := ⟨fun {x y} k l _ => thinQ b x y k l⟩
    have : (eqv b).Full := ⟨fun {x y} k => by
      have hfst : x.down.as ≫ pullback.fst v0 t' = y.down.as ≫ pullback.fst v0 t' :=
        hom_eq (yoneda.obj V) k.fst
      have hsnd : x.down.as ≫ pullback.snd v0 t' = y.down.as ≫ pullback.snd v0 t' :=
        hom_eq (yoneda.obj T) k.snd
      have hxy : x.down.as = y.down.as := pullback.hom_ext hfst hsnd
      rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
      dsimp at hxy; subst hxy
      exact ⟨𝟙 _, CategoricalPullback.hom_ext (thinV b _ _ _ _) (thinT b _ _ _ _)⟩⟩
    have : (eqv b).EssSurj := ⟨fun z => by
      have hcomm : z.fst.down.as ≫ v0 = z.snd.down.as ≫ t' := by
        have h1 := z.iso.hom ≫ (etApp b z.snd).inv
        exact hom_eq (yoneda.obj T0) h1
      let x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Q)).obj ⟨b⟩ :=
        ULift.up (Discrete.mk (pullback.lift z.fst.down.as z.snd.down.as hcomm))
      refine ⟨x, ⟨CategoricalPullback.mkIso
        (eqToIso (by
          change ULift.up (Discrete.mk (pullback.lift _ _ _ ≫ pullback.fst v0 t')) = z.fst
          rw [pullback.lift_fst]; rfl))
        (eqToIso (by
          change ULift.up (Discrete.mk (pullback.lift _ _ _ ≫ pullback.snd v0 t')) = z.snd
          rw [pullback.lift_snd]; rfl))
        (thinT0 b _ _ _ _)⟩⟩⟩
    exact {}
  let R : SpaceRep (SchemeMap v0 : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack T0).toSchPseudofunctor) t :=
    { space := yoneda.obj Q
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj Q
      equiv := eqv
      isEquivalence := heqv
      naturality := fun {b b'} u => NatIso.ofComponents
        (fun x => CategoricalPullback.mkIso
          (eqToIso (by
            change ULift.up (Discrete.mk ((u.unop ≫ x.down.as) ≫ pullback.fst v0 t')) =
              ULift.up (Discrete.mk (u.unop ≫ x.down.as ≫ pullback.fst v0 t'))
            rw [Category.assoc]))
          (eqToIso (by
            change ULift.up (Discrete.mk ((u.unop ≫ x.down.as) ≫ pullback.snd v0 t')) =
              ULift.up (Discrete.mk (u.unop ≫ x.down.as ≫ pullback.snd v0 t'))
            rw [Category.assoc]))
          (thinT0 b' _ _ _ _))
        (fun _ => CategoricalPullback.hom_ext (thinV b' _ _ _ _) (thinT b' _ _ _ _)) }
  refine ⟨R, ⟨⟨Q, 𝟙 (yoneda.obj Q), EtaleAtlas.of_isIso _⟩, ?_⟩⟩
  have htoBase : R.toBase = yoneda.map (pullback.snd v0 t') := by
    ext b x; rfl
  rw [Category.id_comp, htoBase, yoneda.preimage_map]
  exact MorphismProperty.pullback_snd v0 t' hPv0

set_option backward.isDefEq.respectTransparency false in
/-- The first projection of a 2-fibre product inherits representability with property `P` from the
second morphism of the cospan. -/
lemma twoFibreProductFst_isRepresentableWith {X' S' F' : StackInGroupoids.{u}}
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (w : F'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    {P : BaseHomProperty.{u}} (hw : IsRepresentableWith P w) :
    IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' w) := by
  refine ⟨(twoFibreProductStack f' w).isGroupoid, X'.isGroupoid, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := hw.2.2 T (t ≫ f')
  obtain ⟨R', h, he⟩ := spaceRep_twoFiberProduct_fst f' w t R
  have transport : ∀ {X Y : SchemePresheaf.{u}} (h : X = Y) (y : Y ⟶ yoneda.obj T),
      P y → P (eqToHom h ≫ y) := by
    rintro X _ rfl y hy
    rwa [eqToHom_refl, Category.id_comp]
  exact ⟨R', he ▸ transport h R.toBase hR⟩

set_option backward.isDefEq.respectTransparency false in
/-- Coherence of the presentation map to `A` over `(g, h, e)` constructed from the 2-fibre-product
comparison cells. -/
lemma relativeDmCotangent_mapA_coherent
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f)
    (c : SmoothAtlas S'.toSchPseudofunctor)
    (p : c.U ⟶ A.base.U)
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ h)
    (ep : (SchemeMap p : (schemeStack c.U).toSchPseudofunctor ⟶
      (schemeStack A.base.U).toSchPseudofunctor) ≫ A.base.map ≅ c.map ≫ h)
    (rA : (schemeStack A.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack f A.base.map).toSchPseudofunctor)
    (exA : rA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map ≅ A.source.map)
    (esA : rA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map ≅ SchemeMap A.chartMap)
    (hAcoh : Bicategory.whiskerRightIso exA f ≪≫ A.chartComm.symm =
      Bicategory.associator rA (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map) f ≪≫
        Bicategory.whiskerLeftIso rA (twoFibreProductComm.{u, u + 1} f A.base.map) ≪≫
          (Bicategory.associator rA (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map) A.base.map).symm ≪≫
            Bicategory.whiskerRightIso esA A.base.map)
    (φ1 : (twoFibreProductStack f' c.map).toSchPseudofunctor ⟶
      (twoFibreProductStack f A.base.map).toSchPseudofunctor)
    (e1 : φ1 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map ≫ g)
    (e2 : φ1 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map ≫ SchemeMap p)
    (hφ1_coh :
      let πX' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map
      let πW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
      let θZ := twoFibreProductComm.{u, u + 1} f' c.map
      e1.hom ▷ f ≫
          ((α_ πX' g f).hom ≫ πX' ◁ e.hom ≫ (α_ πX' f' h).inv ≫
            θZ.hom ▷ h ≫ (α_ πW c.map h).hom ≫ πW ◁ ep.inv ≫
            (α_ πW (SchemeMap p) A.base.map).inv) =
        (α_ φ1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map) f).hom ≫
          φ1 ◁ (twoFibreProductComm.{u, u + 1} f A.base.map).hom ≫
          (α_ φ1 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map) A.base.map).inv ≫
          e2.hom ▷ A.base.map)
    {V : Scheme.{u}}
    (rB : (schemeStack V).toSchPseudofunctor ⟶ (twoFibreProductStack f' c.map).toSchPseudofunctor)
    (m : V ⟶ c.U)
    (esB : rB ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map ≅ SchemeMap m)
    (k1 : V ⟶ A.source.U)
    (γ1 : (SchemeMap k1 : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack A.source.U).toSchPseudofunctor) ≫ rA ≅ rB ≫ φ1)
    (chartsComm : k1 ≫ A.chartMap = m ≫ p)
    (sourceComm : (SchemeMap k1 : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack A.source.U).toSchPseudofunctor) ≫ A.source.map ≅
      (rB ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map) ≫ g)
    (hsourceComm : sourceComm =
      Bicategory.whiskerLeftIso (SchemeMap k1) exA.symm ≪≫
        (α_ (SchemeMap k1) rA (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map)).symm ≪≫
        Bicategory.whiskerRightIso γ1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map) ≪≫
        (α_ rB φ1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map)) ≪≫
        Bicategory.whiskerLeftIso rB e1 ≪≫
        (α_ rB (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map) g).symm)
    (BchartComm : (SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack c.U).toSchPseudofunctor) ≫ c.map ≅
      (rB ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map) ≫ f')
    (hBchartComm : BchartComm =
      ((α_ rB (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map) f') ≪≫
        Bicategory.whiskerLeftIso rB (twoFibreProductComm.{u, u + 1} f' c.map) ≪≫
        (α_ rB (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map) c.map).symm ≪≫
        Bicategory.whiskerRightIso esB c.map).symm) :
    let k : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack A.source.U).toSchPseudofunctor :=
      SchemeMap k1
    let l : (schemeStack c.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor :=
      SchemeMap p
    let pA : (schemeStack A.source.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor :=
      SchemeMap A.chartMap
    let qB : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
      SchemeMap m
    let chartCell : yoneda.map m ≫ yoneda.map p = yoneda.map k1 ≫ yoneda.map A.chartMap := by
      simp only [← Functor.map_comp, chartsComm]
    let d : qB ≫ l ≅ k ≫ pA :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map m) (yoneda.map p)).symm ≪≫
        eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          chartCell) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map k1) (yoneda.map A.chartMap)
    let src := A.source.map
    let src' := rB ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map
    let tgt := A.base.map
    let tgt' := c.map
    let acrossSource := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sourceComm f
    let a₁ := Bicategory.associator (B := SchPseudofunctor.{u}) src' g f
    let a₂ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) src' e
    let a₃ := Bicategory.associator (B := SchPseudofunctor.{u}) src' f' h
    let acrossStack := (a₁.trans a₂).trans a₃.symm
    let acrossPrime := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) BchartComm.symm h
    let b₁ := Bicategory.associator (B := SchPseudofunctor.{u}) qB tgt' h
    let b₂ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qB ep
    let b₃ := Bicategory.associator (B := SchPseudofunctor.{u}) qB l tgt
    let acrossBase := (b₁.trans b₂.symm).trans b₃.symm
    let acrossChart := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d tgt
    let c₁ := Bicategory.associator (B := SchPseudofunctor.{u}) k src f
    let c₂ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k A.chartComm
    let c₃ := Bicategory.associator (B := SchPseudofunctor.{u}) k pA tgt
    let direct := (c₁.trans c₂.symm).trans c₃.symm
    (((acrossSource.trans acrossStack).trans acrossPrime).trans acrossBase).trans acrossChart =
      direct := by
  subst hsourceComm; subst hBchartComm
  apply Iso.ext
  ext b x
  let πX' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map
  let πW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
  let θZ := twoFibreProductComm.{u, u + 1} f' c.map
  let π1A := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map
  let π2A := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map
  let θY1 := twoFibreProductComm.{u, u + 1} f A.base.map
  have hthinU : ∀ (y₁ y₂ : (schemeStack A.base.U).toSchPseudofunctor.obj b)
      (α β : y₁ ⟶ y₂), α = β := fun y₁ y₂ α β => by
    let y₁' : ULift.{u + 1} (Discrete ((yoneda.obj A.base.U).obj b.as)) := y₁
    let y₂' : ULift.{u + 1} (Discrete ((yoneda.obj A.base.U).obj b.as)) := y₂
    exact Subsingleton.elim (α := y₁'.down ⟶ y₂'.down) α β
  let ux := ((SchemeMap k1 : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack A.source.U).toSchPseudofunctor).app b).toFunctor.obj x
  let zx := (rB.app b).toFunctor.obj x
  have hAcoh_pt :
      (f.app b).toFunctor.map ((exA.hom.as.app b).toNatTrans.app ux) ≫
        (A.chartComm.inv.as.app b).toNatTrans.app ux =
      (θY1.hom.as.app b).toNatTrans.app ((rA.app b).toFunctor.obj ux) ≫
        (A.base.map.app b).toFunctor.map ((esA.hom.as.app b).toNatTrans.app ux) := by
    have h0 := congrArg (fun η => (η.hom.as.app b).toNatTrans.app ux) hAcoh
    change (f.app b).toFunctor.map ((exA.hom.as.app b).toNatTrans.app ux) ≫
        (A.chartComm.inv.as.app b).toNatTrans.app ux =
      𝟙 _ ≫ (θY1.hom.as.app b).toNatTrans.app ((rA.app b).toFunctor.obj ux) ≫
        𝟙 _ ≫ (A.base.map.app b).toFunctor.map ((esA.hom.as.app b).toNatTrans.app ux) at h0
    repeat erw [Category.id_comp] at h0
    exact h0
  have hφ1_pt :
      (f.app b).toFunctor.map ((e1.hom.as.app b).toNatTrans.app zx) ≫
        (e.hom.as.app b).toNatTrans.app ((πX'.app b).toFunctor.obj zx) ≫
        (h.app b).toFunctor.map ((θZ.hom.as.app b).toNatTrans.app zx) ≫
        (ep.inv.as.app b).toNatTrans.app ((πW.app b).toFunctor.obj zx) =
      (θY1.hom.as.app b).toNatTrans.app ((φ1.app b).toFunctor.obj zx) ≫
        (A.base.map.app b).toFunctor.map ((e2.hom.as.app b).toNatTrans.app zx) := by
    have h0 := congrArg (fun η => (η.as.app b).toNatTrans.app zx) hφ1_coh
    change (f.app b).toFunctor.map ((e1.hom.as.app b).toNatTrans.app zx) ≫
        𝟙 _ ≫ (e.hom.as.app b).toNatTrans.app ((πX'.app b).toFunctor.obj zx) ≫
        𝟙 _ ≫ (h.app b).toFunctor.map ((θZ.hom.as.app b).toNatTrans.app zx) ≫
        𝟙 _ ≫ (ep.inv.as.app b).toNatTrans.app ((πW.app b).toFunctor.obj zx) ≫ 𝟙 _ =
      𝟙 _ ≫ (θY1.hom.as.app b).toNatTrans.app ((φ1.app b).toFunctor.obj zx) ≫
        𝟙 _ ≫ (A.base.map.app b).toFunctor.map ((e2.hom.as.app b).toNatTrans.app zx) at h0
    repeat erw [Category.id_comp] at h0
    repeat erw [Category.comp_id] at h0
    exact h0
  have hnat_ep :
      (h.app b).toFunctor.map ((c.map.app b).toFunctor.map ((esB.hom.as.app b).toNatTrans.app x)) ≫
        (ep.inv.as.app b).toNatTrans.app
          (((SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor).app b).toFunctor.obj x) =
      (ep.inv.as.app b).toNatTrans.app ((πW.app b).toFunctor.obj zx) ≫
        (A.base.map.app b).toFunctor.map
          (((SchemeMap p : (schemeStack c.U).toSchPseudofunctor ⟶
            (schemeStack A.base.U).toSchPseudofunctor).app b).toFunctor.map
            ((esB.hom.as.app b).toNatTrans.app x)) :=
    (ep.inv.as.app b).toNatTrans.naturality ((esB.hom.as.app b).toNatTrans.app x)
  have hnat_θY1 :
      (f.app b).toFunctor.map ((π1A.app b).toFunctor.map ((γ1.hom.as.app b).toNatTrans.app x)) ≫
        (θY1.hom.as.app b).toNatTrans.app ((φ1.app b).toFunctor.obj zx) =
      (θY1.hom.as.app b).toNatTrans.app ((rA.app b).toFunctor.obj ux) ≫
        (A.base.map.app b).toFunctor.map
          ((π2A.app b).toFunctor.map ((γ1.hom.as.app b).toNatTrans.app x)) :=
    (θY1.hom.as.app b).toNatTrans.naturality ((γ1.hom.as.app b).toNatTrans.app x)
  have hAcoh_inv :
      (f.app b).toFunctor.map ((exA.inv.as.app b).toNatTrans.app ux) ≫
        (θY1.hom.as.app b).toNatTrans.app ((rA.app b).toFunctor.obj ux) =
      (A.chartComm.inv.as.app b).toNatTrans.app ux ≫
        (A.base.map.app b).toFunctor.map ((esA.inv.as.app b).toNatTrans.app ux) := by
    have hex : (exA.inv.as.app b).toNatTrans.app ux ≫ (exA.hom.as.app b).toNatTrans.app ux = 𝟙 _ :=
      congrArg (fun η => (η.as.app b).toNatTrans.app ux) exA.inv_hom_id
    have hes : (esA.hom.as.app b).toNatTrans.app ux ≫ (esA.inv.as.app b).toNatTrans.app ux = 𝟙 _ :=
      hthinU _ _ _ _
    have hstep1 :
        (θY1.hom.as.app b).toNatTrans.app ((rA.app b).toFunctor.obj ux) =
        ((θY1.hom.as.app b).toNatTrans.app ((rA.app b).toFunctor.obj ux) ≫
          (A.base.map.app b).toFunctor.map ((esA.hom.as.app b).toNatTrans.app ux)) ≫
          (A.base.map.app b).toFunctor.map ((esA.inv.as.app b).toNatTrans.app ux) := by
      rw [Category.assoc, ← (A.base.map.app b).toFunctor.map_comp, hes]
      erw [(A.base.map.app b).toFunctor.map_id, Category.comp_id]
    rw [hstep1, ← hAcoh_pt, ← Category.assoc, ← Category.assoc, ← (f.app b).toFunctor.map_comp,
      hex, (f.app b).toFunctor.map_id, Category.id_comp]
  change (((((f.app b).toFunctor.map
        ((exA.inv.as.app b).toNatTrans.app ux ≫ 𝟙 _ ≫
          (π1A.app b).toFunctor.map ((γ1.hom.as.app b).toNatTrans.app x) ≫
          𝟙 _ ≫ (e1.hom.as.app b).toNatTrans.app zx ≫ 𝟙 _) ≫
      ((𝟙 _ ≫ (e.hom.as.app b).toNatTrans.app ((πX'.app b).toFunctor.obj zx)) ≫ 𝟙 _)) ≫
      (h.app b).toFunctor.map
        (𝟙 _ ≫ (θZ.hom.as.app b).toNatTrans.app zx ≫ 𝟙 _ ≫
          (c.map.app b).toFunctor.map ((esB.hom.as.app b).toNatTrans.app x))) ≫
      ((𝟙 _ ≫ (ep.inv.as.app b).toNatTrans.app
        (((SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
          (schemeStack c.U).toSchPseudofunctor).app b).toFunctor.obj x)) ≫ 𝟙 _)) ≫
      (A.base.map.app b).toFunctor.map _) =
    (𝟙 _ ≫ (A.chartComm.inv.as.app b).toNatTrans.app ux) ≫ 𝟙 _
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  simp only [(f.app b).toFunctor.map_comp, (h.app b).toFunctor.map_comp, Category.assoc]
  rw [reassoc_of% hnat_ep, reassoc_of% hφ1_pt, reassoc_of% hnat_θY1, reassoc_of% hAcoh_inv]
  simp only [← (A.base.map.app b).toFunctor.map_comp]
  refine (congrArg (fun k => (A.chartComm.inv.as.app b).toNatTrans.app ux ≫
    (A.base.map.app b).toFunctor.map k) (hthinU _ _ _ (𝟙 _))).trans ?_
  erw [(A.base.map.app b).toFunctor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Coherence of the presentation map to `A'` over the identity square constructed from the
base-changed étale cover. -/
lemma relativeDmCotangent_mapA'_coherent
    {X' S' : StackInGroupoids.{u}}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A' : RelativeDmCotangentPresentation f')
    (c : SmoothAtlas S'.toSchPseudofunctor)
    (q : c.U ⟶ A'.base.U)
    (eq : (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
      (schemeStack A'.base.U).toSchPseudofunctor) ≫ A'.base.map ≅ c.map)
    {V : Scheme.{u}}
    (v0 : V ⟶ pullback A'.chartMap q)
    (t0 : (schemeStack (pullback A'.chartMap q)).toSchPseudofunctor ⟶
      (twoFibreProductStack f' c.map).toSchPseudofunctor)
    (et0X' : t0 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map ≅
      SchemeMap (pullback.fst A'.chartMap q) ≫ A'.source.map)
    (et0W : t0 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map ≅
      SchemeMap (pullback.snd A'.chartMap q))
    (ht0_coh :
      let T0 := pullback A'.chartMap q
      let fst0 := pullback.fst A'.chartMap q
      let snd0 := pullback.snd A'.chartMap q
      let chartCell0 : yoneda.map snd0 ≫ yoneda.map q =
          yoneda.map fst0 ≫ yoneda.map A'.chartMap := by
        simp only [← Functor.map_comp, fst0, snd0, pullback.condition]
      let d0 : (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor) ≫
          (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor) ≅
          (SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor) ≫
          (SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor) :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map snd0) (yoneda.map q)).symm ≪≫
          eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
            chartCell0) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp
            (yoneda.map fst0) (yoneda.map A'.chartMap)
      let θ0 : ((SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor) ≫ A'.source.map) ≫ f' ≅
          (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor) ≫ c.map :=
        (α_ (SchemeMap fst0) A'.source.map f') ≪≫
          Bicategory.whiskerLeftIso (SchemeMap fst0) A'.chartComm.symm ≪≫
          (α_ (SchemeMap fst0) (SchemeMap A'.chartMap) A'.base.map).symm ≪≫
          Bicategory.whiskerRightIso d0.symm A'.base.map ≪≫
          (α_ (SchemeMap snd0) (SchemeMap q) A'.base.map) ≪≫
          Bicategory.whiskerLeftIso (SchemeMap snd0) eq
      et0X'.hom ▷ f' ≫ θ0.hom =
        (α_ t0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map) f').hom ≫
          t0 ◁ (twoFibreProductComm.{u, u + 1} f' c.map).hom ≫
          (α_ t0 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map) c.map).inv ≫
          et0W.hom ▷ c.map) :
    let T0 := pullback A'.chartMap q
    let fst0 := pullback.fst A'.chartMap q
    let snd0 := pullback.snd A'.chartMap q
    let sv0 : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T0).toSchPseudofunctor :=
      SchemeMap v0
    let rB : (schemeStack V).toSchPseudofunctor ⟶
        (twoFibreProductStack f' c.map).toSchPseudofunctor := sv0 ≫ t0
    let πX' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map
    let πW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
    let θZ := twoFibreProductComm.{u, u + 1} f' c.map
    let m : V ⟶ c.U := v0 ≫ snd0
    let k2 : V ⟶ A'.source.U := v0 ≫ fst0
    let esB : rB ≫ πW ≅ SchemeMap m :=
      (α_ sv0 t0 πW) ≪≫ Bicategory.whiskerLeftIso sv0 et0W ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map v0) (yoneda.map snd0)).symm ≪≫
        eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          (yoneda.map_comp v0 snd0).symm)
    let BchartComm : (SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
        (schemeStack c.U).toSchPseudofunctor) ≫ c.map ≅ (rB ≫ πX') ≫ f' :=
      ((α_ rB πX' f') ≪≫ Bicategory.whiskerLeftIso rB θZ ≪≫
        (α_ rB πW c.map).symm ≪≫ Bicategory.whiskerRightIso esB c.map).symm
    let sourceComm : (SchemeMap k2 : (schemeStack V).toSchPseudofunctor ⟶
        (schemeStack A'.source.U).toSchPseudofunctor) ≫ A'.source.map ≅
        (rB ≫ πX') ≫ 𝟙 X'.toSchPseudofunctor :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          (yoneda.map_comp v0 fst0)) ▷ᵢ A'.source.map ≪≫
        (show HodgeAtoms.Stack.ofPresheafHom ((yoneda.map v0) ≫ (yoneda.map fst0)) ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map v0) ≫ HodgeAtoms.Stack.ofPresheafHom (yoneda.map fst0) from
          CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map v0) (yoneda.map fst0)) ▷ᵢ A'.source.map ≪≫
        (α_ sv0 (SchemeMap fst0) A'.source.map) ≪≫
        Bicategory.whiskerLeftIso sv0 et0X'.symm ≪≫
        (α_ sv0 t0 πX').symm ≪≫
        (ρ_ (rB ≫ πX')).symm
    let baseComm : (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
        (schemeStack A'.base.U).toSchPseudofunctor) ≫ A'.base.map ≅
        c.map ≫ 𝟙 S'.toSchPseudofunctor :=
      eq.trans (Bicategory.rightUnitor (a := (schemeStack c.U).toSchPseudofunctor)
        (b := S'.toSchPseudofunctor) c.map).symm
    let chartsComm : k2 ≫ A'.chartMap = m ≫ q := by
      simp only [k2, m, fst0, snd0, Category.assoc, pullback.condition]
    let chartCell : yoneda.map m ≫ yoneda.map q = yoneda.map k2 ≫ yoneda.map A'.chartMap := by
      simp only [← Functor.map_comp, chartsComm]
    let k : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack A'.source.U).toSchPseudofunctor :=
      SchemeMap k2
    let l : (schemeStack c.U).toSchPseudofunctor ⟶ (schemeStack A'.base.U).toSchPseudofunctor :=
      SchemeMap q
    let pA' : (schemeStack A'.source.U).toSchPseudofunctor ⟶ (schemeStack A'.base.U).toSchPseudofunctor :=
      SchemeMap A'.chartMap
    let qB : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
      SchemeMap m
    let d : qB ≫ l ≅ k ≫ pA' :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map m) (yoneda.map q)).symm ≪≫
        eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          chartCell) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map k2) (yoneda.map A'.chartMap)
    let src := A'.source.map
    let src' := rB ≫ πX'
    let tgt := A'.base.map
    let tgt' := c.map
    let eId := (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
      (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').symm
    let acrossSource := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sourceComm f'
    let a₁ := Bicategory.associator (B := SchPseudofunctor.{u}) src' (𝟙 X'.toSchPseudofunctor) f'
    let a₂ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) src' eId
    let a₃ := Bicategory.associator (B := SchPseudofunctor.{u}) src' f' (𝟙 S'.toSchPseudofunctor)
    let acrossStack := (a₁.trans a₂).trans a₃.symm
    let acrossPrime := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) BchartComm.symm (𝟙 S'.toSchPseudofunctor)
    let b₁ := Bicategory.associator (B := SchPseudofunctor.{u}) qB tgt' (𝟙 S'.toSchPseudofunctor)
    let b₂ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qB baseComm
    let b₃ := Bicategory.associator (B := SchPseudofunctor.{u}) qB l tgt
    let acrossBase := (b₁.trans b₂.symm).trans b₃.symm
    let acrossChart := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d tgt
    let c₁ := Bicategory.associator (B := SchPseudofunctor.{u}) k src f'
    let c₂ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k A'.chartComm
    let c₃ := Bicategory.associator (B := SchPseudofunctor.{u}) k pA' tgt
    let direct := (c₁.trans c₂.symm).trans c₃.symm
    (((acrossSource.trans acrossStack).trans acrossPrime).trans acrossBase).trans acrossChart =
      direct := by
  apply Iso.ext
  ext b x
  let T0 := pullback A'.chartMap q
  let fst0 := pullback.fst A'.chartMap q
  let snd0 := pullback.snd A'.chartMap q
  let sv0 : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T0).toSchPseudofunctor := SchemeMap v0
  let πX' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map
  let πW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
  let θZ := twoFibreProductComm.{u, u + 1} f' c.map
  let m : V ⟶ c.U := v0 ≫ snd0
  let k2 : V ⟶ A'.source.U := v0 ≫ fst0
  let chartCell0 : yoneda.map snd0 ≫ yoneda.map q = yoneda.map fst0 ≫ yoneda.map A'.chartMap := by
    simp only [← Functor.map_comp, fst0, snd0, pullback.condition]
  let d0 : (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
        (schemeStack c.U).toSchPseudofunctor) ≫
      (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
        (schemeStack A'.base.U).toSchPseudofunctor) ≅
      (SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
        (schemeStack A'.source.U).toSchPseudofunctor) ≫
      (SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
        (schemeStack A'.base.U).toSchPseudofunctor) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp
      (yoneda.map snd0) (yoneda.map q)).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        chartCell0) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map fst0) (yoneda.map A'.chartMap)
  have hthinU' : ∀ (y₁ y₂ : (schemeStack A'.base.U).toSchPseudofunctor.obj b)
      (α β : y₁ ⟶ y₂), α = β := fun y₁ y₂ α β => by
    let y₁' : ULift.{u + 1} (Discrete ((yoneda.obj A'.base.U).obj b.as)) := y₁
    let y₂' : ULift.{u + 1} (Discrete ((yoneda.obj A'.base.U).obj b.as)) := y₂
    exact Subsingleton.elim (α := y₁'.down ⟶ y₂'.down) α β
  let tx := (sv0.app b).toFunctor.obj x
  let u'x := ((SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
      (schemeStack A'.source.U).toSchPseudofunctor).app b).toFunctor.obj tx
  let wx := ((SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
      (schemeStack c.U).toSchPseudofunctor).app b).toFunctor.obj tx
  have ht0_pt :
      (f'.app b).toFunctor.map ((et0X'.hom.as.app b).toNatTrans.app tx) ≫
        (A'.chartComm.inv.as.app b).toNatTrans.app u'x ≫
        (A'.base.map.app b).toFunctor.map ((d0.inv.as.app b).toNatTrans.app tx) ≫
        (eq.hom.as.app b).toNatTrans.app wx =
      (θZ.hom.as.app b).toNatTrans.app ((t0.app b).toFunctor.obj tx) ≫
        (c.map.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app tx) := by
    have h0 := congrArg (fun η => (η.as.app b).toNatTrans.app tx) ht0_coh
    change (f'.app b).toFunctor.map ((et0X'.hom.as.app b).toNatTrans.app tx) ≫
        𝟙 _ ≫ (A'.chartComm.inv.as.app b).toNatTrans.app u'x ≫
        𝟙 _ ≫ (A'.base.map.app b).toFunctor.map ((d0.inv.as.app b).toNatTrans.app tx) ≫
        𝟙 _ ≫ (eq.hom.as.app b).toNatTrans.app wx =
      𝟙 _ ≫ (θZ.hom.as.app b).toNatTrans.app ((t0.app b).toFunctor.obj tx) ≫
        𝟙 _ ≫ (c.map.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app tx) at h0
    repeat erw [Category.id_comp] at h0
    exact h0
  let c0 : ((SchemeMap k2 : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack A'.source.U).toSchPseudofunctor).app b).toFunctor.obj x ⟶ u'x :=
    ((eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
      (yoneda.map_comp v0 fst0))).hom.as.app b).toNatTrans.app x ≫
    ((CategoryTheory.Pseudofunctor.ofPresheafMapComp
      (yoneda.map v0) (yoneda.map fst0)).hom.as.app b).toNatTrans.app x
  let c1 : wx ⟶ ((SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack c.U).toSchPseudofunctor).app b).toFunctor.obj x :=
    ((CategoryTheory.Pseudofunctor.ofPresheafMapComp
      (yoneda.map v0) (yoneda.map snd0)).inv.as.app b).toNatTrans.app x ≫
    ((eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
      (yoneda.map_comp v0 snd0).symm)).hom.as.app b).toNatTrans.app x
  have hnat_A' :
      (f'.app b).toFunctor.map ((A'.source.map.app b).toFunctor.map c0) ≫
        (A'.chartComm.inv.as.app b).toNatTrans.app u'x =
      (A'.chartComm.inv.as.app b).toNatTrans.app
          (((SchemeMap k2 : (schemeStack V).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor).app b).toFunctor.obj x) ≫
        (A'.base.map.app b).toFunctor.map
          (((SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor).app b).toFunctor.map c0) :=
    (A'.chartComm.inv.as.app b).toNatTrans.naturality c0
  have hnat_eq :
      (c.map.app b).toFunctor.map c1 ≫
        (eq.inv.as.app b).toNatTrans.app
          (((SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor).app b).toFunctor.obj x) =
      (eq.inv.as.app b).toNatTrans.app wx ≫
        (A'.base.map.app b).toFunctor.map
          (((SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor).app b).toFunctor.map c1) :=
    (eq.inv.as.app b).toNatTrans.naturality c1
  have ht0_inv :
      (f'.app b).toFunctor.map ((et0X'.inv.as.app b).toNatTrans.app tx) ≫
        (θZ.hom.as.app b).toNatTrans.app ((t0.app b).toFunctor.obj tx) ≫
        (c.map.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app tx) ≫
        (eq.inv.as.app b).toNatTrans.app wx =
      (A'.chartComm.inv.as.app b).toNatTrans.app u'x ≫
        (A'.base.map.app b).toFunctor.map ((d0.inv.as.app b).toNatTrans.app tx) := by
    have het0X' : (et0X'.inv.as.app b).toNatTrans.app tx ≫
        (et0X'.hom.as.app b).toNatTrans.app tx = 𝟙 _ :=
      congrArg (fun η => (η.as.app b).toNatTrans.app tx) et0X'.inv_hom_id
    have heq_id : (eq.hom.as.app b).toNatTrans.app wx ≫
        (eq.inv.as.app b).toNatTrans.app wx = 𝟙 _ :=
      congrArg (fun η => (η.as.app b).toNatTrans.app wx) eq.hom_inv_id
    rw [← Category.assoc ((θZ.hom.as.app b).toNatTrans.app ((t0.app b).toFunctor.obj tx)),
      ← ht0_pt]
    simp only [Category.assoc]
    rw [← Category.assoc ((f'.app b).toFunctor.map _), ← (f'.app b).toFunctor.map_comp,
      het0X', (f'.app b).toFunctor.map_id, Category.id_comp, heq_id]
    erw [Category.comp_id]
  change (((((f'.app b).toFunctor.map
        ((A'.source.map.app b).toFunctor.map
          (((eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
            (yoneda.map_comp v0 fst0))).hom.as.app b).toNatTrans.app x) ≫
          (A'.source.map.app b).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheafMapComp
            (yoneda.map v0) (yoneda.map fst0)).hom.as.app b).toNatTrans.app x) ≫
          𝟙 _ ≫ (et0X'.inv.as.app b).toNatTrans.app tx ≫ 𝟙 _ ≫ 𝟙 _) ≫
      ((𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _)) ≫
      (𝟙 _ ≫ (θZ.hom.as.app b).toNatTrans.app ((t0.app b).toFunctor.obj tx) ≫ 𝟙 _ ≫
        (c.map.app b).toFunctor.map
          (𝟙 _ ≫ (et0W.hom.as.app b).toNatTrans.app tx ≫
            ((CategoryTheory.Pseudofunctor.ofPresheafMapComp
              (yoneda.map v0) (yoneda.map snd0)).inv.as.app b).toNatTrans.app x ≫
            ((eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
              (yoneda.map_comp v0 snd0).symm)).hom.as.app b).toNatTrans.app x))) ≫
      ((𝟙 _ ≫ (𝟙 _ ≫ (eq.inv.as.app b).toNatTrans.app
        (((SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
          (schemeStack c.U).toSchPseudofunctor).app b).toFunctor.obj x))) ≫ 𝟙 _)) ≫
      (A'.base.map.app b).toFunctor.map _) =
    (𝟙 _ ≫ (A'.chartComm.inv.as.app b).toNatTrans.app
      (((SchemeMap k2 : (schemeStack V).toSchPseudofunctor ⟶
        (schemeStack A'.source.U).toSchPseudofunctor).app b).toFunctor.obj x)) ≫ 𝟙 _
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  simp only [(f'.app b).toFunctor.map_comp, Category.assoc]
  have hnat_A'' :
      (f'.app b).toFunctor.map
          ((A'.source.map.app b).toFunctor.map
            (((eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
              (yoneda.map_comp v0 fst0))).hom.as.app b).toNatTrans.app x)) ≫
        (f'.app b).toFunctor.map
          ((A'.source.map.app b).toFunctor.map
            (((CategoryTheory.Pseudofunctor.ofPresheafMapComp
              (yoneda.map v0) (yoneda.map fst0)).hom.as.app b).toNatTrans.app x)) ≫
        (A'.chartComm.inv.as.app b).toNatTrans.app u'x =
      (A'.chartComm.inv.as.app b).toNatTrans.app
          (((SchemeMap k2 : (schemeStack V).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor).app b).toFunctor.obj x) ≫
        (A'.base.map.app b).toFunctor.map
          (((SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor).app b).toFunctor.map c0) := by
    rw [← Category.assoc ((f'.app b).toFunctor.map _), ← (f'.app b).toFunctor.map_comp,
      ← (A'.source.map.app b).toFunctor.map_comp]
    exact hnat_A'
  have hnat_eq'' :
      (c.map.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app tx) ≫
        (eq.inv.as.app b).toNatTrans.app
          (((SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor).app b).toFunctor.obj x) =
      (c.map.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app tx) ≫
        (c.map.app b).toFunctor.map c1 ≫
        (eq.inv.as.app b).toNatTrans.app
          (((SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor).app b).toFunctor.obj x) := by
    have hc1 : c1 = 𝟙 _ := by
      let y₁' : ULift.{u + 1} (Discrete ((yoneda.obj c.U).obj b.as)) := wx
      let y₂' : ULift.{u + 1} (Discrete ((yoneda.obj c.U).obj b.as)) :=
        ((SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
          (schemeStack c.U).toSchPseudofunctor).app b).toFunctor.obj x
      exact Subsingleton.elim (α := y₁'.down ⟶ y₂'.down) c1 (𝟙 _)
    rw [hc1, (c.map.app b).toFunctor.map_id, Category.id_comp]
  rw [reassoc_of% hnat_eq'', reassoc_of% hnat_eq, reassoc_of% ht0_inv, reassoc_of% hnat_A'']
  simp only [← (A'.base.map.app b).toFunctor.map_comp]
  refine (congrArg (fun k => (A'.chartComm.inv.as.app b).toNatTrans.app
      (((SchemeMap k2 : (schemeStack V).toSchPseudofunctor ⟶
        (schemeStack A'.source.U).toSchPseudofunctor).app b).toFunctor.obj x) ≫
    (A'.base.map.app b).toFunctor.map k) (hthinU' _ _ _ (𝟙 _))).trans ?_
  erw [(A'.base.map.app b).toFunctor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison isomorphism `h_{fst0} ≫ rA' ≅ t0 ≫ φ2` between the two maps from the scheme
pullback `T0 = A'.source.U ×_{A'.base.U} c.U` into `X' ×_{S'} h_{A'.base.U}`, together with its
first-projection formula. -/
lemma pullbackEtaleCover_comparison
    {X' S' : StackInGroupoids.{u}}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A' : RelativeDmCotangentPresentation f')
    (c : SmoothAtlas S'.toSchPseudofunctor)
    (q : c.U ⟶ A'.base.U)
    (eq : (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
      (schemeStack A'.base.U).toSchPseudofunctor) ≫ A'.base.map ≅ c.map)
    (rA' : (schemeStack A'.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack f' A'.base.map).toSchPseudofunctor)
    (exA' : rA' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map ≅ A'.source.map)
    (esA' : rA' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map ≅ SchemeMap A'.chartMap)
    (hA'coh : Bicategory.whiskerRightIso exA' f' ≪≫ A'.chartComm.symm =
      Bicategory.associator rA' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map) f' ≪≫
        Bicategory.whiskerLeftIso rA' (twoFibreProductComm.{u, u + 1} f' A'.base.map) ≪≫
          (Bicategory.associator rA' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map) A'.base.map).symm ≪≫
            Bicategory.whiskerRightIso esA' A'.base.map)
    (t0 : (schemeStack (pullback A'.chartMap q)).toSchPseudofunctor ⟶
      (twoFibreProductStack f' c.map).toSchPseudofunctor)
    (et0X' : t0 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map ≅
      SchemeMap (pullback.fst A'.chartMap q) ≫ A'.source.map)
    (et0W : t0 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map ≅
      SchemeMap (pullback.snd A'.chartMap q))
    (ht0_coh :
      let T0 := pullback A'.chartMap q
      let fst0 := pullback.fst A'.chartMap q
      let snd0 := pullback.snd A'.chartMap q
      let chartCell0 : yoneda.map snd0 ≫ yoneda.map q =
          yoneda.map fst0 ≫ yoneda.map A'.chartMap := by
        simp only [← Functor.map_comp, fst0, snd0, pullback.condition]
      let d0 : (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor) ≫
          (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor) ≅
          (SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor) ≫
          (SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor) :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map snd0) (yoneda.map q)).symm ≪≫
          eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
            chartCell0) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp
            (yoneda.map fst0) (yoneda.map A'.chartMap)
      let θ0 : ((SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor) ≫ A'.source.map) ≫ f' ≅
          (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor) ≫ c.map :=
        (α_ (SchemeMap fst0) A'.source.map f') ≪≫
          Bicategory.whiskerLeftIso (SchemeMap fst0) A'.chartComm.symm ≪≫
          (α_ (SchemeMap fst0) (SchemeMap A'.chartMap) A'.base.map).symm ≪≫
          Bicategory.whiskerRightIso d0.symm A'.base.map ≪≫
          (α_ (SchemeMap snd0) (SchemeMap q) A'.base.map) ≪≫
          Bicategory.whiskerLeftIso (SchemeMap snd0) eq
      et0X'.hom ▷ f' ≫ θ0.hom =
        (α_ t0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map) f').hom ≫
          t0 ◁ (twoFibreProductComm.{u, u + 1} f' c.map).hom ≫
          (α_ t0 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map) c.map).inv ≫
          et0W.hom ▷ c.map)
    (φ2 : (twoFibreProductStack f' c.map).toSchPseudofunctor ⟶
      (twoFibreProductStack f' A'.base.map).toSchPseudofunctor)
    (e21 : φ2 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map)
    (e22 : φ2 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map ≫ SchemeMap q)
    (hφ2_coh :
      let πW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
      let θZ := twoFibreProductComm.{u, u + 1} f' c.map
      e21.hom ▷ f' ≫
          (θZ.hom ≫ πW ◁ eq.inv ≫ (α_ πW (SchemeMap q) A'.base.map).inv) =
        (α_ φ2 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map) f').hom ≫
          φ2 ◁ (twoFibreProductComm.{u, u + 1} f' A'.base.map).hom ≫
          (α_ φ2 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map) A'.base.map).inv ≫
          e22.hom ▷ A'.base.map) :
    let T0 := pullback A'.chartMap q
    let fst0 := pullback.fst A'.chartMap q
    let π1A' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map
    let sfst0 : (schemeStack T0).toSchPseudofunctor ⟶ (schemeStack A'.source.U).toSchPseudofunctor :=
      SchemeMap fst0
    ∃ σ : sfst0 ≫ rA' ≅ t0 ≫ φ2,
      σ.hom ▷ π1A' =
        ((α_ sfst0 rA' π1A') ≪≫ Bicategory.whiskerLeftIso sfst0 exA' ≪≫ et0X'.symm ≪≫
          Bicategory.whiskerLeftIso t0 e21.symm ≪≫ (α_ t0 φ2 π1A').symm).hom := by
  let T0 := pullback A'.chartMap q
  let fst0 := pullback.fst A'.chartMap q
  let snd0 := pullback.snd A'.chartMap q
  let πX' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map
  let πW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
  let θZ := twoFibreProductComm.{u, u + 1} f' c.map
  let π1A' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map
  let π2A' := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map
  let θY2 := twoFibreProductComm.{u, u + 1} f' A'.base.map
  let sfst0 : (schemeStack T0).toSchPseudofunctor ⟶ (schemeStack A'.source.U).toSchPseudofunctor :=
    SchemeMap fst0
  let ssnd0 : (schemeStack T0).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    SchemeMap snd0
  let sq : (schemeStack c.U).toSchPseudofunctor ⟶ (schemeStack A'.base.U).toSchPseudofunctor :=
    SchemeMap q
  let chartCell0 : yoneda.map snd0 ≫ yoneda.map q = yoneda.map fst0 ≫ yoneda.map A'.chartMap := by
    simp only [← Functor.map_comp, fst0, snd0, pullback.condition]
  let d0 : ssnd0 ≫ sq ≅ sfst0 ≫ SchemeMap A'.chartMap :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp
      (yoneda.map snd0) (yoneda.map q)).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        chartCell0) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map fst0) (yoneda.map A'.chartMap)
  let L₁ : (schemeStack T0).toSchPseudofunctor ⟶
      (twoFibreProductStack f' A'.base.map).toSchPseudofunctor := sfst0 ≫ rA'
  let L₂ : (schemeStack T0).toSchPseudofunctor ⟶
      (twoFibreProductStack f' A'.base.map).toSchPseudofunctor := t0 ≫ φ2
  let μA : L₁ ≫ π1A' ≅ L₂ ≫ π1A' :=
    (α_ sfst0 rA' π1A') ≪≫ Bicategory.whiskerLeftIso sfst0 exA' ≪≫ et0X'.symm ≪≫
      Bicategory.whiskerLeftIso t0 e21.symm ≪≫ (α_ t0 φ2 π1A').symm
  let μB : L₁ ≫ π2A' ≅ L₂ ≫ π2A' :=
    (α_ sfst0 rA' π2A') ≪≫ Bicategory.whiskerLeftIso sfst0 esA' ≪≫ d0.symm ≪≫
      Bicategory.whiskerRightIso et0W.symm sq ≪≫ (α_ t0 πW sq) ≪≫
      Bicategory.whiskerLeftIso t0 e22.symm ≪≫ (α_ t0 φ2 π2A').symm
  have hcompat :
      μA.hom ▷ f' ≫ (α_ L₂ π1A' f').hom ≫ L₂ ◁ θY2.hom ≫ (α_ L₂ π2A' A'.base.map).inv =
        (α_ L₁ π1A' f').hom ≫ L₁ ◁ θY2.hom ≫ (α_ L₁ π2A' A'.base.map).inv ≫
          μB.hom ▷ A'.base.map := by
    ext b x
    have hthinU' : ∀ (y₁ y₂ : (schemeStack A'.base.U).toSchPseudofunctor.obj b)
        (α β : y₁ ⟶ y₂), α = β := fun y₁ y₂ α β => by
      let y₁' : ULift.{u + 1} (Discrete ((yoneda.obj A'.base.U).obj b.as)) := y₁
      let y₂' : ULift.{u + 1} (Discrete ((yoneda.obj A'.base.U).obj b.as)) := y₂
      exact Subsingleton.elim (α := y₁'.down ⟶ y₂'.down) α β
    let u'x := (sfst0.app b).toFunctor.obj x
    let wx := (ssnd0.app b).toFunctor.obj x
    let zx := (t0.app b).toFunctor.obj x
    have hA'coh_pt :
        (f'.app b).toFunctor.map ((exA'.hom.as.app b).toNatTrans.app u'x) ≫
          (A'.chartComm.inv.as.app b).toNatTrans.app u'x =
        (θY2.hom.as.app b).toNatTrans.app ((rA'.app b).toFunctor.obj u'x) ≫
          (A'.base.map.app b).toFunctor.map ((esA'.hom.as.app b).toNatTrans.app u'x) := by
      have h0 := congrArg (fun η => (η.hom.as.app b).toNatTrans.app u'x) hA'coh
      change (f'.app b).toFunctor.map ((exA'.hom.as.app b).toNatTrans.app u'x) ≫
          (A'.chartComm.inv.as.app b).toNatTrans.app u'x =
        𝟙 _ ≫ (θY2.hom.as.app b).toNatTrans.app ((rA'.app b).toFunctor.obj u'x) ≫
          𝟙 _ ≫ (A'.base.map.app b).toFunctor.map ((esA'.hom.as.app b).toNatTrans.app u'x) at h0
      repeat erw [Category.id_comp] at h0
      exact h0
    have ht0_pt :
        (f'.app b).toFunctor.map ((et0X'.hom.as.app b).toNatTrans.app x) ≫
          (A'.chartComm.inv.as.app b).toNatTrans.app u'x ≫
          (A'.base.map.app b).toFunctor.map ((d0.inv.as.app b).toNatTrans.app x) ≫
          (eq.hom.as.app b).toNatTrans.app wx =
        (θZ.hom.as.app b).toNatTrans.app zx ≫
          (c.map.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app x) := by
      have h0 := congrArg (fun η => (η.as.app b).toNatTrans.app x) ht0_coh
      change (f'.app b).toFunctor.map ((et0X'.hom.as.app b).toNatTrans.app x) ≫
          𝟙 _ ≫ (A'.chartComm.inv.as.app b).toNatTrans.app u'x ≫
          𝟙 _ ≫ (A'.base.map.app b).toFunctor.map ((d0.inv.as.app b).toNatTrans.app x) ≫
          𝟙 _ ≫ (eq.hom.as.app b).toNatTrans.app wx =
        𝟙 _ ≫ (θZ.hom.as.app b).toNatTrans.app zx ≫
          𝟙 _ ≫ (c.map.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app x) at h0
      repeat erw [Category.id_comp] at h0
      exact h0
    have hφ2_pt :
        (f'.app b).toFunctor.map ((e21.hom.as.app b).toNatTrans.app zx) ≫
          (θZ.hom.as.app b).toNatTrans.app zx ≫
          (eq.inv.as.app b).toNatTrans.app ((πW.app b).toFunctor.obj zx) =
        (θY2.hom.as.app b).toNatTrans.app ((φ2.app b).toFunctor.obj zx) ≫
          (A'.base.map.app b).toFunctor.map ((e22.hom.as.app b).toNatTrans.app zx) := by
      have h0 := congrArg (fun η => (η.as.app b).toNatTrans.app zx) hφ2_coh
      change (f'.app b).toFunctor.map ((e21.hom.as.app b).toNatTrans.app zx) ≫
          (θZ.hom.as.app b).toNatTrans.app zx ≫
          (eq.inv.as.app b).toNatTrans.app ((πW.app b).toFunctor.obj zx) ≫ 𝟙 _ =
        𝟙 _ ≫ (θY2.hom.as.app b).toNatTrans.app ((φ2.app b).toFunctor.obj zx) ≫
          𝟙 _ ≫ (A'.base.map.app b).toFunctor.map ((e22.hom.as.app b).toNatTrans.app zx) at h0
      repeat erw [Category.id_comp] at h0
      repeat erw [Category.comp_id] at h0
      exact h0
    have hφ2_inv :
        (f'.app b).toFunctor.map ((e21.inv.as.app b).toNatTrans.app zx) ≫
          (θY2.hom.as.app b).toNatTrans.app ((φ2.app b).toFunctor.obj zx) =
        (θZ.hom.as.app b).toNatTrans.app zx ≫
          (eq.inv.as.app b).toNatTrans.app ((πW.app b).toFunctor.obj zx) ≫
          (A'.base.map.app b).toFunctor.map ((e22.inv.as.app b).toNatTrans.app zx) := by
      have he21 : (e21.inv.as.app b).toNatTrans.app zx ≫
          (e21.hom.as.app b).toNatTrans.app zx = 𝟙 _ :=
        congrArg (fun η => (η.as.app b).toNatTrans.app zx) e21.inv_hom_id
      have he22 : (e22.hom.as.app b).toNatTrans.app zx ≫
          (e22.inv.as.app b).toNatTrans.app zx = 𝟙 _ := hthinU' _ _ _ _
      have hstep :
          (θY2.hom.as.app b).toNatTrans.app ((φ2.app b).toFunctor.obj zx) =
          ((θY2.hom.as.app b).toNatTrans.app ((φ2.app b).toFunctor.obj zx) ≫
            (A'.base.map.app b).toFunctor.map ((e22.hom.as.app b).toNatTrans.app zx)) ≫
            (A'.base.map.app b).toFunctor.map ((e22.inv.as.app b).toNatTrans.app zx) := by
        rw [Category.assoc, ← (A'.base.map.app b).toFunctor.map_comp, he22]
        erw [(A'.base.map.app b).toFunctor.map_id, Category.comp_id]
      rw [hstep, ← hφ2_pt]
      simp only [Category.assoc]
      rw [← Category.assoc ((f'.app b).toFunctor.map _), ← (f'.app b).toFunctor.map_comp,
        he21, (f'.app b).toFunctor.map_id, Category.id_comp]
    have hnat_eq :
        (c.map.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app x) ≫
          (eq.inv.as.app b).toNatTrans.app wx =
        (eq.inv.as.app b).toNatTrans.app ((πW.app b).toFunctor.obj zx) ≫
          (A'.base.map.app b).toFunctor.map ((sq.app b).toFunctor.map
            ((et0W.hom.as.app b).toNatTrans.app x)) :=
      (eq.inv.as.app b).toNatTrans.naturality ((et0W.hom.as.app b).toNatTrans.app x)
    have hnat_eq_inv :
        (eq.inv.as.app b).toNatTrans.app ((πW.app b).toFunctor.obj zx) =
        (c.map.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app x) ≫
          (eq.inv.as.app b).toNatTrans.app wx ≫
          (A'.base.map.app b).toFunctor.map ((sq.app b).toFunctor.map
            ((et0W.inv.as.app b).toNatTrans.app x)) := by
      have hsq : (sq.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app x) ≫
          (sq.app b).toFunctor.map ((et0W.inv.as.app b).toNatTrans.app x) = 𝟙 _ := hthinU' _ _ _ _
      rw [← Category.assoc ((c.map.app b).toFunctor.map _), hnat_eq, Category.assoc,
        ← (A'.base.map.app b).toFunctor.map_comp, hsq]
      erw [(A'.base.map.app b).toFunctor.map_id, Category.comp_id]
    have ht0_inv :
        (f'.app b).toFunctor.map ((et0X'.inv.as.app b).toNatTrans.app x) ≫
          (θZ.hom.as.app b).toNatTrans.app zx ≫
          (c.map.app b).toFunctor.map ((et0W.hom.as.app b).toNatTrans.app x) ≫
          (eq.inv.as.app b).toNatTrans.app wx =
        (A'.chartComm.inv.as.app b).toNatTrans.app u'x ≫
          (A'.base.map.app b).toFunctor.map ((d0.inv.as.app b).toNatTrans.app x) := by
      have het0X' : (et0X'.inv.as.app b).toNatTrans.app x ≫
          (et0X'.hom.as.app b).toNatTrans.app x = 𝟙 _ :=
        congrArg (fun η => (η.as.app b).toNatTrans.app x) et0X'.inv_hom_id
      have heq_id : (eq.hom.as.app b).toNatTrans.app wx ≫
          (eq.inv.as.app b).toNatTrans.app wx = 𝟙 _ :=
        congrArg (fun η => (η.as.app b).toNatTrans.app wx) eq.hom_inv_id
      rw [← Category.assoc ((θZ.hom.as.app b).toNatTrans.app zx), ← ht0_pt]
      simp only [Category.assoc]
      rw [← Category.assoc ((f'.app b).toFunctor.map _), ← (f'.app b).toFunctor.map_comp,
        het0X', (f'.app b).toFunctor.map_id, Category.id_comp, heq_id]
      erw [Category.comp_id]
    change (f'.app b).toFunctor.map
          (𝟙 _ ≫ (exA'.hom.as.app b).toNatTrans.app u'x ≫
            (et0X'.inv.as.app b).toNatTrans.app x ≫
            (e21.inv.as.app b).toNatTrans.app zx ≫ 𝟙 _) ≫
        𝟙 _ ≫ (θY2.hom.as.app b).toNatTrans.app ((φ2.app b).toFunctor.obj zx) ≫ 𝟙 _ =
      𝟙 _ ≫ (θY2.hom.as.app b).toNatTrans.app ((rA'.app b).toFunctor.obj u'x) ≫ 𝟙 _ ≫
        (A'.base.map.app b).toFunctor.map _
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    simp only [(f'.app b).toFunctor.map_comp, Category.assoc]
    rw [hφ2_inv, hnat_eq_inv]
    simp only [Category.assoc]
    rw [reassoc_of% ht0_inv, reassoc_of% hA'coh_pt]
    simp only [← (A'.base.map.app b).toFunctor.map_comp]
    exact congrArg (fun k => (θY2.hom.as.app b).toNatTrans.app ((rA'.app b).toFunctor.obj u'x) ≫
      (A'.base.map.app b).toFunctor.map k) (hthinU' _ _ _ _)
  have hcompat_inv :
      μA.inv ▷ f' ≫ (α_ L₁ π1A' f').hom ≫ L₁ ◁ θY2.hom ≫ (α_ L₁ π2A' A'.base.map).inv =
        (α_ L₂ π1A' f').hom ≫ L₂ ◁ θY2.hom ≫ (α_ L₂ π2A' A'.base.map).inv ≫
          μB.inv ▷ A'.base.map := by
    have h1 := congrArg (fun k => (μA.inv ▷ f') ≫ k ≫ (μB.inv ▷ A'.base.map)) hcompat
    simp only [Category.assoc] at h1
    rw [← Category.assoc (μA.inv ▷ f') (μA.hom ▷ f'), ← Bicategory.comp_whiskerRight,
      Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp] at h1
    rw [← Bicategory.comp_whiskerRight, Iso.hom_inv_id, Bicategory.id_whiskerRight,
      Category.comp_id] at h1
    exact h1.symm
  obtain ⟨ν, ⟨hν1, hν2⟩, _⟩ :=
    (twoFibreProduct_universal f' A'.base.map (schemeStack T0).toSchPseudofunctor).2
      L₁ L₂ μA.hom μB.hom hcompat
  obtain ⟨ν', ⟨hν'1, hν'2⟩, _⟩ :=
    (twoFibreProduct_universal f' A'.base.map (schemeStack T0).toSchPseudofunctor).2
      L₂ L₁ μA.inv μB.inv hcompat_inv
  have hcomp1 : ν ≫ ν' = 𝟙 L₁ := by
    have huniq := ((twoFibreProduct_universal f' A'.base.map (schemeStack T0).toSchPseudofunctor).2
      L₁ L₁ (𝟙 (L₁ ≫ π1A')) (𝟙 (L₁ ≫ π2A')) (by
        rw [Bicategory.id_whiskerRight, Bicategory.id_whiskerRight,
          Category.id_comp, Category.comp_id])).choose_spec.2
    have hL : ν ≫ ν' = _ := huniq (ν ≫ ν') ⟨by
      rw [Bicategory.comp_whiskerRight, hν1, hν'1, Iso.hom_inv_id], by
      rw [Bicategory.comp_whiskerRight, hν2, hν'2, Iso.hom_inv_id]⟩
    have hR : 𝟙 L₁ = _ := huniq (𝟙 L₁) ⟨Bicategory.id_whiskerRight _ _,
      Bicategory.id_whiskerRight _ _⟩
    exact hL.trans hR.symm
  have hcomp2 : ν' ≫ ν = 𝟙 L₂ := by
    have huniq := ((twoFibreProduct_universal f' A'.base.map (schemeStack T0).toSchPseudofunctor).2
      L₂ L₂ (𝟙 (L₂ ≫ π1A')) (𝟙 (L₂ ≫ π2A')) (by
        rw [Bicategory.id_whiskerRight, Bicategory.id_whiskerRight,
          Category.id_comp, Category.comp_id])).choose_spec.2
    have hL : ν' ≫ ν = _ := huniq (ν' ≫ ν) ⟨by
      rw [Bicategory.comp_whiskerRight, hν'1, hν1, Iso.inv_hom_id], by
      rw [Bicategory.comp_whiskerRight, hν'2, hν2, Iso.inv_hom_id]⟩
    have hR : 𝟙 L₂ = _ := huniq (𝟙 L₂) ⟨Bicategory.id_whiskerRight _ _,
      Bicategory.id_whiskerRight _ _⟩
    exact hL.trans hR.symm
  exact ⟨⟨ν, ν', hcomp1, hcomp2⟩, hν1⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise essential surjectivity of the comparison functor from the 2-fibre product of `t0`
with `t` to the 2-fibre product of `rA'` with `t ≫ φ2`. -/
lemma pullbackEtaleCover_essSurj
    {X' S' : StackInGroupoids.{u}}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A' : RelativeDmCotangentPresentation f')
    (c : SmoothAtlas S'.toSchPseudofunctor)
    (q : c.U ⟶ A'.base.U)
    (eq : (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
      (schemeStack A'.base.U).toSchPseudofunctor) ≫ A'.base.map ≅ c.map)
    (rA' : (schemeStack A'.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack f' A'.base.map).toSchPseudofunctor)
    (exA' : rA' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map ≅ A'.source.map)
    (esA' : rA' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map ≅ SchemeMap A'.chartMap)
    (hA'coh : Bicategory.whiskerRightIso exA' f' ≪≫ A'.chartComm.symm =
      Bicategory.associator rA' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map) f' ≪≫
        Bicategory.whiskerLeftIso rA' (twoFibreProductComm.{u, u + 1} f' A'.base.map) ≪≫
          (Bicategory.associator rA' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map) A'.base.map).symm ≪≫
            Bicategory.whiskerRightIso esA' A'.base.map)
    (t0 : (schemeStack (pullback A'.chartMap q)).toSchPseudofunctor ⟶
      (twoFibreProductStack f' c.map).toSchPseudofunctor)
    (et0X' : t0 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map ≅
      SchemeMap (pullback.fst A'.chartMap q) ≫ A'.source.map)
    (et0W : t0 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map ≅
      SchemeMap (pullback.snd A'.chartMap q))
    (ht0_coh :
      let T0 := pullback A'.chartMap q
      let fst0 := pullback.fst A'.chartMap q
      let snd0 := pullback.snd A'.chartMap q
      let chartCell0 : yoneda.map snd0 ≫ yoneda.map q =
          yoneda.map fst0 ≫ yoneda.map A'.chartMap := by
        simp only [← Functor.map_comp, fst0, snd0, pullback.condition]
      let d0 : (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor) ≫
          (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor) ≅
          (SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor) ≫
          (SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor) :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map snd0) (yoneda.map q)).symm ≪≫
          eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
            chartCell0) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp
            (yoneda.map fst0) (yoneda.map A'.chartMap)
      let θ0 : ((SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor) ≫ A'.source.map) ≫ f' ≅
          (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor) ≫ c.map :=
        (α_ (SchemeMap fst0) A'.source.map f') ≪≫
          Bicategory.whiskerLeftIso (SchemeMap fst0) A'.chartComm.symm ≪≫
          (α_ (SchemeMap fst0) (SchemeMap A'.chartMap) A'.base.map).symm ≪≫
          Bicategory.whiskerRightIso d0.symm A'.base.map ≪≫
          (α_ (SchemeMap snd0) (SchemeMap q) A'.base.map) ≪≫
          Bicategory.whiskerLeftIso (SchemeMap snd0) eq
      et0X'.hom ▷ f' ≫ θ0.hom =
        (α_ t0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map) f').hom ≫
          t0 ◁ (twoFibreProductComm.{u, u + 1} f' c.map).hom ≫
          (α_ t0 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map) c.map).inv ≫
          et0W.hom ▷ c.map)
    (φ2 : (twoFibreProductStack f' c.map).toSchPseudofunctor ⟶
      (twoFibreProductStack f' A'.base.map).toSchPseudofunctor)
    (e21 : φ2 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map)
    (e22 : φ2 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map ≫ SchemeMap q)
    (hφ2_coh :
      let πW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
      let θZ := twoFibreProductComm.{u, u + 1} f' c.map
      e21.hom ▷ f' ≫
          (θZ.hom ≫ πW ◁ eq.inv ≫ (α_ πW (SchemeMap q) A'.base.map).inv) =
        (α_ φ2 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map) f').hom ≫
          φ2 ◁ (twoFibreProductComm.{u, u + 1} f' A'.base.map).hom ≫
          (α_ φ2 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map) A'.base.map).inv ≫
          e22.hom ▷ A'.base.map)
    (σ : (SchemeMap (pullback.fst A'.chartMap q) :
        (schemeStack (pullback A'.chartMap q)).toSchPseudofunctor ⟶
          (schemeStack A'.source.U).toSchPseudofunctor) ≫ rA' ≅ t0 ≫ φ2)
    (hσ1 : σ.hom ▷ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map =
      ((α_ (SchemeMap (pullback.fst A'.chartMap q)) rA'
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map)) ≪≫
        Bicategory.whiskerLeftIso (SchemeMap (pullback.fst A'.chartMap q)) exA' ≪≫ et0X'.symm ≪≫
        Bicategory.whiskerLeftIso t0 e21.symm ≪≫
        (α_ t0 φ2 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map)).symm).hom)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (twoFibreProductStack f' c.map).toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ)
    (y : CategoricalPullback (rA'.app ⟨b⟩).toFunctor ((t ≫ φ2).app ⟨b⟩).toFunctor) :
    ∃ x : CategoricalPullback (t0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor,
      Nonempty (({
        fst := ((SchemeMap (pullback.fst A'.chartMap q) :
          (schemeStack (pullback A'.chartMap q)).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor).app ⟨b⟩).toFunctor.obj x.fst
        snd := x.snd
        iso :=
          (Cat.Hom.toNatIso
            ((TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u, u + 1}
                (⟨b⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) :
              SchPseudofunctor.{u} ⥤ᵖ Cat.{u, u + 1}).map₂Iso σ)).app x.fst ≪≫
          (φ2.app ⟨b⟩).toFunctor.mapIso x.iso
      } : CategoricalPullback (rA'.app ⟨b⟩).toFunctor ((t ≫ φ2).app ⟨b⟩).toFunctor) ≅ y) := by
  let T0 : Scheme.{u} := pullback A'.chartMap q
  let fst0 : T0 ⟶ A'.source.U := pullback.fst A'.chartMap q
  let snd0 : T0 ⟶ c.U := pullback.snd A'.chartMap q
  let π1A' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map
  let sfst0 : (schemeStack T0).toSchPseudofunctor ⟶ (schemeStack A'.source.U).toSchPseudofunctor :=
    SchemeMap fst0
  let ssnd0 : (schemeStack T0).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    SchemeMap snd0
  let sq : (schemeStack c.U).toSchPseudofunctor ⟶ (schemeStack A'.base.U).toSchPseudofunctor :=
    SchemeMap q
  let chartCell0 : yoneda.map snd0 ≫ yoneda.map q = yoneda.map fst0 ≫ yoneda.map A'.chartMap := by
    simp only [← Functor.map_comp, fst0, snd0, pullback.condition]
  let d0 : ssnd0 ≫ sq ≅ sfst0 ≫ SchemeMap A'.chartMap :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp
      (yoneda.map snd0) (yoneda.map q)).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        chartCell0) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map fst0) (yoneda.map A'.chartMap)
  have thinS : ∀ (W : Scheme.{u}) (b' : Scheme.{u}ᵒᵖ)
      (x₁ y₁ : (schemeStack W).toSchPseudofunctor.obj ⟨b'⟩) (α β : x₁ ⟶ y₁), α = β :=
    fun W b' x₁ y₁ α β => by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj W).obj b')) := x₁
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj W).obj b')) := y₁
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  let u' := y.fst
  let z := y.snd
  let tz := (t.app ⟨b⟩).toFunctor.obj z
  let w_z : b.unop ⟶ c.U := tz.snd.down.as
  have hcomm : u'.down.as ≫ A'.chartMap = w_z ≫ q := by
    have h1 : ((SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
        (schemeStack A'.base.U).toSchPseudofunctor).app ⟨b⟩).toFunctor.obj u' ⟶
        (sq.app ⟨b⟩).toFunctor.obj tz.snd :=
      (esA'.inv.as.app ⟨b⟩).toNatTrans.app u' ≫ y.iso.hom.snd ≫
        (e22.hom.as.app ⟨b⟩).toNatTrans.app tz
    exact hom_eq (yoneda.obj A'.base.U) h1
  let w0_hom : b.unop ⟶ T0 := pullback.lift u'.down.as w_z hcomm
  let w0 : (schemeStack T0).toSchPseudofunctor.obj ⟨b⟩ := ULift.up (Discrete.mk w0_hom)
  have heq_u' : (sfst0.app ⟨b⟩).toFunctor.obj w0 = u' := by
    change ULift.up (Discrete.mk (pullback.lift u'.down.as w_z hcomm ≫ fst0)) = u'
    rw [pullback.lift_fst]; rfl
  have heq_wz : (ssnd0.app ⟨b⟩).toFunctor.obj w0 = tz.snd := by
    change ULift.up (Discrete.mk (pullback.lift u'.down.as w_z hcomm ≫ snd0)) = tz.snd
    rw [pullback.lift_snd]; rfl
  let mkCompIso : ∀ {F₁ F₂ : SchPseudofunctor.{u}} {p₁ p₂ : F₁ ⟶ F₂} (α : p₁ ≅ p₂)
      (a : F₁.obj ⟨b⟩), (p₁.app ⟨b⟩).toFunctor.obj a ≅ (p₂.app ⟨b⟩).toFunctor.obj a :=
    fun α a =>
      (Cat.Hom.toNatIso
        ((TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u, u + 1}
            (⟨b⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) :
          SchPseudofunctor.{u} ⥤ᵖ Cat.{u, u + 1}).map₂Iso α)).app a
  let δ_fst : ((t0.app ⟨b⟩).toFunctor.obj w0).fst ≅ tz.fst :=
    mkCompIso et0X' w0 ≪≫
      (A'.source.map.app ⟨b⟩).toFunctor.mapIso (eqToIso heq_u') ≪≫
      (mkCompIso exA' u').symm ≪≫
      (π1A'.app ⟨b⟩).toFunctor.mapIso y.iso ≪≫
      mkCompIso e21 tz
  let δ_snd : ((t0.app ⟨b⟩).toFunctor.obj w0).snd ≅ tz.snd :=
    mkCompIso et0W w0 ≪≫ eqToIso heq_wz
  have hδ_w : (f'.app ⟨b⟩).toFunctor.map δ_fst.hom ≫ tz.iso.hom =
      ((t0.app ⟨b⟩).toFunctor.obj w0).iso.hom ≫ (c.map.app ⟨b⟩).toFunctor.map δ_snd.hom := by
    have ht0_pt :
        (f'.app ⟨b⟩).toFunctor.map ((et0X'.hom.as.app ⟨b⟩).toNatTrans.app w0) ≫
          (A'.chartComm.inv.as.app ⟨b⟩).toNatTrans.app ((sfst0.app ⟨b⟩).toFunctor.obj w0) ≫
          (A'.base.map.app ⟨b⟩).toFunctor.map ((d0.inv.as.app ⟨b⟩).toNatTrans.app w0) ≫
          (eq.hom.as.app ⟨b⟩).toNatTrans.app ((ssnd0.app ⟨b⟩).toFunctor.obj w0) =
        ((t0.app ⟨b⟩).toFunctor.obj w0).iso.hom ≫
          (c.map.app ⟨b⟩).toFunctor.map ((et0W.hom.as.app ⟨b⟩).toNatTrans.app w0) := by
      have h0 := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w0) ht0_coh
      change (f'.app ⟨b⟩).toFunctor.map ((et0X'.hom.as.app ⟨b⟩).toNatTrans.app w0) ≫
          𝟙 _ ≫ (A'.chartComm.inv.as.app ⟨b⟩).toNatTrans.app ((sfst0.app ⟨b⟩).toFunctor.obj w0) ≫
          𝟙 _ ≫ (A'.base.map.app ⟨b⟩).toFunctor.map ((d0.inv.as.app ⟨b⟩).toNatTrans.app w0) ≫
          𝟙 _ ≫ (eq.hom.as.app ⟨b⟩).toNatTrans.app ((ssnd0.app ⟨b⟩).toFunctor.obj w0) =
        𝟙 _ ≫ ((t0.app ⟨b⟩).toFunctor.obj w0).iso.hom ≫
          𝟙 _ ≫ (c.map.app ⟨b⟩).toFunctor.map ((et0W.hom.as.app ⟨b⟩).toNatTrans.app w0) at h0
      repeat erw [Category.id_comp] at h0
      exact h0
    have hA'coh_pt :
        (f'.app ⟨b⟩).toFunctor.map ((exA'.hom.as.app ⟨b⟩).toNatTrans.app u') ≫
          (A'.chartComm.inv.as.app ⟨b⟩).toNatTrans.app u' =
        ((rA'.app ⟨b⟩).toFunctor.obj u').iso.hom ≫
          (A'.base.map.app ⟨b⟩).toFunctor.map ((esA'.hom.as.app ⟨b⟩).toNatTrans.app u') := by
      have h0 := congrArg (fun η => (η.hom.as.app ⟨b⟩).toNatTrans.app u') hA'coh
      change (f'.app ⟨b⟩).toFunctor.map ((exA'.hom.as.app ⟨b⟩).toNatTrans.app u') ≫
          (A'.chartComm.inv.as.app ⟨b⟩).toNatTrans.app u' =
        𝟙 _ ≫ ((rA'.app ⟨b⟩).toFunctor.obj u').iso.hom ≫
          𝟙 _ ≫ (A'.base.map.app ⟨b⟩).toFunctor.map ((esA'.hom.as.app ⟨b⟩).toNatTrans.app u') at h0
      repeat erw [Category.id_comp] at h0
      exact h0
    have hA'coh_inv :
        (f'.app ⟨b⟩).toFunctor.map ((exA'.inv.as.app ⟨b⟩).toNatTrans.app u') ≫
          ((rA'.app ⟨b⟩).toFunctor.obj u').iso.hom =
        (A'.chartComm.inv.as.app ⟨b⟩).toNatTrans.app u' ≫
          (A'.base.map.app ⟨b⟩).toFunctor.map ((esA'.inv.as.app ⟨b⟩).toNatTrans.app u') := by
      have hex : (exA'.inv.as.app ⟨b⟩).toNatTrans.app u' ≫
          (exA'.hom.as.app ⟨b⟩).toNatTrans.app u' = 𝟙 _ :=
        congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app u') exA'.inv_hom_id
      have hes : (esA'.hom.as.app ⟨b⟩).toNatTrans.app u' ≫
          (esA'.inv.as.app ⟨b⟩).toNatTrans.app u' = 𝟙 _ := thinS A'.base.U b _ _ _ _
      have hstep : ((rA'.app ⟨b⟩).toFunctor.obj u').iso.hom =
          (((rA'.app ⟨b⟩).toFunctor.obj u').iso.hom ≫
            (A'.base.map.app ⟨b⟩).toFunctor.map ((esA'.hom.as.app ⟨b⟩).toNatTrans.app u')) ≫
          (A'.base.map.app ⟨b⟩).toFunctor.map ((esA'.inv.as.app ⟨b⟩).toNatTrans.app u') := by
        rw [Category.assoc, ← (A'.base.map.app ⟨b⟩).toFunctor.map_comp, hes]
        erw [(A'.base.map.app ⟨b⟩).toFunctor.map_id, Category.comp_id]
      rw [hstep, ← hA'coh_pt, ← Category.assoc, ← Category.assoc,
        ← (f'.app ⟨b⟩).toFunctor.map_comp, hex, (f'.app ⟨b⟩).toFunctor.map_id,
        Category.id_comp]
    have hφ2_pt :
        (f'.app ⟨b⟩).toFunctor.map ((e21.hom.as.app ⟨b⟩).toNatTrans.app tz) ≫
          tz.iso.hom ≫ (eq.inv.as.app ⟨b⟩).toNatTrans.app tz.snd =
        ((φ2.app ⟨b⟩).toFunctor.obj tz).iso.hom ≫
          (A'.base.map.app ⟨b⟩).toFunctor.map ((e22.hom.as.app ⟨b⟩).toNatTrans.app tz) := by
      have h0 := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app tz) hφ2_coh
      change (f'.app ⟨b⟩).toFunctor.map ((e21.hom.as.app ⟨b⟩).toNatTrans.app tz) ≫
          tz.iso.hom ≫ (eq.inv.as.app ⟨b⟩).toNatTrans.app tz.snd ≫ 𝟙 _ =
        𝟙 _ ≫ ((φ2.app ⟨b⟩).toFunctor.obj tz).iso.hom ≫
          𝟙 _ ≫ (A'.base.map.app ⟨b⟩).toFunctor.map ((e22.hom.as.app ⟨b⟩).toNatTrans.app tz) at h0
      repeat erw [Category.id_comp] at h0
      repeat erw [Category.comp_id] at h0
      exact h0
    have hφ2_eq :
        (f'.app ⟨b⟩).toFunctor.map ((e21.hom.as.app ⟨b⟩).toNatTrans.app tz) ≫ tz.iso.hom =
        ((φ2.app ⟨b⟩).toFunctor.obj tz).iso.hom ≫
          (A'.base.map.app ⟨b⟩).toFunctor.map ((e22.hom.as.app ⟨b⟩).toNatTrans.app tz) ≫
          (eq.hom.as.app ⟨b⟩).toNatTrans.app tz.snd := by
      have heq_id : (eq.inv.as.app ⟨b⟩).toNatTrans.app tz.snd ≫
          (eq.hom.as.app ⟨b⟩).toNatTrans.app tz.snd = 𝟙 _ :=
        congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app tz.snd) eq.inv_hom_id
      have h1 := congrArg (· ≫ (eq.hom.as.app ⟨b⟩).toNatTrans.app tz.snd) hφ2_pt
      simp only [Category.assoc, heq_id] at h1
      erw [Category.comp_id] at h1
      exact h1
    have hnat_u' :
        (f'.app ⟨b⟩).toFunctor.map ((A'.source.map.app ⟨b⟩).toFunctor.map (eqToHom heq_u')) ≫
          (A'.chartComm.inv.as.app ⟨b⟩).toNatTrans.app u' =
        (A'.chartComm.inv.as.app ⟨b⟩).toNatTrans.app ((sfst0.app ⟨b⟩).toFunctor.obj w0) ≫
          (A'.base.map.app ⟨b⟩).toFunctor.map
            (((SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
              (schemeStack A'.base.U).toSchPseudofunctor).app ⟨b⟩).toFunctor.map
              (eqToHom heq_u')) :=
      (A'.chartComm.inv.as.app ⟨b⟩).toNatTrans.naturality (eqToHom heq_u')
    have hnat_wz :
        (A'.base.map.app ⟨b⟩).toFunctor.map ((sq.app ⟨b⟩).toFunctor.map (eqToHom heq_wz)) ≫
          (eq.hom.as.app ⟨b⟩).toNatTrans.app tz.snd =
        (eq.hom.as.app ⟨b⟩).toNatTrans.app ((ssnd0.app ⟨b⟩).toFunctor.obj w0) ≫
          (c.map.app ⟨b⟩).toFunctor.map (eqToHom heq_wz) :=
      (eq.hom.as.app ⟨b⟩).toNatTrans.naturality (eqToHom heq_wz)
    have hyw :
        (f'.app ⟨b⟩).toFunctor.map y.iso.hom.fst ≫ ((φ2.app ⟨b⟩).toFunctor.obj tz).iso.hom =
        ((rA'.app ⟨b⟩).toFunctor.obj u').iso.hom ≫
          (A'.base.map.app ⟨b⟩).toFunctor.map y.iso.hom.snd := y.iso.hom.w
    change (f'.app ⟨b⟩).toFunctor.map ((et0X'.hom.as.app ⟨b⟩).toNatTrans.app w0 ≫
          (A'.source.map.app ⟨b⟩).toFunctor.map (eqToHom heq_u') ≫
          (exA'.inv.as.app ⟨b⟩).toNatTrans.app u' ≫
          y.iso.hom.fst ≫ (e21.hom.as.app ⟨b⟩).toNatTrans.app tz) ≫ tz.iso.hom =
        ((t0.app ⟨b⟩).toFunctor.obj w0).iso.hom ≫
          (c.map.app ⟨b⟩).toFunctor.map ((et0W.hom.as.app ⟨b⟩).toNatTrans.app w0 ≫
            eqToHom heq_wz)
    simp only [(f'.app ⟨b⟩).toFunctor.map_comp, (c.map.app ⟨b⟩).toFunctor.map_comp,
      Category.assoc]
    rw [hφ2_eq, reassoc_of% hyw, reassoc_of% hA'coh_inv, reassoc_of% hnat_u']
    rw [← Category.assoc ((A'.base.map.app ⟨b⟩).toFunctor.map _),
      ← Category.assoc ((A'.base.map.app ⟨b⟩).toFunctor.map _)]
    simp only [← (A'.base.map.app ⟨b⟩).toFunctor.map_comp]
    rw [← Category.assoc ((A'.base.map.app ⟨b⟩).toFunctor.map _),
      ← (A'.base.map.app ⟨b⟩).toFunctor.map_comp]
    have hbase_eq :
        (((SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
          (schemeStack A'.base.U).toSchPseudofunctor).app ⟨b⟩).toFunctor.map (eqToHom heq_u') ≫
          (esA'.inv.as.app ⟨b⟩).toNatTrans.app u') ≫
          (y.iso.hom.snd ≫ (e22.hom.as.app ⟨b⟩).toNatTrans.app tz) =
        (d0.inv.as.app ⟨b⟩).toNatTrans.app w0 ≫
          (sq.app ⟨b⟩).toFunctor.map (eqToHom heq_wz) := thinS A'.base.U b _ _ _ _
    rw [hbase_eq, (A'.base.map.app ⟨b⟩).toFunctor.map_comp, Category.assoc,
      hnat_wz, ← Category.assoc ((A'.base.map.app ⟨b⟩).toFunctor.map _),
      ← Category.assoc ((A'.chartComm.inv.as.app ⟨b⟩).toNatTrans.app _),
      ← Category.assoc ((f'.app ⟨b⟩).toFunctor.map _)]
    have hstep_t0 :
        (f'.app ⟨b⟩).toFunctor.map ((et0X'.hom.as.app ⟨b⟩).toNatTrans.app w0) ≫
          ((A'.chartComm.inv.as.app ⟨b⟩).toNatTrans.app ((sfst0.app ⟨b⟩).toFunctor.obj w0) ≫
            (A'.base.map.app ⟨b⟩).toFunctor.map ((d0.inv.as.app ⟨b⟩).toNatTrans.app w0) ≫
            (eq.hom.as.app ⟨b⟩).toNatTrans.app ((ssnd0.app ⟨b⟩).toFunctor.obj w0)) ≫
          (c.map.app ⟨b⟩).toFunctor.map (eqToHom heq_wz) =
        ((t0.app ⟨b⟩).toFunctor.obj w0).iso.hom ≫
          (c.map.app ⟨b⟩).toFunctor.map ((et0W.hom.as.app ⟨b⟩).toNatTrans.app w0) ≫
          (c.map.app ⟨b⟩).toFunctor.map (eqToHom heq_wz) := by
      rw [← Category.assoc ((f'.app ⟨b⟩).toFunctor.map _), ht0_pt, Category.assoc]
    simpa only [Category.assoc] using hstep_t0
  let δ : (t0.app ⟨b⟩).toFunctor.obj w0 ≅ tz := CategoricalPullback.mkIso δ_fst δ_snd hδ_w
  refine ⟨⟨w0, z, δ⟩, ⟨CategoricalPullback.mkIso (eqToIso heq_u') (Iso.refl z) ?_⟩⟩
  change (rA'.app ⟨b⟩).toFunctor.map (eqToHom heq_u') ≫ y.iso.hom =
    ((σ.hom.as.app ⟨b⟩).toNatTrans.app w0 ≫ (φ2.app ⟨b⟩).toFunctor.map δ.hom) ≫
      ((t ≫ φ2).app ⟨b⟩).toFunctor.map (𝟙 z)
  rw [((t ≫ φ2).app ⟨b⟩).toFunctor.map_id]
  erw [Category.comp_id]
  apply CategoricalPullback.hom_ext
  · have hσ1_pt :
        ((σ.hom.as.app ⟨b⟩).toNatTrans.app w0).fst =
        (exA'.hom.as.app ⟨b⟩).toNatTrans.app ((sfst0.app ⟨b⟩).toFunctor.obj w0) ≫
          (et0X'.inv.as.app ⟨b⟩).toNatTrans.app w0 ≫
          (e21.inv.as.app ⟨b⟩).toNatTrans.app ((t0.app ⟨b⟩).toFunctor.obj w0) := by
      have h0 := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w0) hσ1
      change ((σ.hom.as.app ⟨b⟩).toNatTrans.app w0).fst =
        𝟙 _ ≫ (exA'.hom.as.app ⟨b⟩).toNatTrans.app ((sfst0.app ⟨b⟩).toFunctor.obj w0) ≫
          (et0X'.inv.as.app ⟨b⟩).toNatTrans.app w0 ≫
          (e21.inv.as.app ⟨b⟩).toNatTrans.app ((t0.app ⟨b⟩).toFunctor.obj w0) ≫ 𝟙 _ at h0
      repeat erw [Category.id_comp] at h0
      repeat erw [Category.comp_id] at h0
      exact h0
    have hnat_e21 :
        (e21.inv.as.app ⟨b⟩).toNatTrans.app ((t0.app ⟨b⟩).toFunctor.obj w0) ≫
          ((φ2.app ⟨b⟩).toFunctor.map δ.hom).fst =
        δ.hom.fst ≫ (e21.inv.as.app ⟨b⟩).toNatTrans.app tz :=
      ((e21.inv.as.app ⟨b⟩).toNatTrans.naturality δ.hom).symm
    have hnat_exA' :
        ((rA'.app ⟨b⟩).toFunctor.map (eqToHom heq_u')).fst ≫
          (exA'.hom.as.app ⟨b⟩).toNatTrans.app u' =
        (exA'.hom.as.app ⟨b⟩).toNatTrans.app ((sfst0.app ⟨b⟩).toFunctor.obj w0) ≫
          (A'.source.map.app ⟨b⟩).toFunctor.map (eqToHom heq_u') :=
      (exA'.hom.as.app ⟨b⟩).toNatTrans.naturality (eqToHom heq_u')
    have het0X' : (et0X'.inv.as.app ⟨b⟩).toNatTrans.app w0 ≫
        (et0X'.hom.as.app ⟨b⟩).toNatTrans.app w0 = 𝟙 _ :=
      congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w0) et0X'.inv_hom_id
    have he21 : (e21.hom.as.app ⟨b⟩).toNatTrans.app tz ≫
        (e21.inv.as.app ⟨b⟩).toNatTrans.app tz = 𝟙 _ :=
      congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app tz) e21.hom_inv_id
    have hexA' : (exA'.hom.as.app ⟨b⟩).toNatTrans.app u' ≫
        (exA'.inv.as.app ⟨b⟩).toNatTrans.app u' = 𝟙 _ :=
      congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app u') exA'.hom_inv_id
    change ((rA'.app ⟨b⟩).toFunctor.map (eqToHom heq_u')).fst ≫ y.iso.hom.fst =
      ((σ.hom.as.app ⟨b⟩).toNatTrans.app w0).fst ≫ ((φ2.app ⟨b⟩).toFunctor.map δ.hom).fst
    rw [hσ1_pt, Category.assoc, Category.assoc, hnat_e21]
    change _ = (exA'.hom.as.app ⟨b⟩).toNatTrans.app ((sfst0.app ⟨b⟩).toFunctor.obj w0) ≫
      (et0X'.inv.as.app ⟨b⟩).toNatTrans.app w0 ≫
      ((et0X'.hom.as.app ⟨b⟩).toNatTrans.app w0 ≫
        (A'.source.map.app ⟨b⟩).toFunctor.map (eqToHom heq_u') ≫
        (exA'.inv.as.app ⟨b⟩).toNatTrans.app u' ≫
        y.iso.hom.fst ≫ (e21.hom.as.app ⟨b⟩).toNatTrans.app tz) ≫
      (e21.inv.as.app ⟨b⟩).toNatTrans.app tz
    simp only [Category.assoc]
    rw [reassoc_of% het0X', he21]
    erw [Category.comp_id]
    rw [← Category.assoc ((exA'.hom.as.app ⟨b⟩).toNatTrans.app _),
      ← hnat_exA', Category.assoc, reassoc_of% hexA']
  · exact thinS A'.base.U b _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the étale cover `rA'` along `φ2 : X' ×_{S'} h_W ⟶ X' ×_{S'} h_{A'.base.U}`
shows that `t0 : h_{T0} ⟶ X' ×_{S'} h_W` inherits any representability property `P` of `rA'`. -/
lemma pullbackEtaleCover_isRepresentableWith
    {X' S' : StackInGroupoids.{u}}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A' : RelativeDmCotangentPresentation f')
    (c : SmoothAtlas S'.toSchPseudofunctor)
    (q : c.U ⟶ A'.base.U)
    (eq : (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
      (schemeStack A'.base.U).toSchPseudofunctor) ≫ A'.base.map ≅ c.map)
    (rA' : (schemeStack A'.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack f' A'.base.map).toSchPseudofunctor)
    (exA' : rA' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map ≅ A'.source.map)
    (esA' : rA' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map ≅ SchemeMap A'.chartMap)
    (hA'coh : Bicategory.whiskerRightIso exA' f' ≪≫ A'.chartComm.symm =
      Bicategory.associator rA' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map) f' ≪≫
        Bicategory.whiskerLeftIso rA' (twoFibreProductComm.{u, u + 1} f' A'.base.map) ≪≫
          (Bicategory.associator rA' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map) A'.base.map).symm ≪≫
            Bicategory.whiskerRightIso esA' A'.base.map)
    (t0 : (schemeStack (pullback A'.chartMap q)).toSchPseudofunctor ⟶
      (twoFibreProductStack f' c.map).toSchPseudofunctor)
    (et0X' : t0 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map ≅
      SchemeMap (pullback.fst A'.chartMap q) ≫ A'.source.map)
    (et0W : t0 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map ≅
      SchemeMap (pullback.snd A'.chartMap q))
    (ht0_coh :
      let T0 := pullback A'.chartMap q
      let fst0 := pullback.fst A'.chartMap q
      let snd0 := pullback.snd A'.chartMap q
      let chartCell0 : yoneda.map snd0 ≫ yoneda.map q =
          yoneda.map fst0 ≫ yoneda.map A'.chartMap := by
        simp only [← Functor.map_comp, fst0, snd0, pullback.condition]
      let d0 : (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor) ≫
          (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor) ≅
          (SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor) ≫
          (SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
            (schemeStack A'.base.U).toSchPseudofunctor) :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map snd0) (yoneda.map q)).symm ≪≫
          eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
            chartCell0) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp
            (yoneda.map fst0) (yoneda.map A'.chartMap)
      let θ0 : ((SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack A'.source.U).toSchPseudofunctor) ≫ A'.source.map) ≫ f' ≅
          (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
            (schemeStack c.U).toSchPseudofunctor) ≫ c.map :=
        (α_ (SchemeMap fst0) A'.source.map f') ≪≫
          Bicategory.whiskerLeftIso (SchemeMap fst0) A'.chartComm.symm ≪≫
          (α_ (SchemeMap fst0) (SchemeMap A'.chartMap) A'.base.map).symm ≪≫
          Bicategory.whiskerRightIso d0.symm A'.base.map ≪≫
          (α_ (SchemeMap snd0) (SchemeMap q) A'.base.map) ≪≫
          Bicategory.whiskerLeftIso (SchemeMap snd0) eq
      et0X'.hom ▷ f' ≫ θ0.hom =
        (α_ t0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map) f').hom ≫
          t0 ◁ (twoFibreProductComm.{u, u + 1} f' c.map).hom ≫
          (α_ t0 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map) c.map).inv ≫
          et0W.hom ▷ c.map)
    (φ2 : (twoFibreProductStack f' c.map).toSchPseudofunctor ⟶
      (twoFibreProductStack f' A'.base.map).toSchPseudofunctor)
    (e21 : φ2 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map)
    (e22 : φ2 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map ≫ SchemeMap q)
    (hφ2_coh :
      let πW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
      let θZ := twoFibreProductComm.{u, u + 1} f' c.map
      e21.hom ▷ f' ≫
          (θZ.hom ≫ πW ◁ eq.inv ≫ (α_ πW (SchemeMap q) A'.base.map).inv) =
        (α_ φ2 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map) f').hom ≫
          φ2 ◁ (twoFibreProductComm.{u, u + 1} f' A'.base.map).hom ≫
          (α_ φ2 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' A'.base.map) A'.base.map).inv ≫
          e22.hom ▷ A'.base.map)
    (σ : (SchemeMap (pullback.fst A'.chartMap q) :
        (schemeStack (pullback A'.chartMap q)).toSchPseudofunctor ⟶
          (schemeStack A'.source.U).toSchPseudofunctor) ≫ rA' ≅ t0 ≫ φ2)
    (hσ1 : σ.hom ▷ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map =
      ((α_ (SchemeMap (pullback.fst A'.chartMap q)) rA'
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map)) ≪≫
        Bicategory.whiskerLeftIso (SchemeMap (pullback.fst A'.chartMap q)) exA' ≪≫ et0X'.symm ≪≫
        Bicategory.whiskerLeftIso t0 e21.symm ≪≫
        (α_ t0 φ2 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map)).symm).hom)
    {P : BaseHomProperty.{u}} (hrA' : IsRepresentableWith P rA') :
    IsRepresentableWith P t0 := by
  let Z : StackInGroupoids.{u} := twoFibreProductStack f' c.map
  let Y2 : StackInGroupoids.{u} := twoFibreProductStack f' A'.base.map
  let T0 : Scheme.{u} := pullback A'.chartMap q
  let fst0 : T0 ⟶ A'.source.U := pullback.fst A'.chartMap q
  let snd0 : T0 ⟶ c.U := pullback.snd A'.chartMap q
  let πW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
  let θZ := twoFibreProductComm.{u, u + 1} f' c.map
  let π1A' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' A'.base.map
  let θY2 := twoFibreProductComm.{u, u + 1} f' A'.base.map
  let sfst0 : (schemeStack T0).toSchPseudofunctor ⟶ (schemeStack A'.source.U).toSchPseudofunctor :=
    SchemeMap fst0
  let ssnd0 : (schemeStack T0).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    SchemeMap snd0
  let sq : (schemeStack c.U).toSchPseudofunctor ⟶ (schemeStack A'.base.U).toSchPseudofunctor :=
    SchemeMap q
  let chartCell0 : yoneda.map snd0 ≫ yoneda.map q = yoneda.map fst0 ≫ yoneda.map A'.chartMap := by
    simp only [← Functor.map_comp, fst0, snd0, pullback.condition]
  let d0 : ssnd0 ≫ sq ≅ sfst0 ≫ SchemeMap A'.chartMap :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp
      (yoneda.map snd0) (yoneda.map q)).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        chartCell0) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map fst0) (yoneda.map A'.chartMap)
  refine ⟨(schemeStack T0).isGroupoid, Z.isGroupoid, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hrA'.2.2 T (t ≫ φ2)
  have thinS : ∀ (W : Scheme.{u}) (b : Scheme.{u}ᵒᵖ)
      (x y : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩) (α β : x ⟶ y), α = β :=
    fun W b x y α β => by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj W).obj b)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj W).obj b)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  have thinCP1 : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : CategoricalPullback (t0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (k l : x ⟶ y), k = l := fun b _ _ k l =>
    CategoricalPullback.hom_ext (thinS T0 b _ _ k.fst l.fst) (thinS T b _ _ k.snd l.snd)
  have thinCP2 : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : CategoricalPullback (rA'.app ⟨b⟩).toFunctor ((t ≫ φ2).app ⟨b⟩).toFunctor)
      (k l : x ⟶ y), k = l := fun b _ _ k l =>
    CategoricalPullback.hom_ext (thinS A'.source.U b _ _ k.fst l.fst) (thinS T b _ _ k.snd l.snd)
  let σIso (b : Scheme.{u}ᵒᵖ) (w0 : (schemeStack T0).toSchPseudofunctor.obj ⟨b⟩) :
      (rA'.app ⟨b⟩).toFunctor.obj ((sfst0.app ⟨b⟩).toFunctor.obj w0) ≅
        (φ2.app ⟨b⟩).toFunctor.obj ((t0.app ⟨b⟩).toFunctor.obj w0) :=
    (Cat.Hom.toNatIso
      ((TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u, u + 1}
          (⟨b⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        SchPseudofunctor.{u} ⥤ᵖ Cat.{u, u + 1}).map₂Iso σ)).app w0
  let G (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (t0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (rA'.app ⟨b⟩).toFunctor ((t ≫ φ2).app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        { fst := (sfst0.app ⟨b⟩).toFunctor.obj x.fst
          snd := x.snd
          iso := σIso b x.fst ≪≫ (φ2.app ⟨b⟩).toFunctor.mapIso x.iso }
      map := fun {x y} k =>
        { fst := (sfst0.app ⟨b⟩).toFunctor.map k.fst
          snd := k.snd
          w := by
            have hnat : (rA'.app ⟨b⟩).toFunctor.map ((sfst0.app ⟨b⟩).toFunctor.map k.fst) ≫
                (σ.hom.as.app ⟨b⟩).toNatTrans.app y.fst =
              (σ.hom.as.app ⟨b⟩).toNatTrans.app x.fst ≫
                (φ2.app ⟨b⟩).toFunctor.map ((t0.app ⟨b⟩).toFunctor.map k.fst) :=
              (σ.hom.as.app ⟨b⟩).toNatTrans.naturality k.fst
            change (rA'.app ⟨b⟩).toFunctor.map ((sfst0.app ⟨b⟩).toFunctor.map k.fst) ≫
                (σ.hom.as.app ⟨b⟩).toNatTrans.app y.fst ≫
                (φ2.app ⟨b⟩).toFunctor.map y.iso.hom =
              ((σ.hom.as.app ⟨b⟩).toNatTrans.app x.fst ≫
                (φ2.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
                (φ2.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
            rw [← Category.assoc, hnat, Category.assoc, Category.assoc,
              ← (φ2.app ⟨b⟩).toFunctor.map_comp, ← (φ2.app ⟨b⟩).toFunctor.map_comp, k.w] }
      map_id := fun _ => thinCP2 b _ _ _ _
      map_comp := fun _ _ => thinCP2 b _ _ _ _ }
  have hG : ∀ b, (G b).IsEquivalence := fun b => by
    have : (G b).Faithful := ⟨fun _ => thinCP1 b _ _ _ _⟩
    have : (G b).Full := ⟨fun {x y} m => by
      have hfst : x.fst.down.as ≫ fst0 = y.fst.down.as ≫ fst0 :=
        hom_eq (yoneda.obj A'.source.U) m.fst
      have hz : x.snd.down.as = y.snd.down.as := hom_eq (yoneda.obj T) m.snd
      have hsnd : x.fst.down.as ≫ snd0 = y.fst.down.as ≫ snd0 := by
        have h1 : ((ssnd0.app ⟨b⟩).toFunctor.obj x.fst) ⟶ ((ssnd0.app ⟨b⟩).toFunctor.obj y.fst) :=
          (et0W.inv.as.app ⟨b⟩).toNatTrans.app x.fst ≫ x.iso.hom.snd ≫
            ((t.app ⟨b⟩).toFunctor.map m.snd).snd ≫ y.iso.inv.snd ≫
            (et0W.hom.as.app ⟨b⟩).toNatTrans.app y.fst
        exact hom_eq (yoneda.obj c.U) h1
      have hxy_fst : x.fst = y.fst := by
        rcases x with ⟨⟨⟨xf⟩⟩, xs, xi⟩; rcases y with ⟨⟨⟨yf⟩⟩, ys, yi⟩
        dsimp at hfst hsnd
        exact congrArg (fun z => ULift.up (Discrete.mk z)) (pullback.hom_ext hfst hsnd)
      have hxy_snd : x.snd = y.snd := by
        rcases x with ⟨xf, ⟨⟨xs⟩⟩, xi⟩; rcases y with ⟨yf, ⟨⟨ys⟩⟩, yi⟩
        dsimp at hz
        exact congrArg (fun z => ULift.up (Discrete.mk z)) hz
      rcases x with ⟨xf, xs, xi⟩; rcases y with ⟨yf, ys, yi⟩
      dsimp at hxy_fst hxy_snd; subst hxy_fst; subst hxy_snd
      have hφ2_eq : (φ2.app ⟨b⟩).toFunctor.map yi.hom = (φ2.app ⟨b⟩).toFunctor.map xi.hom := by
        have mw := m.w
        have hmf : m.fst = 𝟙 _ := thinS A'.source.U b _ _ _ _
        have hms : m.snd = 𝟙 _ := thinS T b _ _ _ _
        rw [hmf, hms, (rA'.app ⟨b⟩).toFunctor.map_id, ((t ≫ φ2).app ⟨b⟩).toFunctor.map_id,
          Category.id_comp, Category.comp_id] at mw
        change (σIso b xf).hom ≫ (φ2.app ⟨b⟩).toFunctor.map yi.hom =
          (σIso b xf).hom ≫ (φ2.app ⟨b⟩).toFunctor.map xi.hom at mw
        have h1 := congrArg ((σIso b xf).inv ≫ ·) mw
        simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h1
      have hiso_eq : yi.hom = xi.hom := by
        apply CategoricalPullback.hom_ext
        · have hnat1 := (e21.hom.as.app ⟨b⟩).toNatTrans.naturality yi.hom
          have hnat2 := (e21.hom.as.app ⟨b⟩).toNatTrans.naturality xi.hom
          have hfst_eq : ((φ2.app ⟨b⟩).toFunctor.map yi.hom).fst =
              ((φ2.app ⟨b⟩).toFunctor.map xi.hom).fst := congrArg (fun k => k.fst) hφ2_eq
          have he21 : (e21.inv.as.app ⟨b⟩).toNatTrans.app ((t0.app ⟨b⟩).toFunctor.obj xf) ≫
              (e21.hom.as.app ⟨b⟩).toNatTrans.app ((t0.app ⟨b⟩).toFunctor.obj xf) = 𝟙 _ :=
            congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app ((t0.app ⟨b⟩).toFunctor.obj xf))
              e21.inv_hom_id
          have hcancel : (e21.hom.as.app ⟨b⟩).toNatTrans.app ((t0.app ⟨b⟩).toFunctor.obj xf) ≫
              yi.hom.fst =
            (e21.hom.as.app ⟨b⟩).toNatTrans.app ((t0.app ⟨b⟩).toFunctor.obj xf) ≫ xi.hom.fst := by
            calc _ = ((φ2.app ⟨b⟩).toFunctor.map yi.hom).fst ≫
                    (e21.hom.as.app ⟨b⟩).toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj xs) := hnat1.symm
              _ = ((φ2.app ⟨b⟩).toFunctor.map xi.hom).fst ≫
                    (e21.hom.as.app ⟨b⟩).toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj xs) := by
                    rw [hfst_eq]
              _ = _ := hnat2
          calc yi.hom.fst = 𝟙 _ ≫ yi.hom.fst := (Category.id_comp _).symm
            _ = (e21.inv.as.app ⟨b⟩).toNatTrans.app _ ≫
                  (e21.hom.as.app ⟨b⟩).toNatTrans.app _ ≫ yi.hom.fst := by
                  rw [← Category.assoc, he21]; rfl
            _ = (e21.inv.as.app ⟨b⟩).toNatTrans.app _ ≫
                  (e21.hom.as.app ⟨b⟩).toNatTrans.app _ ≫ xi.hom.fst := by rw [hcancel]
            _ = xi.hom.fst := by rw [← Category.assoc, he21]; exact Category.id_comp _
        · exact thinS c.U b _ _ _ _
      refine ⟨⟨𝟙 xf, 𝟙 xs, ?_⟩, thinCP2 b _ _ _ _⟩
      rw [(t0.app ⟨b⟩).toFunctor.map_id, (t.app ⟨b⟩).toFunctor.map_id,
        Category.id_comp, Category.comp_id, hiso_eq]⟩
    have : (G b).EssSurj := ⟨fun y =>
      pullbackEtaleCover_essSurj A' c q eq rA' exA' esA' hA'coh t0 et0X' et0W ht0_coh
        φ2 e21 e22 hφ2_coh σ hσ1 t b y⟩
    exact {}
  have hnatG : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} t0 t).map u.toLoc).toFunctor ⋙ G b' ≅
        G b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} rA' (t ≫ φ2)).map u.toLoc).toFunctor := by
    intro b b' u
    have heq_assoc : ∀ x : CategoricalPullback (t0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor,
        (sfst0.app ⟨b'⟩).toFunctor.obj (((schemeStack T0).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) =
          ((schemeStack A'.source.U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
            ((sfst0.app ⟨b⟩).toFunctor.obj x.fst) := fun x => by
      change ULift.up (Discrete.mk ((u.unop ≫ x.fst.down.as) ≫ fst0)) =
        ULift.up (Discrete.mk (u.unop ≫ (x.fst.down.as ≫ fst0)))
      rw [Category.assoc]
    refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso
      (eqToIso (heq_assoc x))
      (Iso.refl _)
      (by
        have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} rA' (t ≫ φ2) u ((G b).obj x)
        have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} t0 t u x
        have hσ_nat := congrArg (fun η => η.toNatTrans.app x.fst) (σ.hom.as.naturality u.toLoc)
        have hcomp1 := Pseudofunctor.StrongTrans.comp_naturality_hom_app sfst0 rA' u.toLoc x.fst
        have hcomp2 := Pseudofunctor.StrongTrans.comp_naturality_hom_app t0 φ2 u.toLoc x.fst
        have hcomp3 := Pseudofunctor.StrongTrans.comp_naturality_hom_app t φ2 u.toLoc x.snd
        have hinv3 := Cat.Hom.hom_inv_id_toNatTrans_app ((t ≫ φ2).naturality u.toLoc) x.snd
        have hnat_φ2 := (φ2.naturality u.toLoc).hom.toNatTrans.naturality x.iso.hom
        dsimp only [Functor.comp_obj, Iso.refl_hom, eqToIso.hom]
        rw [((t ≫ φ2).app ⟨b'⟩).toFunctor.map_id, Category.comp_id, h1]
        dsimp only [G, Iso.trans_hom, Functor.mapIso_hom, σIso]
        rw [h2]
        simp only [(φ2.app ⟨b'⟩).toFunctor.map_comp,
          ((twoFibreProductStack f' A'.base.map).toSchPseudofunctor.map u.toLoc).toFunctor.map_comp,
          Category.assoc]
        change (rA'.app ⟨b'⟩).toFunctor.map (eqToHom (heq_assoc x)) ≫
            (rA'.naturality u.toLoc).hom.toNatTrans.app ((sfst0.app ⟨b⟩).toFunctor.obj x.fst) ≫
            (Y2.toSchPseudofunctor.map u.toLoc).toFunctor.map ((σ.hom.as.app ⟨b⟩).toNatTrans.app x.fst) ≫
            (Y2.toSchPseudofunctor.map u.toLoc).toFunctor.map ((φ2.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
            ((t ≫ φ2).naturality u.toLoc).inv.toNatTrans.app x.snd =
          (σ.hom.as.app ⟨b'⟩).toNatTrans.app (((schemeStack T0).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫
            (φ2.app ⟨b'⟩).toFunctor.map ((t0.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
            (φ2.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
            (φ2.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app x.snd)
        have hLHS1 : (rA'.app ⟨b'⟩).toFunctor.map (eqToHom (heq_assoc x)) ≫
            (rA'.naturality u.toLoc).hom.toNatTrans.app ((sfst0.app ⟨b⟩).toFunctor.obj x.fst) =
            ((sfst0 ≫ rA').naturality u.toLoc).hom.toNatTrans.app x.fst := by
          rw [hcomp1]
          congr 2
        have hσ_nat' :
            (σ.hom.as.app ⟨b'⟩).toNatTrans.app (((schemeStack T0).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫
              ((t0 ≫ φ2).naturality u.toLoc).hom.toNatTrans.app x.fst =
            ((sfst0 ≫ rA').naturality u.toLoc).hom.toNatTrans.app x.fst ≫
              (Y2.toSchPseudofunctor.map u.toLoc).toFunctor.map ((σ.hom.as.app ⟨b⟩).toNatTrans.app x.fst) :=
          hσ_nat
        have hφ2_inv_t :
            (φ2.naturality u.toLoc).hom.toNatTrans.app ((t0.app ⟨b⟩).toFunctor.obj x.fst) ≫
              (Y2.toSchPseudofunctor.map u.toLoc).toFunctor.map ((φ2.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
              ((t ≫ φ2).naturality u.toLoc).inv.toNatTrans.app x.snd =
            (φ2.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
              (φ2.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
          have hnat_φ2' :
              (φ2.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
                (φ2.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) =
              (φ2.naturality u.toLoc).hom.toNatTrans.app ((t0.app ⟨b⟩).toFunctor.obj x.fst) ≫
                (Y2.toSchPseudofunctor.map u.toLoc).toFunctor.map ((φ2.app ⟨b⟩).toFunctor.map x.iso.hom) :=
            hnat_φ2
          rw [← Category.assoc ((φ2.naturality u.toLoc).hom.toNatTrans.app _), ← hnat_φ2',
            Category.assoc]
          congr 1
          have hstep :
              (φ2.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app x.snd) ≫
                ((t ≫ φ2).naturality u.toLoc).hom.toNatTrans.app x.snd =
              (φ2.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) := by
            rw [hcomp3, ← Category.assoc, ← (φ2.app ⟨b'⟩).toFunctor.map_comp,
              Cat.Hom.inv_hom_id_toNatTrans_app, (φ2.app ⟨b'⟩).toFunctor.map_id, Category.id_comp]
          rw [← hstep, Category.assoc, hinv3]
          erw [Category.comp_id]
        rw [← Category.assoc ((rA'.app ⟨b'⟩).toFunctor.map _), hLHS1,
          ← Category.assoc (((sfst0 ≫ rA').naturality u.toLoc).hom.toNatTrans.app _), ← hσ_nat',
          Category.assoc, hcomp2, Category.assoc, hφ2_inv_t])) (fun _ => thinCP2 b' _ _ _ _)
  let E (b : Scheme.{u}ᵒᵖ) :=
    let := hG b
    (G b).asEquivalence
  let hnatInv : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} rA' (t ≫ φ2)).map u.toLoc).toFunctor ⋙ (E b').inverse ≅
        (E b).inverse ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} t0 t).map u.toLoc).toFunctor := fun {b b'} u =>
    NatIso.ofComponents (fun x =>
      ((E b').inverse.mapIso
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} rA' (t ≫ φ2)).map u.toLoc).toFunctor.mapIso
          ((E b).counitIso.app x).symm) ≪≫
        (E b').inverse.mapIso ((hnatG u).symm.app ((E b).inverse.obj x)) ≪≫
        (E b').unitIso.symm.app
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} t0 t).map u.toLoc).toFunctor.obj ((E b).inverse.obj x))))
      (fun _ => thinCP1 b' _ _ _ _)
  let R' : SpaceRep t0 t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ (E b).inverse
      isEquivalence := fun b => by
        let := R.isEquivalence b
        exact Functor.isEquivalence_trans _ _
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (E b').inverse ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (hnatInv u) ≪≫
          (Functor.associator _ _ _).symm }
  have htoBase : R'.toBase = R.toBase := by
    ext b x
    exact hom_eq (yoneda.obj T)
      ((E b).counitIso.app ((R.equiv b).obj (ULift.up (Discrete.mk x)))).hom.snd
  exact ⟨R', htoBase.symm ▸ hR⟩


end HodgeAtoms.Stack
