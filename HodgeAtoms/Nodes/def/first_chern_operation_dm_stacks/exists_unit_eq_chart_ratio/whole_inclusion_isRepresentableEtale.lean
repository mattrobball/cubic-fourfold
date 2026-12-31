module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "exists_unit_eq_chart_ratio.whole_inclusion_isRepresentableEtale"]
theorem whole_inclusion_isRepresentableEtale
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left ∧
    IsRepresentableWith (HoldsViaSome @Etale)
      (a.sourceWhole.W.lift (Pseudofunctor.StrongTrans.id a.source.X.toSchPseudofunctor)
        (fun T w => by rw [a.source_is_whole]; trivial)) := by
  let ι : StackInGroupoids.Hom a.sourceWhole.W.toStack a.source.X :=
    (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left
  let invI : StackInGroupoids.Hom a.source.X a.sourceWhole.W.toStack :=
    a.sourceWhole.W.lift (Pseudofunctor.StrongTrans.id a.source.X.toSchPseudofunctor)
      (fun T w => by rw [a.source_is_whole]; trivial)
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : a.source.X.toSchPseudofunctor.obj T),
      a.sourceWhole.W.objects.prop T w := fun T w => by
    rw [a.source_is_whole]; trivial
  constructor
  · refine ⟨fun T => a.sourceWhole.W.toStack.isGroupoid T,
      fun T => a.source.X.isGroupoid T, fun T t => ?_⟩
    let t' : (schemeStack T).toSchPseudofunctor.StrongTrans a.source.X.toSchPseudofunctor := t
    have hsub : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) (f g : x ⟶ y), f = g := by
      intro b x y f g
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) f g
    let R : SpaceRep ι t' :=
      { space := yoneda.obj T
        isAlgebraicSpace := (AlgSpace.ofScheme.obj T).property
        equiv := fun b =>
          { obj := fun x =>
              ⟨⟨(t'.app ⟨b⟩).toFunctor.obj x, hmem ⟨b⟩ ((t'.app ⟨b⟩).toFunctor.obj x)⟩, x, Iso.refl _⟩
            map := fun {x y} f =>
              ⟨ObjectProperty.homMk ((t'.app ⟨b⟩).toFunctor.map f), f, by
                change (t'.app ⟨b⟩).toFunctor.map f ≫ 𝟙 _ = 𝟙 _ ≫ (t'.app ⟨b⟩).toFunctor.map f
                simp⟩
            map_id := fun x => by
              apply CategoricalPullback.hom_ext
              · exact ObjectProperty.hom_ext _ ((t'.app ⟨b⟩).toFunctor.map_id x)
              · rfl
            map_comp := fun f g => by
              apply CategoricalPullback.hom_ext
              · exact ObjectProperty.hom_ext _ ((t'.app ⟨b⟩).toFunctor.map_comp f g)
              · rfl }
        isEquivalence := fun b =>
          { faithful := ⟨fun {x y} f g _ => hsub b x y f g⟩
            full := ⟨fun {x y} φ => ⟨φ.snd, by
              apply CategoricalPullback.hom_ext
              · apply ObjectProperty.hom_ext
                have hw : φ.fst.hom ≫ 𝟙 _ = 𝟙 _ ≫ (t'.app ⟨b⟩).toFunctor.map φ.snd := φ.w
                rw [Category.comp_id, Category.id_comp] at hw
                exact hw.symm
              · rfl⟩⟩
            essSurj := ⟨fun c => ⟨c.snd, ⟨
              { hom := ⟨ObjectProperty.homMk c.iso.inv, 𝟙 c.snd, by
                  change c.iso.inv ≫ c.iso.hom = 𝟙 _ ≫ (t'.app ⟨b⟩).toFunctor.map (𝟙 c.snd)
                  rw [c.iso.inv_hom_id, (t'.app ⟨b⟩).toFunctor.map_id, Category.id_comp]⟩
                inv := ⟨ObjectProperty.homMk c.iso.hom, 𝟙 c.snd, by
                  change c.iso.hom ≫ 𝟙 _ = c.iso.hom ≫ (t'.app ⟨b⟩).toFunctor.map (𝟙 c.snd)
                  rw [(t'.app ⟨b⟩).toFunctor.map_id, Category.comp_id]⟩
                hom_inv_id := by
                  apply CategoricalPullback.hom_ext
                  · apply ObjectProperty.hom_ext
                    exact c.iso.inv_hom_id
                  · exact hsub b _ _ _ _
                inv_hom_id := by
                  apply CategoricalPullback.hom_ext
                  · apply ObjectProperty.hom_ext
                    exact c.iso.hom_inv_id
                  · exact hsub b _ _ _ _ }⟩⟩⟩ }
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun x =>
              let xS : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := x
              let fx : a.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨b⟩ :=
                ⟨(t'.app ⟨b⟩).toFunctor.obj xS, hmem ⟨b⟩ ((t'.app ⟨b⟩).toFunctor.obj xS)⟩
              let α : (t'.app ⟨b'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj xS) ⟶
                  (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj xS) :=
                (Cat.Hom.toNatIso (t'.naturality u.toLoc)).hom.app xS
              let αi : (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj xS) ⟶
                  (t'.app ⟨b'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj xS) :=
                (Cat.Hom.toNatIso (t'.naturality u.toLoc)).inv.app xS
              let β : ((a.sourceWhole.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.obj fx).obj ⟶
                  (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj xS) :=
                (Cat.Hom.toNatIso (ι.naturality u.toLoc)).hom.app fx
              let βi : (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj xS) ⟶
                  ((a.sourceWhole.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.obj fx).obj :=
                (Cat.Hom.toNatIso (ι.naturality u.toLoc)).inv.app fx
              have hα : α ≫ αi = 𝟙 _ :=
                congrFun (congrArg NatTrans.app (Cat.Hom.toNatIso (t'.naturality u.toLoc)).hom_inv_id) xS
              have hαi : αi ≫ α = 𝟙 _ :=
                congrFun (congrArg NatTrans.app (Cat.Hom.toNatIso (t'.naturality u.toLoc)).inv_hom_id) xS
              have hβi : βi ≫ β = 𝟙 _ :=
                congrFun (congrArg NatTrans.app (Cat.Hom.toNatIso (ι.naturality u.toLoc)).inv_hom_id) fx
              have hβ : β ≫ βi = 𝟙 _ :=
                congrFun (congrArg NatTrans.app (Cat.Hom.toNatIso (ι.naturality u.toLoc)).hom_inv_id) fx
              { hom :=
                  ⟨ObjectProperty.homMk (α ≫ βi), 𝟙 _, by
                    change (α ≫ βi) ≫ (β ≫
                        (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫ αi) =
                      𝟙 _ ≫ (t'.app ⟨b'⟩).toFunctor.map (𝟙 _)
                    rw [(a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map_id,
                      (t'.app ⟨b'⟩).toFunctor.map_id, Category.id_comp, Category.id_comp,
                      Category.assoc, ← Category.assoc βi, hβi, Category.id_comp, hα]⟩
                inv :=
                  ⟨ObjectProperty.homMk (β ≫ αi), 𝟙 _, by
                    change (β ≫ αi) ≫ 𝟙 _ =
                      (β ≫ (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫ αi) ≫
                        (t'.app ⟨b'⟩).toFunctor.map (𝟙 _)
                    rw [(a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map_id,
                      (t'.app ⟨b'⟩).toFunctor.map_id, Category.id_comp, Category.comp_id]⟩
                hom_inv_id := by
                  apply CategoricalPullback.hom_ext
                  · apply ObjectProperty.hom_ext
                    change (α ≫ βi) ≫ (β ≫ αi) = 𝟙 _
                    rw [Category.assoc, ← Category.assoc βi, hβi, Category.id_comp, hα]
                  · exact hsub b' _ _ _ _
                inv_hom_id := by
                  apply CategoricalPullback.hom_ext
                  · apply ObjectProperty.hom_ext
                    change (β ≫ αi) ≫ (α ≫ βi) = 𝟙 _
                    rw [Category.assoc, ← Category.assoc αi, hαi, Category.id_comp, hβ]
                  · exact hsub b' _ _ _ _ })
            (fun {x y} f => by
              have hxy : x = y := by
                obtain ⟨⟨x0⟩⟩ := x; obtain ⟨⟨y0⟩⟩ := y
                exact congrArg (fun k => ULift.up (Discrete.mk k)) (Pseudofunctor.ofPresheaf.eq_of_hom f)
              subst hxy
              obtain rfl : f = 𝟙 x := hsub b x x f (𝟙 x)
              apply CategoricalPullback.hom_ext
              · apply ObjectProperty.hom_ext
                let xS : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := x
                have hmap : ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map (𝟙 x) = 𝟙 _ :=
                  CategoryTheory.Functor.map_id _ x
                have h1 : (t'.app ⟨b'⟩).toFunctor.map (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map (𝟙 x)) = 𝟙 _ :=
                  (congrArg (t'.app ⟨b'⟩).toFunctor.map hmap).trans ((t'.app ⟨b'⟩).toFunctor.map_id _)
                have h2 : (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((t'.app ⟨b⟩).toFunctor.map (𝟙 xS)) = 𝟙 _ :=
                  (congrArg (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((t'.app ⟨b⟩).toFunctor.map_id xS)).trans
                    ((a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map_id _)
                exact (congrArg (· ≫ _) h1).trans
                  ((Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h2.symm)))
              · exact hsub b' _ _ _ _) }
    have htoBase : R.toBase = 𝟙 (yoneda.obj T) := by
      ext b x
      rfl
    refine ⟨R, ⟨⟨T, 𝟙 (yoneda.obj T), ?_⟩, ?_⟩⟩
    · exact ⟨MorphismProperty.relative_map_iff.mpr (inferInstance : Etale (𝟙 T)),
        MorphismProperty.relative_map_iff.mpr (inferInstance : Surjective (𝟙 T))⟩
    · have hpre : yoneda.preimage (𝟙 (yoneda.obj T) ≫ R.toBase) = 𝟙 T := by
        rw [htoBase, Category.comp_id]
        exact yoneda.map_injective (by simp)
      change Etale (yoneda.preimage (𝟙 (yoneda.obj T) ≫ R.toBase))
      rw [hpre]
      infer_instance
  · refine ⟨fun T => a.source.X.isGroupoid T,
      fun T => a.sourceWhole.W.toStack.isGroupoid T, fun T t => ?_⟩
    let t' : (schemeStack T).toSchPseudofunctor.StrongTrans a.sourceWhole.W.toStack.toSchPseudofunctor := t
    have hsub : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) (f g : x ⟶ y), f = g := by
      intro b x y f g
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) f g
    let R : SpaceRep invI t' :=
      { space := yoneda.obj T
        isAlgebraicSpace := (AlgSpace.ofScheme.obj T).property
        equiv := fun b =>
          { obj := fun x =>
              ⟨((t'.app ⟨b⟩).toFunctor.obj x).obj, x,
                { hom := ObjectProperty.homMk (𝟙 _)
                  inv := ObjectProperty.homMk (𝟙 _)
                  hom_inv_id := ObjectProperty.hom_ext _ (Category.id_comp _)
                  inv_hom_id := ObjectProperty.hom_ext _ (Category.id_comp _) }⟩
            map := fun {x y} f =>
              ⟨((t'.app ⟨b⟩).toFunctor.map f).hom, f, by
                apply ObjectProperty.hom_ext
                change ((t'.app ⟨b⟩).toFunctor.map f).hom ≫ 𝟙 _ = 𝟙 _ ≫ ((t'.app ⟨b⟩).toFunctor.map f).hom
                simp⟩
            map_id := fun x => by
              apply CategoricalPullback.hom_ext
              · exact congrArg (fun m => m.hom) ((t'.app ⟨b⟩).toFunctor.map_id x)
              · rfl
            map_comp := fun f g => by
              apply CategoricalPullback.hom_ext
              · exact congrArg (fun m => m.hom) ((t'.app ⟨b⟩).toFunctor.map_comp f g)
              · rfl }
        isEquivalence := fun b =>
          { faithful := ⟨fun {x y} f g _ => hsub b x y f g⟩
            full := ⟨fun {x y} φ => ⟨φ.snd, by
              apply CategoricalPullback.hom_ext
              · have hw : φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ ((t'.app ⟨b⟩).toFunctor.map φ.snd).hom :=
                  congrArg (fun m => m.hom) φ.w
                rw [Category.comp_id, Category.id_comp] at hw
                exact hw.symm
              · rfl⟩⟩
            essSurj := ⟨fun c => ⟨c.snd, ⟨
              { hom := ⟨c.iso.inv.hom, 𝟙 c.snd, by
                  apply ObjectProperty.hom_ext
                  change c.iso.inv.hom ≫ c.iso.hom.hom = 𝟙 _ ≫ ((t'.app ⟨b⟩).toFunctor.map (𝟙 c.snd)).hom
                  rw [show c.iso.inv.hom ≫ c.iso.hom.hom = 𝟙 _ from congrArg (fun m => m.hom) c.iso.inv_hom_id,
                    (t'.app ⟨b⟩).toFunctor.map_id]
                  change 𝟙 _ = 𝟙 _ ≫ 𝟙 _
                  exact (Category.id_comp _).symm⟩
                inv := ⟨c.iso.hom.hom, 𝟙 c.snd, by
                  apply ObjectProperty.hom_ext
                  change c.iso.hom.hom ≫ 𝟙 _ = c.iso.hom.hom ≫ ((t'.app ⟨b⟩).toFunctor.map (𝟙 c.snd)).hom
                  rw [(t'.app ⟨b⟩).toFunctor.map_id]
                  rfl⟩
                hom_inv_id := by
                  apply CategoricalPullback.hom_ext
                  · exact congrArg (fun m => m.hom) c.iso.inv_hom_id
                  · exact hsub b _ _ _ _
                inv_hom_id := by
                  apply CategoricalPullback.hom_ext
                  · exact congrArg (fun m => m.hom) c.iso.hom_inv_id
                  · exact hsub b _ _ _ _ }⟩⟩⟩ }
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun x =>
              let xS : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := x
              let fx : a.source.X.toSchPseudofunctor.obj ⟨b⟩ := ((t'.app ⟨b⟩).toFunctor.obj xS).obj
              let α : ((t'.app ⟨b'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj xS)).obj ⟶
                  ((a.sourceWhole.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj xS)).obj :=
                ((Cat.Hom.toNatIso (t'.naturality u.toLoc)).hom.app xS).hom
              let αi : ((a.sourceWhole.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj xS)).obj ⟶
                  ((t'.app ⟨b'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj xS)).obj :=
                ((Cat.Hom.toNatIso (t'.naturality u.toLoc)).inv.app xS).hom
              let β : (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj fx ⟶
                  ((a.sourceWhole.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj xS)).obj :=
                ((Cat.Hom.toNatIso (invI.naturality u.toLoc)).hom.app fx).hom
              let βi : ((a.sourceWhole.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj xS)).obj ⟶
                  (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj fx :=
                ((Cat.Hom.toNatIso (invI.naturality u.toLoc)).inv.app fx).hom
              have hα : α ≫ αi = 𝟙 _ :=
                congrArg (fun m => m.hom)
                  (congrFun (congrArg NatTrans.app (Cat.Hom.toNatIso (t'.naturality u.toLoc)).hom_inv_id) xS)
              have hαi : αi ≫ α = 𝟙 _ :=
                congrArg (fun m => m.hom)
                  (congrFun (congrArg NatTrans.app (Cat.Hom.toNatIso (t'.naturality u.toLoc)).inv_hom_id) xS)
              have hβi : βi ≫ β = 𝟙 _ :=
                congrArg (fun m => m.hom)
                  (congrFun (congrArg NatTrans.app (Cat.Hom.toNatIso (invI.naturality u.toLoc)).inv_hom_id) fx)
              have hβ : β ≫ βi = 𝟙 _ :=
                congrArg (fun m => m.hom)
                  (congrFun (congrArg NatTrans.app (Cat.Hom.toNatIso (invI.naturality u.toLoc)).hom_inv_id) fx)
              { hom :=
                  ⟨α ≫ βi, 𝟙 _, by
                    apply ObjectProperty.hom_ext
                    change (α ≫ βi) ≫ (β ≫
                        (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫ αi) =
                      𝟙 _ ≫ ((t'.app ⟨b'⟩).toFunctor.map (𝟙 _)).hom
                    rw [(a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map_id,
                      (t'.app ⟨b'⟩).toFunctor.map_id]
                    change (α ≫ βi) ≫ (β ≫ 𝟙 _ ≫ αi) = 𝟙 _ ≫ 𝟙 _
                    rw [Category.id_comp, Category.id_comp, Category.assoc,
                      ← Category.assoc βi, hβi, Category.id_comp, hα]⟩
                inv :=
                  ⟨β ≫ αi, 𝟙 _, by
                    apply ObjectProperty.hom_ext
                    change (β ≫ αi) ≫ 𝟙 _ =
                      (β ≫ (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫ αi) ≫
                        ((t'.app ⟨b'⟩).toFunctor.map (𝟙 _)).hom
                    rw [(a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map_id,
                      (t'.app ⟨b'⟩).toFunctor.map_id]
                    change (β ≫ αi) ≫ 𝟙 _ = (β ≫ 𝟙 _ ≫ αi) ≫ 𝟙 _
                    rw [Category.id_comp]⟩
                hom_inv_id := by
                  apply CategoricalPullback.hom_ext
                  · change (α ≫ βi) ≫ (β ≫ αi) = 𝟙 _
                    rw [Category.assoc, ← Category.assoc βi, hβi, Category.id_comp, hα]
                  · exact hsub b' _ _ _ _
                inv_hom_id := by
                  apply CategoricalPullback.hom_ext
                  · change (β ≫ αi) ≫ (α ≫ βi) = 𝟙 _
                    rw [Category.assoc, ← Category.assoc αi, hαi, Category.id_comp, hβ]
                  · exact hsub b' _ _ _ _ })
            (fun {x y} f => by
              have hxy : x = y := by
                obtain ⟨⟨x0⟩⟩ := x; obtain ⟨⟨y0⟩⟩ := y
                exact congrArg (fun k => ULift.up (Discrete.mk k)) (Pseudofunctor.ofPresheaf.eq_of_hom f)
              subst hxy
              obtain rfl : f = 𝟙 x := hsub b x x f (𝟙 x)
              apply CategoricalPullback.hom_ext
              · let xS : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := x
                have hmap : ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map (𝟙 x) = 𝟙 _ :=
                  CategoryTheory.Functor.map_id _ x
                have h1 : ((t'.app ⟨b'⟩).toFunctor.map (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map (𝟙 x))).hom = 𝟙 _ :=
                  congrArg (fun m => m.hom) ((congrArg (t'.app ⟨b'⟩).toFunctor.map hmap).trans ((t'.app ⟨b'⟩).toFunctor.map_id _))
                have h2 : (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map (((t'.app ⟨b⟩).toFunctor.map (𝟙 xS)).hom) = 𝟙 _ :=
                  (congrArg (fun m => (a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map m.hom) ((t'.app ⟨b⟩).toFunctor.map_id xS)).trans
                    ((a.source.X.toSchPseudofunctor.map u.toLoc).toFunctor.map_id _)
                exact (congrArg (· ≫ _) h1).trans
                  ((Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h2.symm)))
              · exact hsub b' _ _ _ _) }
    have htoBase : R.toBase = 𝟙 (yoneda.obj T) := by
      ext b x; rfl
    refine ⟨R, ⟨⟨T, 𝟙 (yoneda.obj T), ?_⟩, ?_⟩⟩
    · exact ⟨MorphismProperty.relative_map_iff.mpr (inferInstance : Etale (𝟙 T)),
        MorphismProperty.relative_map_iff.mpr (inferInstance : Surjective (𝟙 T))⟩
    · have hpre : yoneda.preimage (𝟙 (yoneda.obj T) ≫ R.toBase) = 𝟙 T := by
        rw [htoBase, Category.comp_id]
        exact yoneda.map_injective (by simp)
      change Etale (yoneda.preimage (𝟙 (yoneda.obj T) ≫ R.toBase))
      rw [hpre]
      infer_instance


end HodgeAtoms.Stack
