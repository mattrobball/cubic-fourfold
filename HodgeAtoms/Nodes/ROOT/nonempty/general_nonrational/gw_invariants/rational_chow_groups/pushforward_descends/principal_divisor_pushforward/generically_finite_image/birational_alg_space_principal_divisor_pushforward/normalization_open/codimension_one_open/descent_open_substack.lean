module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Constructible
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An open subset `O` of the point space of `Y` whose inverse images in test schemes are
retrocompact cuts out a representable open immersion `V ⟶ Y` over `Spec K`, whose point map
has image exactly `O` and commutes with points of schemes. -/
@[blueprint "birational_alg_space.codimension_one_open.descent_open_substack"]
theorem birational_algSpace_codimension_one_open_descentOpenSubstack
    {K : Type u} [Field K]
    {Y : StackOver (Spec (.of K))}
    (YW : IntegralClosedSubstack Y) (hYW : YW.W.objects.prop = ⊤)
    (O : Set (dmFiniteTypeProperStacks.points Y.X))
    (hO : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y.X) O)
    (hretro : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
      IsRetrocompact ((fun s : T => StackPoints.ofScheme t s) ⁻¹' O)) :
    ∃ (V : StackOver (Spec (.of K))) (j : StackOver.Hom V Y),
      representableOpenImmersion _ _ j.left ∧
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (z : T),
        HodgeAtoms.Stack.stackPointsMap j.left (StackPoints.ofScheme t z) =
          StackPoints.ofScheme (t.vcomp j.left) z) ∧
      Set.range (HodgeAtoms.Stack.stackPointsMap j.left) = O := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points YW.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology YW.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let _ : YW.W.objects.IsClosedUnderIsomorphisms := YW.W.isClosedUnderIsomorphisms
  let _ : YW.W.objects.IsClosedUnderMapObj := YW.W.isClosedUnderMapObj
  let O' : Set (dmFiniteTypeProperStacks.points YW.W.toStack) := YW.W.pointsMap ⁻¹' O
  have hO' : IsOpen O' := hO.preimage YW.W.pointsMap_embedding.continuous
  have hretro' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) YW.W.toStack),
      IsRetrocompact ((fun s : T => dmFiniteTypeProperStacks.pointOfScheme _ T t s) ⁻¹' O') := by
    intro T t
    have hEq : (fun s : T => dmFiniteTypeProperStacks.pointOfScheme _ T t s) ⁻¹' O' =
        (fun s : T => StackPoints.ofScheme
          (t.vcomp (ClosedSubstack.inclusionOver Y YW.W).left) s) ⁻¹' O := by
      ext s
      rfl
    rw [hEq]
    exact hretro T (t.vcomp (ClosedSubstack.inclusionOver Y YW.W).left)
  obtain ⟨V, i, f, himm, hf_compat, hf_range, _⟩ :=
    exists_openSubstack_of_isOpen Y YW.isSeparated YW.isFiniteType YW.isDeligneMumford YW.W
      O' hO' hretro'
  let j : StackOver.Hom V Y := show V.toOver ⟶ Y.toOver from
    i ≫ ClosedSubstack.inclusionOver Y YW.W
  let iL : StackInGroupoids.Hom V.X YW.W.toStack := i.left
  let jL : StackInGroupoids.Hom V.X Y.X := j.left
  have htop : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Y.X.toSchPseudofunctor.obj b),
      YW.W.objects.prop b x := by
    intro b x
    rw [hYW]
    trivial
  have hRep : representableOpenImmersion Y.X.toSchPseudofunctor V.X.toSchPseudofunctor jL := by
    obtain ⟨hVgrp, _, hrep_i⟩ := himm.2.2.2.2.2.2
    refine ⟨hVgrp, fun S => Y.X.isGroupoid S, fun T t => ?_⟩
    let t' : StackInGroupoids.Hom (schemeStack T) YW.W.toStack :=
      YW.W.lift t (fun b w => htop b ((t.app b).toFunctor.obj w))
    obtain ⟨R, U, e, hopen⟩ := hrep_i T t'
    -- `twoFiberProduct iL t'` is canonically isomorphic to `twoFiberProduct jL t`
    let fwd (b : Scheme.{u}ᵒᵖ) :
        Limits.CategoricalPullback (iL.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback (jL.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun c =>
          { fst := c.fst
            snd := c.snd
            iso := (YW.W.objects.prop ⟨b⟩).ι.mapIso c.iso }
        map := fun {c₁ c₂} φ =>
          { fst := φ.fst
            snd := φ.snd
            w := by
              have hw := congrArg (YW.W.objects.prop ⟨b⟩).ι.map φ.w
              erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hw
              exact hw }
        map_id := fun _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl
        map_comp := fun _ _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl }
    let bwd (b : Scheme.{u}ᵒᵖ) :
        Limits.CategoricalPullback (jL.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback (iL.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor :=
      { obj := fun c =>
          { fst := c.fst
            snd := c.snd
            iso := (YW.W.objects.prop ⟨b⟩).fullyFaithfulι.preimageIso c.iso }
        map := fun {c₁ c₂} φ =>
          { fst := φ.fst
            snd := φ.snd
            w := by
              apply (YW.W.objects.prop ⟨b⟩).fullyFaithfulι.map_injective
              erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
              exact φ.w }
        map_id := fun _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl
        map_comp := fun _ _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl }
    have hfwd_eq : ∀ b : Scheme.{u}ᵒᵖ, (fwd b).IsEquivalence := fun b =>
      Functor.IsEquivalence.mk' (bwd b)
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} m => by
          apply Limits.CategoricalPullback.hom_ext
          · change m.fst ≫ 𝟙 y.fst = 𝟙 x.fst ≫ m.fst
            rw [Category.comp_id, Category.id_comp]
          · change m.snd ≫ 𝟙 y.snd = 𝟙 x.snd ≫ m.snd
            rw [Category.comp_id, Category.id_comp]))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} m => by
          apply Limits.CategoricalPullback.hom_ext
          · change m.fst ≫ 𝟙 y.fst = 𝟙 x.fst ≫ m.fst
            rw [Category.comp_id, Category.id_comp]
          · change m.snd ≫ 𝟙 y.snd = 𝟙 x.snd ≫ m.snd
            rw [Category.comp_id, Category.id_comp]))
    let natComp (b₁ b₂ : Scheme.{u}ᵒᵖ) (u : b₁ ⟶ b₂) :
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} iL t' u ⋙ fwd b₂ ≅
          fwd b₁ ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jL t u :=
      NatIso.ofComponents
        (fun c => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          dsimp [fwd]
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          have hcomp : ((jL.naturality u.toLoc).hom.toNatTrans.app c.fst) =
              ((ClosedSubstack.inclusionOver Y YW.W).left.app ⟨b₂⟩).toFunctor.map
                ((iL.naturality u.toLoc).hom.toNatTrans.app c.fst) :=
            (Pseudofunctor.StrongTrans.comp_naturality_hom_app iL
              (ClosedSubstack.inclusionOver Y YW.W).left u.toLoc c.fst).trans
              (Category.comp_id _)
          change (jL.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
              (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((YW.W.objects.prop ⟨b₁⟩).ι.map c.iso.hom) ≫
              (t.naturality u.toLoc).inv.toNatTrans.app c.snd =
            ((ClosedSubstack.inclusionOver Y YW.W).left.app ⟨b₂⟩).toFunctor.map
                ((iL.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
              (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((YW.W.objects.prop ⟨b₁⟩).ι.map c.iso.hom) ≫
              (t.naturality u.toLoc).inv.toNatTrans.app c.snd
          rw [hcomp]; rfl))
        (fun {x y} m => by
          apply Limits.CategoricalPullback.hom_ext
          · change (V.X.toSchPseudofunctor.map u.toLoc).toFunctor.map m.fst ≫ 𝟙 _ =
              𝟙 _ ≫ (V.X.toSchPseudofunctor.map u.toLoc).toFunctor.map m.fst
            rw [Category.comp_id, Category.id_comp]
          · change ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map m.snd ≫ 𝟙 _ =
              𝟙 _ ≫ ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map m.snd
            rw [Category.comp_id, Category.id_comp])
    let Rj : SpaceRep jL t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ fwd b
        isEquivalence := fun b =>
          @Functor.isEquivalence_trans _ _ _ _ _ _ (R.equiv b) (fwd b)
            (R.isEquivalence b) (hfwd_eq b)
        naturality := fun {b₁ b₂} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) (fwd b₂) ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b₁) (natComp b₁ b₂ u) ≪≫
            (Functor.associator _ _ _).symm }
    have htoBase : Rj.toBase = R.toBase := by
      ext b s
      rfl
    refine ⟨Rj, U, e, ?_⟩
    rw [htoBase]
    exact hopen
  have hmap_comp : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (z : T),
      HodgeAtoms.Stack.stackPointsMap (X := V.X) (Y := Y.X) jL (StackPoints.ofScheme t z) =
        StackPoints.ofScheme (t.vcomp jL) z := by
    intro T t z
    rw [StackPoints.ofScheme, StackPoints.ofObj, StackPoints.ofScheme, StackPoints.ofObj]
    erw [stackPointsMap_mk]
    apply Quot.sound
    refine ⟨Spec (T.residueField z), ⟨T.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Y.X.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (jL.naturality (T.fromSpecResidueField z).op.toLoc)).app
        ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))))
  have hmap_eq : ∀ q : dmFiniteTypeProperStacks.points V.X,
      HodgeAtoms.Stack.stackPointsMap (X := V.X) (Y := Y.X) jL q = YW.W.pointsMap (f q) := by
    intro q
    refine Quot.inductionOn q fun a => ?_
    obtain ⟨R0, hR0, ⟨eS⟩⟩ := a.isSpecOfField
    let _ : Field R0 := hR0.toField
    let eS' : a.S ≅ Spec (CommRingCat.of R0) := eS
    let s0 : a.S := eS'.inv default
    have hpt : (Quot.mk _ a : StackPoints V.X) = StackPoints.ofObj a.x s0 := by
      rw [StackPoints.ofObj]
      apply Quot.sound
      refine ⟨Spec (a.S.residueField s0), ⟨a.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        a.S.fromSpecResidueField s0, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (V.X.toSchPseudofunctor.mapId ⟨op (Spec (a.S.residueField s0))⟩)).symm.app _
    have hf_obj := points_map_ofObj iL f hf_compat a.S a.x s0
    rw [hpt, hf_obj, StackPoints.ofObj, StackPoints.ofObj]
    erw [stackPointsMap_mk]
    apply Quot.sound
    refine ⟨Spec (a.S.residueField s0), ⟨a.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Y.X.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (jL.naturality (a.S.fromSpecResidueField s0).op.toLoc)).app a.x)
  have hsurjYW : Function.Surjective YW.W.pointsMap := by
    intro q
    refine Quot.inductionOn q fun a => ?_
    exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, htop _ _⟩⟩, rfl⟩
  have hrange : Set.range (HodgeAtoms.Stack.stackPointsMap (X := V.X) (Y := Y.X) jL) = O := by
    have hfun : HodgeAtoms.Stack.stackPointsMap (X := V.X) (Y := Y.X) jL = YW.W.pointsMap ∘ f :=
      funext hmap_eq
    rw [hfun, Set.range_comp, hf_range, Set.image_preimage_eq O hsurjYW]
  exact ⟨V, j, hRep, hmap_comp, hrange⟩

end HodgeAtoms.Stack
