module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.unit_section
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w r z u₁ v₁ w₁ u₂ v₂ w₂

/-- Let `θ` be a family of 2-cells between the components of two strong transformations, natural
at `g`. It is natural at `f ≫ g` exactly when its naturality square at `f` commutes after
whiskering with the image of `g`. -/
theorem strongTrans_natural_comp_iff {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {P Q : B ⥤ᵖ D} (α β : P ⟶ Q) (θ : ∀ a, α.app a ⟶ β.app a)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (hg : P.map g ◁ θ c ≫ (β.naturality g).hom = (α.naturality g).hom ≫ θ b ▷ Q.map g) :
    P.map (f ≫ g) ◁ θ c ≫ (β.naturality (f ≫ g)).hom =
        (α.naturality (f ≫ g)).hom ≫ θ a ▷ Q.map (f ≫ g) ↔
      (P.map f ◁ θ b ≫ (β.naturality f).hom) ▷ Q.map g =
        ((α.naturality f).hom ≫ θ a ▷ Q.map f) ▷ Q.map g := by
  have hA : (P.map (f ≫ g) ◁ θ c ≫ (β.naturality (f ≫ g)).hom) ≫ β.app a ◁ (Q.mapComp f g).hom =
      ((P.mapComp f g).hom ▷ α.app c ≫ (α_ _ _ _).hom ≫ P.map f ◁ (α.naturality g).hom ≫
        (α_ _ _ _).inv) ≫ (P.map f ◁ θ b ≫ (β.naturality f).hom) ▷ Q.map g ≫ (α_ _ _ _).hom := by
    rw [Category.assoc, β.naturality_comp, Bicategory.whisker_exchange_assoc]
    have h := congrArg (fun t => P.map f ◁ t) hg
    simp only [Bicategory.whiskerLeft_comp] at h
    simp only [Bicategory.comp_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc,
      Bicategory.comp_whiskerRight]
    rw [reassoc_of% h]
    simp
  have hB : ((α.naturality (f ≫ g)).hom ≫ θ a ▷ Q.map (f ≫ g)) ≫ β.app a ◁ (Q.mapComp f g).hom =
      ((P.mapComp f g).hom ▷ α.app c ≫ (α_ _ _ _).hom ≫ P.map f ◁ (α.naturality g).hom ≫
        (α_ _ _ _).inv) ≫ ((α.naturality f).hom ≫ θ a ▷ Q.map f) ▷ Q.map g ≫ (α_ _ _ _).hom := by
    rw [Category.assoc, ← Bicategory.whisker_exchange, α.naturality_comp_assoc]
    simp
  rw [← cancel_mono (β.app a ◁ (Q.mapComp f g).hom), hA, hB, cancel_epi, cancel_mono]

/-- Whiskering 2-cells of `Cat` with a faithful functor is injective. -/
theorem cat_whiskerRight_injective {X Y Z : Cat.{w, z}} {F G : X ⟶ Y} (η η' : F ⟶ G) (K : Y ⟶ Z)
    (hK : K.toFunctor.Faithful) (h : η ▷ K = η' ▷ K) : η = η' := by
  apply Cat.Hom₂.ext
  ext x
  apply hK.map_injective
  exact congrArg (fun t => t.toNatTrans.app x) h

/-- Suppose every arrow from an object `o` factors as one fixed arrow `m : o ⟶ a` followed by an
arrow at which `θ` is natural, and `m` has a retraction `s` with `θ` natural at `s` and with
faithful image. Then `θ` is natural at every arrow from `o`. -/
theorem strongTrans_natural_of_universal {E : Type u} [Category.{v} E]
    {P Q : LocallyDiscrete E ⥤ᵖ Cat.{w, z}} (α β : P ⟶ Q) (θ : ∀ a, α.app a ⟶ β.app a)
    (N : ∀ {a b : LocallyDiscrete E}, (a ⟶ b) → Prop)
    (hN : ∀ {a b : LocallyDiscrete E} (f : a ⟶ b), N f →
      P.map f ◁ θ b ≫ (β.naturality f).hom = (α.naturality f).hom ≫ θ a ▷ Q.map f)
    {o a : LocallyDiscrete E} (m : o ⟶ a) (s : a ⟶ o) (hms : m ≫ s = 𝟙 o) (hid : N (𝟙 o))
    (hs : N s) (hf : (Q.map s).toFunctor.Faithful)
    (fac : ∀ {j} (f : o ⟶ j), ∃ p : a ⟶ j, N p ∧ m ≫ p = f) {j : LocallyDiscrete E} (f : o ⟶ j) :
    P.map f ◁ θ j ≫ (β.naturality f).hom = (α.naturality f).hom ≫ θ o ▷ Q.map f := by
  have hm : P.map m ◁ θ a ≫ (β.naturality m).hom = (α.naturality m).hom ≫ θ o ▷ Q.map m := by
    apply cat_whiskerRight_injective _ _ _ hf
    rw [← strongTrans_natural_comp_iff α β θ m s (hN s hs), hms]
    exact hN _ hid
  obtain ⟨p, hp, rfl⟩ := fac f
  rw [strongTrans_natural_comp_iff α β θ m p (hN p hp), hm]

/-- A label followed by an unlabelled arrow is the restricted label. -/
theorem label_comp_unlabelled {C : Type u} [Category.{v} C] (H : Cᵒᵖ ⥤ GrpCat.{r})
    {U V W : Cᵒᵖ} (φ : U ⟶ V) (ψ : V ⟶ W) (g : H.obj V) :
    (⟨φ, g⟩ : H.singleObjSection.toFunctor.obj U ⟶ H.singleObjSection.toFunctor.obj V) ≫
        H.singleObjSection.toFunctor.map ψ =
      (⟨φ ≫ ψ, (H.map ψ).hom g⟩ :
        H.singleObjSection.toFunctor.obj U ⟶ H.singleObjSection.toFunctor.obj W) := by
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp, Grothendieck.comp_fiber]
  exact (Category.id_comp _).trans (one_mul ((H.map ψ).hom g))

/-- Let `H` be a group presheaf such that over every object `U` there is a universal label
`g ∈ H(W)`, `W ⟶ U`, with a section `e` along which `g` is trivial and whose image under `Q` is
faithful. Two transformations of pseudofunctors on the labelled category of `H` which are
isomorphic after restriction to trivial labels are isomorphic. -/
theorem strongTrans_iso_of_unlabelled {C : Type u} [Category.{v} C] (H : Cᵒᵖ ⥤ GrpCat.{r})
    {P Q : LocallyDiscrete (Grothendieck (deloopedPresheaf H)) ⥤ᵖ Cat.{w, z}} (α β : P ⟶ Q)
    (θ : H.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α ≅
      H.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft β)
    (huniv : ∀ U : C, ∃ (W : C) (π : W ⟶ U) (e : U ⟶ W) (g : H.obj (op W)),
      e ≫ π = 𝟙 U ∧ (H.map e.op).hom g = 1 ∧
      (∀ (V : C) (f : V ⟶ U) (k : H.obj (op V)),
        ∃ t : V ⟶ W, t ≫ π = f ∧ (H.map t.op).hom g = k) ∧
      (Q.map (H.singleObjSection.toFunctor.map e.op).toLoc).toFunctor.Faithful) :
    Nonempty (α ≅ β) := by
  let J := H.singleObjSection.toFunctor
  let c : ∀ a, α.app a ≅ β.app a := fun a =>
    { hom := θ.hom.as.app ⟨a.as.base⟩
      inv := θ.inv.as.app ⟨a.as.base⟩
      hom_inv_id := congrArg (fun t => t.as.app ⟨a.as.base⟩) θ.hom_inv_id
      inv_hom_id := congrArg (fun t => t.as.app ⟨a.as.base⟩) θ.inv_hom_id }
  refine ⟨Pseudofunctor.StrongTrans.isoMk c ?_⟩
  rintro ⟨⟨U, x⟩⟩ ⟨⟨V, y⟩⟩ f
  obtain ⟨W, π, e, g, he, hg, univ, hf⟩ := huniv U.unop
  let m : J.obj U ⟶ J.obj (op W) := ⟨π.op, g⟩
  exact strongTrans_natural_of_universal α β (fun a => (c a).hom)
    (fun {a b} f => ∃ (φ : a.as.base ⟶ b.as.base), f = (J.map φ).toLoc)
    (by
      rintro a b f ⟨φ, rfl⟩
      exact θ.hom.as.naturality φ.toLoc)
    (o := ⟨J.obj U⟩) (a := ⟨J.obj (op W)⟩) m.toLoc (J.map e.op).toLoc
    (by
      have h : m ≫ J.map e.op = 𝟙 (J.obj U) := by
        refine (label_comp_unlabelled H π.op e.op g).trans ?_
        rw [hg, ← op_comp, he]
        exact J.map_id U
      exact congrArg Quiver.Hom.toLoc h)
    ⟨𝟙 _, by rw [J.map_id]; rfl⟩ ⟨e.op, rfl⟩ hf
    (by
      rintro ⟨⟨V, y⟩⟩ ⟨⟨φ, k⟩⟩
      obtain ⟨t, ht, hk⟩ := univ V.unop φ.unop k
      refine ⟨(J.map t.op).toLoc, ⟨t.op, rfl⟩, ?_⟩
      have h : m ≫ J.map t.op = ⟨φ, k⟩ := by
        refine (label_comp_unlabelled H π.op t.op g).trans ?_
        rw [hk, ← op_comp, ht]
        rfl
      exact congrArg Quiver.Hom.toLoc h) f

private theorem map_faithful_of_eq {B : Type u₁} [Bicategory.{w₁, v₁} B] {P Q : B ⥤ᵖ Cat.{w, z}}
    (h : P = Q) {a b : B} (f : a ⟶ b) (hQ : (Q.map f).toFunctor.Faithful) :
    (P.map f).toFunctor.Faithful := by
  subst h
  exact hQ

private theorem nonempty_iso_of_cast {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {P Q F X : B ⥤ᵖ Cat.{w, z}} (p : P = F) (q : Q = X) (s t : P ⟶ Q)
    (h : (p ▸ q ▸ s : F ⟶ X) ≅ (p ▸ q ▸ t : F ⟶ X)) : Nonempty (s ≅ t) := by
  subst p q
  exact ⟨h⟩

/-- Let a split torus act on a Deligne-Mumford stack `X` with separated diagonal. Two equivariant
maps from any stack with an action of the torus to `X` are equivariantly isomorphic as soon as the
underlying maps are isomorphic. -/
theorem splitTorus_equivariant_iso_of_underlying {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    (hT : IsSplitTorusOver T) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T) F) (α β : B.action ⟶ A.action)
    (θ : (B.restrict ▸ A.restrict ▸
        (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α : F ⟶ X.val) ≅
      (B.restrict ▸ A.restrict ▸
        (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft β : F ⟶ X.val)) :
    Nonempty (α ≅ β) := by
  obtain ⟨θ'⟩ := nonempty_iso_of_cast B.restrict A.restrict _ _ θ
  refine strongTrans_iso_of_unlabelled (yonedaGrp.obj T) α β θ' fun U => ?_
  obtain ⟨W, π, e, g, he, hg, univ, hf⟩ := splitTorus_faithful_unit_test X hDM hSep hT U
  exact ⟨W, π, e, g, he, hg, univ, map_faithful_of_eq A.restrict e.op.toLoc hf⟩

/-- A Deligne-Mumford stack which is separated over the base has separated isomorphism spaces. -/
theorem isSeparatedHom_isomToBase_of_isSeparatedStack {S : Scheme.{u}} (X : Stack.StackOver S)
    (hX : Stack.dmFiniteTypeProperStacks.IsSeparatedStack X) (U : Scheme.{u})
    (a b : StackInGroupoids.Hom (Stack.schemeStack U) X.X)
    (hab : Pseudofunctor.StrongTrans.vcomp a X.toBase = Pseudofunctor.StrongTrans.vcomp b X.toBase)
    (P : Stack.SpaceRep a b) : Stack.IsSeparatedHom P.isomToBase := by
  have h := congrArg (fun f : StackInGroupoids.Hom (Stack.schemeStack U) (Stack.schemeStack S) =>
    (f.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) hab
  have hstr := congrArg (Stack.pt (yoneda.obj S)) h
  exact ((Stack.isProperHom_iff _).mp
    (((Stack.dmFiniteTypeProperStacks_isSeparated_iff _).mp hX).2 U a b hstr P)).1

/-- Two strong transformations with the same components and the same naturality cells agree. -/
private theorem strongTrans_ext_heq {B : Type u₁} [Bicategory.{w₁, v₁} B] {P Q : B ⥤ᵖ Cat.{w, z}}
    (k j : P ⟶ Q) (h : k.app = j.app)
    (h' : ∀ {a b} (l : a ⟶ b), HEq (k.naturality l) (j.naturality l)) : k = j := by
  rcases k with ⟨p, n, _, _, _⟩
  rcases j with ⟨q, m, _, _, _⟩
  change p = q at h
  subst q
  congr 1
  funext a b l
  exact eq_of_heq (h' l)

private theorem cast_app_heq {B : Type u₁} [Bicategory.{w₁, v₁} B] {P Q F Y : B ⥤ᵖ Cat.{w, z}}
    (p : P = F) (q : Q = Y) (s : P ⟶ Q) (a : B) : HEq ((p ▸ q ▸ s : F ⟶ Y).app a) (s.app a) := by
  subst p q
  rfl

private theorem cast_naturality_heq {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {P Q F Y : B ⥤ᵖ Cat.{w, z}} (p : P = F) (q : Q = Y) (s : P ⟶ Q) {a b : B} (l : a ⟶ b) :
    HEq ((p ▸ q ▸ s : F ⟶ Y).naturality l) (s.naturality l) := by
  subst p q
  rfl

private theorem cast_comp {B : Type u₁} [Bicategory.{w₁, v₁} B] {P Q R F Y X : B ⥤ᵖ Cat.{w, z}}
    (p : P = F) (q : Q = Y) (e : R = X) (s : P ⟶ Q) (t : Q ⟶ R) :
    (p ▸ e ▸ (s ≫ t) : F ⟶ X) = (p ▸ q ▸ s : F ⟶ Y) ≫ (q ▸ e ▸ t : Y ⟶ X) := by
  subst p q e
  rfl

/-- A map `u` between category-valued pseudofunctors lifts to an equivariant map `t` for the trivial
actions. The underlying map of `t` is `u`, and for every equivariant map `β` out of the target the
underlying map of `t ≫ β` is `u` followed by the underlying map of `β`. -/
theorem trivialCoherentAction_exists_lift {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r})
    {F Y X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G X)
    (u : F ⟶ Y) (β : (trivialCoherentAction G Y).action ⟶ A.action) :
    ∃ t : (trivialCoherentAction G F).action ⟶ (trivialCoherentAction G Y).action,
      ((trivialCoherentAction G F).restrict ▸ (trivialCoherentAction G Y).restrict ▸
        G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft t : F ⟶ Y) = u ∧
      ((trivialCoherentAction G F).restrict ▸ A.restrict ▸
        G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft (t ≫ β) : F ⟶ X) =
      u ≫ ((trivialCoherentAction G Y).restrict ▸ A.restrict ▸
        G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft β : Y ⟶ X) := by
  let t : (trivialCoherentAction G F).action ⟶ (trivialCoherentAction G Y).action :=
    (Grothendieck.forget (deloopedPresheaf G)).toPseudofunctor.whiskerLeft u
  have ht : ((trivialCoherentAction G F).restrict ▸ (trivialCoherentAction G Y).restrict ▸
      G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft t : F ⟶ Y) = u := by
    apply strongTrans_ext_heq
    · funext a
      exact eq_of_heq (cast_app_heq (trivialCoherentAction G F).restrict
        (trivialCoherentAction G Y).restrict _ a)
    · intro a b l
      exact cast_naturality_heq (trivialCoherentAction G F).restrict
        (trivialCoherentAction G Y).restrict _ l
  refine ⟨t, ht, ?_⟩
  have h := cast_comp (trivialCoherentAction G F).restrict (trivialCoherentAction G Y).restrict
    A.restrict (G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft t)
    (G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft β)
  rw [ht] at h
  exact h

/-- Let a split torus act on a separated Deligne-Mumford stack `X` over `S`, and let `α : F ⟶ X` and
`β : Y ⟶ X` be equivariant for the trivial actions on `F` and `Y`. A map `u : F ⟶ Y` with
`u ≫ β ≅ α` on underlying stacks lifts to an equivariant map `t` with `t ≫ β ≅ α` equivariantly. -/
theorem splitTorus_trivialAction_exists_lift_iso {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (hT : IsSplitTorusOver T) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    {F Y : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (α : (trivialCoherentAction (yonedaGrp.obj T) F).action ⟶ A.action)
    (β : (trivialCoherentAction (yonedaGrp.obj T) Y).action ⟶ A.action) (u : F ⟶ Y)
    (θ : u ≫ ((trivialCoherentAction (yonedaGrp.obj T) Y).restrict ▸ A.restrict ▸
        (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft β :
          Y ⟶ X.val) ≅
      ((trivialCoherentAction (yonedaGrp.obj T) F).restrict ▸ A.restrict ▸
        (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α :
          F ⟶ X.val)) :
    ∃ t : (trivialCoherentAction (yonedaGrp.obj T) F).action ⟶
        (trivialCoherentAction (yonedaGrp.obj T) Y).action,
      ((trivialCoherentAction (yonedaGrp.obj T) F).restrict ▸
        (trivialCoherentAction (yonedaGrp.obj T) Y).restrict ▸
        (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft t : F ⟶ Y) = u ∧
      Nonempty (t ≫ β ≅ α) := by
  obtain ⟨t, ht, hc⟩ := trivialCoherentAction_exists_lift (yonedaGrp.obj T) A u β
  exact ⟨t, ht, splitTorus_equivariant_iso_of_underlying X hDM
    (isSeparatedHom_isomToBase_of_isSeparatedStack _ hSep) hT A _ (t ≫ β) α (eqToIso hc ≪≫ θ)⟩

end HodgeAtoms
