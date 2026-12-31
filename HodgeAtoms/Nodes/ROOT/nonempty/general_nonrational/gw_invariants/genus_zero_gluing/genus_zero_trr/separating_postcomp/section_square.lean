module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.fibre_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false in
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
set_option quotPrecheck false in
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x

/-- Two stacks over `Q` whose objects are the points of isomorphic presheaves are equivalent over `Q`, by a map
that preserves the points. -/
theorem exists_equiv_of_matching_points {Q P₁ P₂ : StackInGroupoids.{u}}
    (π₁ : P₁.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) (π₂ : P₂.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    {F₁ F₂ : (CoGrothendieck Q.toSchPseudofunctor)ᵒᵖ ⥤ Type u} (L : F₁ ⟶ F₂)
    (a₁ : ∀ w, F₁.obj (op ((CoGrothendieck.map π₁).obj w))) (a₂ : ∀ w, F₂.obj (op ((CoGrothendieck.map π₂).obj w)))
    (n₁ : ∀ {w w'} (f : w ⟶ w'), F₁.map ((CoGrothendieck.map π₁).map f).op (a₁ w') = a₁ w)
    (n₂ : ∀ {w w'} (f : w ⟶ w'), F₂.map ((CoGrothendieck.map π₂).map f).op (a₂ w') = a₂ w)
    (l₁ : ∀ (T : Scheme.{u}) (u u' : P₁.toSchPseudofunctor.obj ⟨op T⟩) (θ : val(π₁,T,u) ⟶ val(π₁,T,u')),
      F₁.map ((CoGrothendieck.ι _ T).map θ).op (a₁ at(T,u')) = a₁ at(T,u) →
      ∃! e : u ⟶ u', (π₁.app ⟨op T⟩).toFunctor.map e = θ)
    (l₂ : ∀ (T : Scheme.{u}) (u u' : P₂.toSchPseudofunctor.obj ⟨op T⟩) (θ : val(π₂,T,u) ⟶ val(π₂,T,u')),
      F₂.map ((CoGrothendieck.ι _ T).map θ).op (a₂ at(T,u')) = a₂ at(T,u) →
      ∃! e : u ⟶ u', (π₂.app ⟨op T⟩).toFunctor.map e = θ)
    (s₁ : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩) (σ : F₁.obj (op at(T,q))),
      ∃ (u : P₁.toSchPseudofunctor.obj ⟨op T⟩) (θ : q ≅ val(π₁,T,u)),
        F₁.map ((CoGrothendieck.ι _ T).map θ.hom).op (a₁ at(T,u)) = σ)
    (s₂ : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩) (σ : F₂.obj (op at(T,q))),
      ∃ (u : P₂.toSchPseudofunctor.obj ⟨op T⟩) (θ : q ≅ val(π₂,T,u)),
        F₂.map ((CoGrothendieck.ι _ T).map θ.hom).op (a₂ at(T,u)) = σ)
    (bij : ∀ z, Function.Bijective (L.app z)) :
    ∃ (φ : P₁.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor) (c : φ ≫ π₂ ≅ π₁),
      (∀ T : Scheme.{u}, (φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      ∀ (T : Scheme.{u}) (x : P₁.toSchPseudofunctor.obj ⟨op T⟩),
        F₂.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map cell(c.inv,T,x)).op (a₂ at(T,val(φ,T,x))) =
          L.app _ (a₁ at(T,x)) := by
  let W := TauCeti.Stack.twoFiberProduct.{u + 1, u} π₁ π₂
  let f₁ : W ⟶ P₁.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst π₁ π₂
  let f₂ : W ⟶ P₂.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd π₁ π₂
  let cell : f₁ ≫ π₁ ≅ f₂ ≫ π₂ := TauCeti.Stack.twoFiberProduct.iso π₁ π₂
  let v (b : CoGrothendieck W) : (CoGrothendieck.map (f₁ ≫ π₁)).obj b ⟶ (CoGrothendieck.map (f₂ ≫ π₂)).obj b :=
    (CoGrothendieck.ι Q.toSchPseudofunctor b.base).map ((cell.hom.as.app ⟨op b.base⟩).toNatTrans.app b.fiber)
  let C (b : CoGrothendieck W) : Prop :=
    F₂.map (v b).op (a₂ ((CoGrothendieck.map f₂).obj b)) = L.app _ (a₁ ((CoGrothendieck.map f₁).obj b))
  have arrow {b b' : CoGrothendieck W} (f : b ⟶ b') (h : C b') : C b := by
    have ml := presheaf_cell_naturality π₁ π₂ a₂ f₁ f₂ n₂ (coGrothendieckMapIso cell).hom f
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app] at ml
    have mr := n₁ ((CoGrothendieck.map f₁).map f)
    rw [← coGrothendieck_map_comp_map] at mr
    exact ml.symm.trans ((congrArg (F₂.map _) h).trans
      ((NatTrans.naturality_apply L _ _).symm.trans (congrArg (fun t => L.app _ t) mr)))
  let P : W.ObjectProperty := ⟨fun a x => C at(a.as.unop,x)⟩
  have : P.IsClosedUnderIsomorphisms := by
    constructor
    rintro ⟨⟨T⟩⟩
    constructor
    intro x y e hx
    exact arrow (b := at(T,y)) (b' := at(T,x)) ((CoGrothendieck.ι W T).map e.inv) hx
  have : P.IsClosedUnderMapObj := by
    constructor
    rintro ⟨⟨T⟩⟩ ⟨⟨V⟩⟩ x hx ⟨⟨g⟩⟩
    exact arrow (b' := at(T,x)) ⟨g, 𝟙 _⟩ hx
  let j : P.fullsubcategory ⟶ W := P.ι
  let G₁ (T : Scheme.{u}) := (CoGrothendieck.ι Q.toSchPseudofunctor T).op ⋙ F₁
  let G₂ (T : Scheme.{u}) := (CoGrothendieck.ι Q.toSchPseudofunctor T).op ⋙ F₂
  let L' (T : Scheme.{u}) : G₁ T ⟶ G₂ T := Functor.whiskerLeft _ L
  have n₁' (T : Scheme.{u}) {x x' : P₁.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ x') :
      (G₁ T).map ((π₁.app ⟨op T⟩).toFunctor.map f).op (a₁ at(T,x')) = a₁ at(T,x) := by
    have h := n₁ ((CoGrothendieck.ι _ T).map f)
    rw [coGrothendieck_map_ι_map] at h
    exact h
  have n₂' (T : Scheme.{u}) {x x' : P₂.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ x') :
      (G₂ T).map ((π₂.app ⟨op T⟩).toFunctor.map f).op (a₂ at(T,x')) = a₂ at(T,x) := by
    have h := n₂ ((CoGrothendieck.ι _ T).map f)
    rw [coGrothendieck_map_ι_map] at h
    exact h
  have jbij (T : Scheme.{u}) (y y' : P.fullsubcategory.obj ⟨op T⟩) :
      Function.Bijective (fun e : y ⟶ y' => (j.app ⟨op T⟩).toFunctor.map e) := by
    have : (j.app ⟨op T⟩).toFunctor.Full := (P.prop ⟨op T⟩).fullyFaithfulι.full
    have : (j.app ⟨op T⟩).toFunctor.Faithful := (P.prop ⟨op T⟩).fullyFaithfulι.faithful
    exact ⟨(j.app ⟨op T⟩).toFunctor.map_injective, (j.app ⟨op T⟩).toFunctor.map_surjective⟩
  have e₁ (T : Scheme.{u}) : ((j ≫ f₁).app ⟨op T⟩).toFunctor.IsEquivalence := by
    have b (y y' : P.fullsubcategory.obj ⟨op T⟩) :
        Function.Bijective (fun e : y ⟶ y' => ((j ≫ f₁).app ⟨op T⟩).toFunctor.map e) :=
      (fibrePoints_fst_bijective (p₁ := (π₁.app ⟨op T⟩).toFunctor) (p₂ := (π₂.app ⟨op T⟩).toFunctor) (L := L' T)
        (fun x => a₁ at(T,x)) (fun x => a₂ at(T,x)) (fun {x x'} => l₂ T x x') (n₁' T) _ _
          y.property y'.property).comp (jbij T y y')
    refine { faithful := ⟨fun {y y'} => (b y y').1⟩, full := ⟨fun {y y'} => (b y y').2⟩, essSurj := ⟨fun x => ?_⟩ }
    obtain ⟨p, rfl, hp⟩ := fibrePoints_fst_exists (p₁ := (π₁.app ⟨op T⟩).toFunctor)
      (p₂ := (π₂.app ⟨op T⟩).toFunctor) (L := L' T) (fun x => a₁ at(T,x)) (fun x => a₂ at(T,x)) (s₂ T) x
    exact ⟨⟨p, hp⟩, ⟨Iso.refl _⟩⟩
  have e₂ (T : Scheme.{u}) : ((j ≫ f₂).app ⟨op T⟩).toFunctor.IsEquivalence := by
    have b (y y' : P.fullsubcategory.obj ⟨op T⟩) :
        Function.Bijective (fun e : y ⟶ y' => ((j ≫ f₂).app ⟨op T⟩).toFunctor.map e) :=
      (fibrePoints_snd_bijective (p₁ := (π₁.app ⟨op T⟩).toFunctor) (p₂ := (π₂.app ⟨op T⟩).toFunctor) (L := L' T)
        (fun q => (bij _).1) (fun x => a₁ at(T,x)) (fun x => a₂ at(T,x)) (n₂' T) (fun {x x'} => l₁ T x x') _ _
          y.property y'.property).comp (jbij T y y')
    refine { faithful := ⟨fun {y y'} => (b y y').1⟩, full := ⟨fun {y y'} => (b y y').2⟩, essSurj := ⟨fun x => ?_⟩ }
    obtain ⟨τ, hτ⟩ := (bij _).2 (a₂ at(T,x))
    obtain ⟨p, rfl, hp⟩ := fibrePoints_snd_exists (p₁ := (π₁.app ⟨op T⟩).toFunctor)
      (p₂ := (π₂.app ⟨op T⟩).toFunctor) (L := L' T) (fun x => a₁ at(T,x)) (fun x => a₂ at(T,x)) (s₁ T) x τ hτ
    exact ⟨⟨p, hp⟩, ⟨Iso.refl _⟩⟩
  have (a : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((j ≫ f₁).app a).toFunctor.IsEquivalence := e₁ a.as.unop
  let E := (j ≫ f₁).equivalenceOfIsEquivalence
  let k : P₁.toSchPseudofunctor ⟶ P.fullsubcategory := E.inv
  let ε : k ≫ (j ≫ f₁) ≅ 𝟙 _ := E.counit
  let c : (k ≫ j ≫ f₂) ≫ π₂ ≅ π₁ :=
    α_ k (j ≫ f₂) π₂ ≪≫ whiskerLeftIso k (α_ j f₂ π₂ ≪≫ whiskerLeftIso j cell.symm ≪≫ (α_ j f₁ π₁).symm) ≪≫
      (α_ k (j ≫ f₁) π₁).symm ≪≫ whiskerRightIso ε π₁ ≪≫ λ_ π₁
  refine ⟨k ≫ j ≫ f₂, c, fun T => ?_, fun T x => ?_⟩
  · have h1 : (k.app ⟨op T⟩).toFunctor.IsEquivalence := by
      have h := (j ≫ f₁).equivalenceOfIsEquivalence_inv_app ⟨op T⟩
      change (E.inv.app ⟨op T⟩).toFunctor.IsEquivalence
      rw [h]
      exact inferInstanceAs (((j ≫ f₁).app ⟨op T⟩).toFunctor.inv.IsEquivalence)
    have := e₂ T
    exact inferInstanceAs (((k.app ⟨op T⟩).toFunctor ⋙ ((j ≫ f₂).app ⟨op T⟩).toFunctor).IsEquivalence)
  · let y : P.fullsubcategory.obj ⟨op T⟩ := val(k,T,x)
    let p : CategoricalPullback (π₁.app ⟨op T⟩).toFunctor (π₂.app ⟨op T⟩).toFunctor := y.obj
    let i : x ⟶ p.fst := cell(ε.inv,T,x)
    have hc : cell(c.inv,T,x) = (π₁.app ⟨op T⟩).toFunctor.map i ≫ p.iso.hom := by
      change ((((𝟙 _ ≫ (π₁.app ⟨op T⟩).toFunctor.map i) ≫ 𝟙 _) ≫ ((𝟙 _ ≫ p.iso.hom) ≫ 𝟙 _)) ≫ 𝟙 _) = _
      simp only [Category.id_comp, Category.comp_id]
    have hy : (G₂ T).map p.iso.hom.op (a₂ at(T,p.snd)) = L.app _ (a₁ at(T,p.fst)) := y.property
    rw [hc]
    change (G₂ T).map ((π₁.app ⟨op T⟩).toFunctor.map i ≫ p.iso.hom).op (a₂ at(T,p.snd)) = _
    rw [op_comp, Functor.map_comp]
    refine (congrArg ((G₂ T).map ((π₁.app ⟨op T⟩).toFunctor.map i).op) hy).trans ?_
    exact (NatTrans.naturality_apply (L' T) _ _).symm.trans (congrArg (fun t => L.app _ t) (n₁' T i))

/-- Two maps to a stack whose objects are points of a presheaf over `Q` are isomorphic if they are isomorphic over
`Q` and give the same points. -/
theorem nonempty_iso_of_matching_points {X P Q : StackInGroupoids.{u}}
    (π : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) {F : (CoGrothendieck Q.toSchPseudofunctor)ᵒᵖ ⥤ Type u}
    (a : ∀ w, F.obj (op ((CoGrothendieck.map π).obj w)))
    (n : ∀ {w w'} (f : w ⟶ w'), F.map ((CoGrothendieck.map π).map f).op (a w') = a w)
    (l : ∀ (T : Scheme.{u}) (u u' : P.toSchPseudofunctor.obj ⟨op T⟩) (θ : val(π,T,u) ⟶ val(π,T,u')),
      F.map ((CoGrothendieck.ι _ T).map θ).op (a at(T,u')) = a at(T,u) →
      ∃! e : u ⟶ u', (π.app ⟨op T⟩).toFunctor.map e = θ)
    (f f' : X.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (d : f ≫ π ≅ f' ≫ π)
    (h : ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      F.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map cell(d.hom,T,x)).op (a at(T,val(f',T,x))) =
        a at(T,val(f,T,x))) : Nonempty (f ≅ f') := by
  let W := TauCeti.Stack.twoFiberProduct.{u + 1, u} π π
  let η : P.toSchPseudofunctor ⟶ W := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π π (𝟙 _) (𝟙 _) (Iso.refl _)
  let m : X.toSchPseudofunctor ⟶ W := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π π f f' d
  have n' (T : Scheme.{u}) {x x' : P.toSchPseudofunctor.obj ⟨op T⟩} (e : x ⟶ x') :
      F.map ((CoGrothendieck.ι _ T).map ((π.app ⟨op T⟩).toFunctor.map e)).op (a at(T,x')) = a at(T,x) := by
    have h := n ((CoGrothendieck.ι _ T).map e)
    rw [coGrothendieck_map_ι_map] at h
    exact h
  have inj (T : Scheme.{u}) {x x' : P.toSchPseudofunctor.obj ⟨op T⟩} {e e' : x ⟶ x'}
      (k : (π.app ⟨op T⟩).toFunctor.map e = (π.app ⟨op T⟩).toFunctor.map e') : e = e' :=
    (l T x x' _ (n' T e)).unique rfl k.symm
  obtain ⟨s, ⟨es⟩⟩ := HodgeAtoms.exists_strongTrans_lift_of_fullyFaithful.{u, u+1, u, u+1}
    (F := X.toSchPseudofunctor) (G := P.toSchPseudofunctor) (H := W) m η
    (by
      rintro ⟨⟨T⟩⟩
      have full : (η.app ⟨op T⟩).toFunctor.Full := ⟨fun {x y} e => by
        let e' : (show CategoricalPullback (π.app ⟨op T⟩).toFunctor (π.app ⟨op T⟩).toFunctor from
          (η.app ⟨op T⟩).toFunctor.obj x) ⟶ (η.app ⟨op T⟩).toFunctor.obj y := e
        have hw : (π.app ⟨op T⟩).toFunctor.map e'.fst = (π.app ⟨op T⟩).toFunctor.map e'.snd :=
          (Category.comp_id _).symm.trans (e'.w.trans (Category.id_comp _))
        exact ⟨e'.fst, CategoricalPullback.hom_ext rfl (inj T hw)⟩⟩
      have faithful : (η.app ⟨op T⟩).toFunctor.Faithful := ⟨fun {x y e e'} k =>
        congrArg (fun t : (show CategoricalPullback (π.app ⟨op T⟩).toFunctor (π.app ⟨op T⟩).toFunctor from
          (η.app ⟨op T⟩).toFunctor.obj x) ⟶ (η.app ⟨op T⟩).toFunctor.obj y => t.fst) k⟩
      exact Functor.FullyFaithful.ofFullyFaithful _)
    (by
      rintro ⟨⟨T⟩⟩ x
      obtain ⟨e, he, -⟩ := l T _ _ _ (h T x)
      have := P.isGroupoid T
      refine ⟨val(f,T,x), ⟨CategoricalPullback.mkIso (Iso.refl _) (asIso e) ?_⟩⟩
      change (π.app ⟨op T⟩).toFunctor.map (𝟙 _) ≫ cell(d.hom,T,x) = 𝟙 _ ≫ (π.app ⟨op T⟩).toFunctor.map e
      rw [he, CategoryTheory.Functor.map_id])
  let p₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π π
  let p₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π π
  let i₁ : s ≅ f := (ρ_ s).symm ≪≫ whiskerLeftIso s (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} π π _ _ _).symm ≪≫
    (α_ s η p₁).symm ≪≫ whiskerRightIso es p₁ ≪≫ TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} π π _ _ _
  let i₂ : s ≅ f' := (ρ_ s).symm ≪≫ whiskerLeftIso s (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} π π _ _ _).symm ≪≫
    (α_ s η p₂).symm ≪≫ whiskerRightIso es p₂ ≪≫ TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} π π _ _ _
  exact ⟨i₁.symm ≪≫ i₂⟩

/-- **The square of section stacks of isomorphic families.** Let `U₁` and `U₂` be the stacks of sections of the
families of schemes `K₁` over `M₁` and `K₂` over `M₂`, and let the family `K₁` be isomorphic to the pullback of `K₂`
along `g : M₁ ⟶ M₂`. Then there is a map from `U₁` to `U₂` that forms a Cartesian square with `g` and sends each
section to the corresponding section. -/
theorem exists_cartesian_of_section_stacks {M₁ M₂ U₁ U₂ : StackInGroupoids.{u}}
    (g : M₁.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor) (π₁ : U₁.toSchPseudofunctor ⟶ M₁.toSchPseudofunctor)
    (π₂ : U₂.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor)
    (K₁ : CoGrothendieck M₁.toSchPseudofunctor ⥤ Scheme.{u}) (b₁ : ∀ z, K₁.obj z ⟶ z.base)
    (h₁ : ∀ {z w} (f : z ⟶ w), IsPullback (K₁.map f) (b₁ z) (b₁ w) f.base)
    (K₂ : CoGrothendieck M₂.toSchPseudofunctor ⥤ Scheme.{u}) (b₂ : ∀ z, K₂.obj z ⟶ z.base)
    (h₂ : ∀ {z w} (f : z ⟶ w), IsPullback (K₂.map f) (b₂ z) (b₂ w) f.base)
    (A₁ : SectionStack K₁ b₁ h₁ π₁) (A₂ : SectionStack K₂ b₂ h₂ π₂)
    (Λ : K₁ ⟶ CoGrothendieck.map g ⋙ K₂) (iso : ∀ z, IsIso (Λ.app z))
    (hΛ : ∀ z, Λ.app z ≫ b₂ ((CoGrothendieck.map g).obj z) = b₁ z) :
    ∃ (b : U₁.toSchPseudofunctor ⟶ U₂.toSchPseudofunctor) (c : b ≫ π₂ ≅ π₁ ≫ g),
      IsTwoCartesian b π₁ π₂ g ∧ ∀ (T : Scheme.{u}) (x : U₁.toSchPseudofunctor.obj ⟨op T⟩),
        (A₁.point at(T,x)).1 ≫ Λ.app at(T,val(π₁,T,x)) ≫
          K₂.map ((CoGrothendieck.ι M₂.toSchPseudofunctor T).map cell(c.inv,T,x)) = (A₂.point at(T,val(b,T,x))).1 := by
  obtain ⟨B, spec⟩ := exists_pulled_points g π₂ K₂ b₂ h₂ A₂
  let b₂' := fun z => b₂ ((CoGrothendieck.map g).obj z)
  let h₂' : ∀ {z w} (f : z ⟶ w), IsPullback ((CoGrothendieck.map g ⋙ K₂).map f) (b₂' z) (b₂' w) f.base :=
    fun f => h₂ ((CoGrothendieck.map g).map f)
  let L : sectionPresheaf K₁ b₁ h₁ ⟶ sectionPresheaf (CoGrothendieck.map g ⋙ K₂) b₂' h₂' :=
    { app z := ↾fun s => ⟨s.1 ≫ Λ.app z.unop, by rw [Category.assoc, hΛ, s.2]⟩
      naturality := by
        intro z w f
        ext s
        refine congrArg Subtype.val (sectionPresheaf_map_eq (CoGrothendieck.map g ⋙ K₂) b₂' h₂' f.unop
          ⟨s.1 ≫ Λ.app z.unop, by rw [Category.assoc, hΛ, s.2]⟩
          ⟨((sectionPresheaf K₁ b₁ h₁).map f s).1 ≫ Λ.app w.unop, by
            rw [Category.assoc, hΛ, ((sectionPresheaf K₁ b₁ h₁).map f s).2]⟩ ?_).symm
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Λ.naturality f.unop).symm).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Λ.app z.unop)
          (sectionPresheaf_map_comp K₁ b₁ h₁ f.unop s)).trans (Category.assoc _ _ _)) }
  let q₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π₂
  let q₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π₂
  obtain ⟨φ, c, hφ, hp⟩ := exists_equiv_of_matching_points (P₂ := twoFibreProductStack g π₂) π₁ q₁ L A₁.point B.point
    A₁.natural B.natural A₁.lift B.lift A₁.exists_point B.exists_point (by
      intro z
      have := iso z.unop
      refine ⟨fun s s' e => Subtype.ext ((cancel_mono (Λ.app z.unop)).1 (congrArg Subtype.val e)), fun s => ?_⟩
      refine ⟨⟨s.1 ≫ inv (Λ.app z.unop), ?_⟩, Subtype.ext ?_⟩
      · rw [← hΛ, Category.assoc, IsIso.inv_hom_id_assoc]
        exact s.2
      · exact (Category.assoc _ _ _).trans ((congrArg (s.1 ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))
  let d : (φ ≫ q₂) ≫ π₂ ≅ π₁ ≫ g := α_ φ q₂ π₂ ≪≫
    whiskerLeftIso φ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π₂).symm ≪≫ (α_ φ q₁ g).symm ≪≫ whiskerRightIso c g
  refine ⟨φ ≫ q₂, d, ?_, fun T x => ?_⟩
  · have hc : φ ≫ q₁ ≅ π₁ ≫ 𝟙 _ := c ≪≫ (ρ_ π₁).symm
    have idE : StackInGroupoids.Hom.IsFiberwiseEquiv (X := M₁) (Y := M₁) (𝟙 M₁.toSchPseudofunctor) :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => inferInstanceAs (Functor.IsEquivalence (𝟭 _))
    have sq : IsTwoCartesian (B := twoFibreProductStack g π₂) φ π₁ q₁ (𝟙 M₁.toSchPseudofunctor) :=
      isTwoCartesian_of_isFiberwiseEquiv ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 hφ) idE hc.hom.as
        (fun T => ⟨hc.inv.as.app T, congrArg (fun m => m.as.app T) hc.hom_inv_id,
          congrArg (fun m => m.as.app T) hc.inv_hom_id⟩)
    exact isTwoCartesian_of_iso_bottom (λ_ g)
      (isTwoCartesian_paste_left (HodgeAtoms.isTwoCartesian_snd_fst g π₂) sq rfl rfl)
  · let y : CategoricalPullback (g.app ⟨op T⟩).toFunctor (π₂.app ⟨op T⟩).toFunctor := val(φ,T,x)
    let i : val(π₁,T,x) ⟶ y.fst := cell(c.inv,T,x)
    have hd : cell(d.inv,T,x) = (g.app ⟨op T⟩).toFunctor.map i ≫ y.iso.hom := by
      change (((g.app ⟨op T⟩).toFunctor.map i ≫ 𝟙 _) ≫ y.iso.hom) ≫ 𝟙 _ = _
      simp only [Category.comp_id]
    have e := sectionPresheaf_map_comp (CoGrothendieck.map g ⋙ K₂) b₂' h₂' ((CoGrothendieck.ι _ T).map i) (B.point at(T,y))
    have e' : ((A₁.point at(T,x)).1 ≫ Λ.app at(T,val(π₁,T,x))) ≫
        K₂.map ((CoGrothendieck.ι _ T).map ((g.app ⟨op T⟩).toFunctor.map i)) = (B.point at(T,y)).1 := by
      rw [← coGrothendieck_map_ι_map]
      exact (congrArg (fun t => t.1 ≫ (CoGrothendieck.map g ⋙ K₂).map ((CoGrothendieck.ι _ T).map i)) (hp T x)).symm.trans
        (e.trans (Category.id_comp _))
    refine (congrArg (fun t => (A₁.point at(T,x)).1 ≫ Λ.app at(T,val(π₁,T,x)) ≫
      K₂.map ((CoGrothendieck.ι M₂.toSchPseudofunctor T).map t)) hd).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ K₂.map ((CoGrothendieck.ι _ T).map y.iso.hom)) e').trans (spec T y))
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]

/-- In the square of section stacks, sections of the families that correspond under the isomorphism give maps to the
two section stacks that correspond. -/
theorem nonempty_iso_of_section_marks {M₁ M₂ U₁ U₂ : StackInGroupoids.{u}}
    (g : M₁.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor) (π₁ : U₁.toSchPseudofunctor ⟶ M₁.toSchPseudofunctor)
    (π₂ : U₂.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor)
    (K₁ : CoGrothendieck M₁.toSchPseudofunctor ⥤ Scheme.{u}) (b₁ : ∀ z, K₁.obj z ⟶ z.base)
    (h₁ : ∀ {z w} (f : z ⟶ w), IsPullback (K₁.map f) (b₁ z) (b₁ w) f.base)
    (K₂ : CoGrothendieck M₂.toSchPseudofunctor ⥤ Scheme.{u}) (b₂ : ∀ z, K₂.obj z ⟶ z.base)
    (h₂ : ∀ {z w} (f : z ⟶ w), IsPullback (K₂.map f) (b₂ z) (b₂ w) f.base)
    (A₁ : SectionStack K₁ b₁ h₁ π₁) (A₂ : SectionStack K₂ b₂ h₂ π₂) (Λ : K₁ ⟶ CoGrothendieck.map g ⋙ K₂)
    (b : U₁.toSchPseudofunctor ⟶ U₂.toSchPseudofunctor) (c : b ≫ π₂ ≅ π₁ ≫ g)
    (hb : ∀ (T : Scheme.{u}) (x : U₁.toSchPseudofunctor.obj ⟨op T⟩),
      (A₁.point at(T,x)).1 ≫ Λ.app at(T,val(π₁,T,x)) ≫
        K₂.map ((CoGrothendieck.ι M₂.toSchPseudofunctor T).map cell(c.inv,T,x)) = (A₂.point at(T,val(b,T,x))).1)
    (σ₁ : M₁.toSchPseudofunctor ⟶ U₁.toSchPseudofunctor) (σ₂ : M₂.toSchPseudofunctor ⟶ U₂.toSchPseudofunctor)
    (r₁ : σ₁ ≫ π₁ ≅ 𝟙 _) (r₂ : σ₂ ≫ π₂ ≅ 𝟙 _)
    (k₁ : ∀ z, z.base ⟶ K₁.obj z) (k₂ : ∀ z, z.base ⟶ K₂.obj z)
    (e₁ : ∀ (T : Scheme.{u}) (m : M₁.toSchPseudofunctor.obj ⟨op T⟩) (θ : m ≅ val(π₁,T,val(σ₁,T,m))),
      k₁ at(T,m) ≫ K₁.map ((CoGrothendieck.ι _ T).map θ.hom) = (A₁.point at(T,val(σ₁,T,m))).1)
    (e₂ : ∀ (T : Scheme.{u}) (m : M₂.toSchPseudofunctor.obj ⟨op T⟩) (θ : m ≅ val(π₂,T,val(σ₂,T,m))),
      k₂ at(T,m) ≫ K₂.map ((CoGrothendieck.ι _ T).map θ.hom) = (A₂.point at(T,val(σ₂,T,m))).1)
    (hk : ∀ (T : Scheme.{u}) (m : M₁.toSchPseudofunctor.obj ⟨op T⟩),
      k₁ at(T,m) ≫ Λ.app at(T,m) = k₂ at(T,val(g,T,m))) : Nonempty (σ₁ ≫ b ≅ g ≫ σ₂) := by
  let d : (σ₁ ≫ b) ≫ π₂ ≅ (g ≫ σ₂) ≫ π₂ := α_ σ₁ b π₂ ≪≫ whiskerLeftIso σ₁ c ≪≫ (α_ σ₁ π₁ g).symm ≪≫
    whiskerRightIso r₁ g ≪≫ λ_ g ≪≫ (ρ_ g).symm ≪≫ whiskerLeftIso g r₂.symm ≪≫ (α_ g σ₂ π₂).symm
  refine nonempty_iso_of_matching_points π₂ A₂.point A₂.natural A₂.lift (σ₁ ≫ b) (g ≫ σ₂) d fun T m => ?_
  let J₁ := CoGrothendieck.ι M₁.toSchPseudofunctor T ⋙ K₁
  let J₂ := CoGrothendieck.ι M₂.toSchPseudofunctor T ⋙ K₂
  let x := val(σ₁,T,m)
  let ρ₁ : m ≅ val(π₁,T,x) :=
    { hom := cell(r₁.inv,T,m)
      inv := cell(r₁.hom,T,m)
      hom_inv_id := congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app m) r₁.inv_hom_id
      inv_hom_id := congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app m) r₁.hom_inv_id }
  let ρ₂ : val(g,T,m) ≅ val(π₂,T,val(σ₂,T,val(g,T,m))) :=
    { hom := cell(r₂.inv,T,val(g,T,m))
      inv := cell(r₂.hom,T,val(g,T,m))
      hom_inv_id := congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app val(g,T,m)) r₂.inv_hom_id
      inv_hom_id := congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app val(g,T,m)) r₂.hom_inv_id }
  let γ : val(π₂,T,val(b,T,x)) ≅ val(g,T,val(π₁,T,x)) :=
    { hom := cell(c.hom,T,x)
      inv := cell(c.inv,T,x)
      hom_inv_id := congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app x) c.hom_inv_id
      inv_hom_id := congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app x) c.inv_hom_id }
  have hd : cell(d.hom,T,m) = γ.hom ≫ (g.app ⟨op T⟩).toFunctor.map ρ₁.inv ≫ ρ₂.hom := by
    change 𝟙 _ ≫ γ.hom ≫ 𝟙 _ ≫ (g.app ⟨op T⟩).toFunctor.map ρ₁.inv ≫ 𝟙 _ ≫ 𝟙 _ ≫ ρ₂.hom ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have p₁ : (A₁.point at(T,x)).1 ≫ Λ.app at(T,val(π₁,T,x)) ≫ J₂.map γ.inv = (A₂.point at(T,val(b,T,x))).1 := hb T x
  have p₂ : k₁ at(T,m) ≫ J₁.map ρ₁.hom = (A₁.point at(T,x)).1 := e₁ T m ρ₁
  have p₃ : k₂ at(T,val(g,T,m)) ≫ J₂.map ρ₂.hom = (A₂.point at(T,val(σ₂,T,val(g,T,m)))).1 := e₂ T _ ρ₂
  have nat : J₁.map ρ₁.hom ≫ Λ.app at(T,val(π₁,T,x)) = Λ.app at(T,m) ≫ J₂.map ((g.app ⟨op T⟩).toFunctor.map ρ₁.hom) := by
    have h := Λ.naturality ((CoGrothendieck.ι _ T).map ρ₁.hom)
    rw [Functor.comp_map, coGrothendieck_map_ι_map] at h
    exact h
  have chain {C : Type (u + 1)} [Category.{u} C] {S A A' B B' D E : C} {k : S ⟶ A} {j : A ⟶ A'} {l : A ⟶ B} {l' : A' ⟶ B'}
      {i : B ⟶ B'} {i' : B' ⟶ B} {t : B' ⟶ E} {t' : E ⟶ B'} {r : B ⟶ D} {a : S ⟶ A'} {a' : S ⟶ E} {k' : S ⟶ B}
      {q : S ⟶ D} (h₁ : a ≫ l' ≫ t = a') (h₂ : k ≫ j = a) (h₃ : k ≫ l = k') (h₄ : k' ≫ r = q)
      (n : j ≫ l' = l ≫ i) (e : t ≫ t' = 𝟙 _) (e' : i ≫ i' = 𝟙 _) : a' ≫ t' ≫ i' ≫ r = q := by
    rw [← h₁, ← h₂, ← h₄, ← h₃]
    simp only [Category.assoc]
    rw [reassoc_of% e, reassoc_of% n, reassoc_of% e']
  refine sectionPresheaf_map_eq K₂ b₂ h₂ _ _ _ ?_
  refine (congrArg (fun t => (A₂.point at(T,val(b,T,x))).1 ≫ J₂.map t) hd).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine Eq.trans ?_ (chain (t' := J₂.map γ.hom) (i' := J₂.map ((g.app ⟨op T⟩).toFunctor.map ρ₁.inv)) p₁ p₂ (hk T m) p₃ nat
    (by rw [← Functor.map_comp, γ.inv_hom_id, CategoryTheory.Functor.map_id])
    (by rw [← Functor.map_comp, ← CategoryTheory.Functor.map_comp, ρ₁.hom_inv_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]))
  rw [Functor.map_comp, Functor.map_comp]

end HodgeAtoms.Stack
