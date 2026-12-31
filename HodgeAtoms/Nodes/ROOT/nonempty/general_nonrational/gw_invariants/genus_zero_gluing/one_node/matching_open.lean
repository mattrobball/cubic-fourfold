module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.fibre_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.open_image
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x

/-- A property of the objects of a stack that passes along all arrows to their sources and is local
for flat covers defines a full substack. -/
theorem exists_full_substack (B : StackInGroupoids.{u})
    (C : CoGrothendieck B.toSchPseudofunctor → Prop) (arrow : ∀ {b b'}, (b ⟶ b') → C b' → C b)
    (loc : ∀ (T : Scheme.{u}) (x : B.toSchPseudofunctor.obj ⟨op T⟩) (R : Sieve T),
      R ∈ Scheme.fppfTopology T → (∀ (V : Scheme.{u}) (g : V ⟶ T), R g →
        C at(V,((B.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x))) → C at(T,x)) :
    ∃ (A : StackInGroupoids.{u}) (j : StackInGroupoids.Hom A B),
      (∀ T : Scheme.{u}, (j.app ⟨op T⟩).toFunctor.Full) ∧
      (∀ T : Scheme.{u}, (j.app ⟨op T⟩).toFunctor.Faithful) ∧
      ∀ (T : Scheme.{u}) (x : B.toSchPseudofunctor.obj ⟨op T⟩),
        (j.app ⟨op T⟩).toFunctor.essImage x ↔ C at(T,x) := by
  let P : B.toSchPseudofunctor.ObjectProperty := ⟨fun a x => C at(a.as.unop,x)⟩
  have iso (T : Scheme.{u}) (x y : B.toSchPseudofunctor.obj ⟨op T⟩) (e : x ≅ y)
      (h : C at(T,x)) : C at(T,y) := arrow ((CoGrothendieck.ι _ T).map e.inv) h
  have : P.IsClosedUnderIsomorphisms := by
    constructor
    rintro ⟨⟨T⟩⟩
    constructor
    intro x y e hx
    exact iso T x y e hx
  have : P.IsClosedUnderMapObj := by
    constructor
    rintro ⟨⟨T⟩⟩ ⟨⟨V⟩⟩ x hx ⟨⟨g⟩⟩
    exact arrow (b' := at(T,x)) ⟨g, 𝟙 _⟩ hx
  have st : P.fullsubcategory.IsStack Scheme.fppfTopology :=
    (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun S => B.isGroupoid S.unop) P).mpr fun T x R hR h => loc T x R hR fun V g hg => h g hg
  let A : StackInGroupoids.{u} := ⟨P.fullsubcategory, fun T =>
    show IsGroupoid (P.prop ⟨op T⟩).FullSubcategory from inferInstance, st⟩
  refine ⟨A, P.ι, fun T => (P.prop ⟨op T⟩).fullyFaithfulι.full,
    fun T => (P.prop ⟨op T⟩).fullyFaithfulι.faithful, fun T x => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨y, ⟨e⟩⟩
    exact iso T _ _ e y.property
  · exact ⟨⟨x, h⟩, ⟨Iso.refl x⟩⟩

/-- A fibrewise fully faithful map whose image is given by naturally varying opens of the test
schemes is an open immersion. -/
theorem representableOpenImmersion_of_natural_opens {A P : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A P) (full : ∀ T : Scheme.{u}, (f.app ⟨op T⟩).toFunctor.Full)
    (faithful : ∀ T : Scheme.{u}, (f.app ⟨op T⟩).toFunctor.Faithful)
    (O : ∀ w : CoGrothendieck P.toSchPseudofunctor, w.base.Opens)
    (nat : ∀ {w w' : CoGrothendieck P.toSchPseudofunctor} (g : w ⟶ w'), O w = g.base ⁻¹ᵁ O w')
    (image : ∀ (T : Scheme.{u}) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
      (f.app ⟨op T⟩).toFunctor.essImage x ↔ O at(T,x) = ⊤) :
    representableOpenImmersion P.toSchPseudofunctor A.toSchPseudofunctor f := by
  refine representableOpenImmersion_of_open_essential_image f full faithful fun T x =>
    ⟨O at(T,x), fun V g => (image V _).trans ?_⟩
  have h : O at(V,((P.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) = g ⁻¹ᵁ O at(T,x) :=
    nat (w := at(V,((P.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x))) (w' := at(T,x))
      ⟨g, 𝟙 _⟩
  rw [h, ← top_le_iff]
  constructor
  · rintro h _ ⟨v, rfl⟩
    exact h (show v ∈ (⊤ : V.Opens) from trivial)
  · exact fun h v _ => h ⟨v, rfl⟩

/-- The functor of total categories of a composite is the composite, on arrows. -/
theorem coGrothendieck_map_comp_map {F G H : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (α : F ⟶ G)
    (β : G ⟶ H) {x y : CoGrothendieck F} (f : x ⟶ y) :
    (CoGrothendieck.map (α ≫ β)).map f = (CoGrothendieck.map β).map ((CoGrothendieck.map α).map f) :=
  CoGrothendieck.Hom.ext _ _ rfl (by simp; rfl)

variable {Q P₁ P₂ : StackInGroupoids.{u}} (π₁ : P₁.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
  (π₂ : P₂.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
  {F₁ F₂ : (CoGrothendieck Q.toSchPseudofunctor)ᵒᵖ ⥤ Type u} (L : F₁ ⟶ F₂)
  (a₁ : ∀ w, F₁.obj (op ((CoGrothendieck.map π₁).obj w)))
  (a₂ : ∀ w, F₂.obj (op ((CoGrothendieck.map π₂).obj w)))

set_option quotPrecheck false in
/-- The two members of a pair over `T` match, and lie in the open part. -/
local notation "matched(" O "," T "," b ")" =>
  F₂.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
    (Iso.hom (CategoricalPullback.iso b))).op (a₂ at(T,CategoricalPullback.snd b)) =
      L.app _ (a₁ at(T,CategoricalPullback.fst b)) ∧
    O _ (a₁ at(T,CategoricalPullback.fst b)) = ⊤

/-- Elements over a stack, restricted along an isomorphism of two maps, restrict to each other along
all arrows. -/
theorem presheaf_cell_naturality {B : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (f₁ : B ⟶ P₁.toSchPseudofunctor) (f₂ : B ⟶ P₂.toSchPseudofunctor)
    (n₂ : ∀ {w w'} (f : w ⟶ w'), F₂.map ((CoGrothendieck.map π₂).map f).op (a₂ w') = a₂ w)
    (Θ : CoGrothendieck.map (f₁ ≫ π₁) ⟶ CoGrothendieck.map (f₂ ≫ π₂)) {b b' : CoGrothendieck B}
    (f : b ⟶ b') :
    F₂.map ((CoGrothendieck.map (f₁ ≫ π₁)).map f).op
        (F₂.map (Θ.app b').op (a₂ ((CoGrothendieck.map f₂).obj b'))) =
      F₂.map (Θ.app b).op (a₂ ((CoGrothendieck.map f₂).obj b)) := by
  have e₂ := n₂ ((CoGrothendieck.map f₂).map f)
  rw [← coGrothendieck_map_comp_map] at e₂
  have c {x y z : CoGrothendieck Q.toSchPseudofunctor} (s : x ⟶ y) (t : y ⟶ z) (v : F₂.obj (op z)) :
      F₂.map s.op (F₂.map t.op v) = F₂.map (s ≫ t).op v := by simp
  refine (c _ _ _).trans ((congrArg (fun s => F₂.map (Quiver.Hom.op s)
    (a₂ ((CoGrothendieck.map f₂).obj b'))) (Θ.naturality f)).trans ?_)
  exact (c _ _ _).symm.trans (congrArg (F₂.map (Θ.app b).op) e₂)

private theorem matching_right {B : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (f₁ : B ⟶ P₁.toSchPseudofunctor)
    (n₁ : ∀ {w w'} (f : w ⟶ w'), F₁.map ((CoGrothendieck.map π₁).map f).op (a₁ w') = a₁ w)
    {b b' : CoGrothendieck B} (f : b ⟶ b') :
    F₂.map ((CoGrothendieck.map (f₁ ≫ π₁)).map f).op
        (L.app _ (a₁ ((CoGrothendieck.map f₁).obj b'))) =
      L.app _ (a₁ ((CoGrothendieck.map f₁).obj b)) := by
  have e₁ := n₁ ((CoGrothendieck.map f₁).map f)
  rw [← coGrothendieck_map_comp_map] at e₁
  exact (NatTrans.naturality_apply L _ _).symm.trans (congrArg (fun t => L.app _ t) e₁)

private theorem opens_id {T : Scheme.{u}} (f : T ⟶ T) (h : f = 𝟙 T) (U : T.Opens) :
    f ⁻¹ᵁ U = U := by
  subst h
  rfl

private theorem exists_matching_substack
    (n₁ : ∀ {w w'} (f : w ⟶ w'), F₁.map ((CoGrothendieck.map π₁).map f).op (a₁ w') = a₁ w)
    (n₂ : ∀ {w w'} (f : w ⟶ w'), F₂.map ((CoGrothendieck.map π₂).map f).op (a₂ w') = a₂ w)
    (sep : ∀ (z : CoGrothendieck Q.toSchPseudofunctor) (R : Sieve z.base),
      R ∈ Scheme.fppfTopology z.base → ∀ σ σ' : F₂.obj (op z), (∀ (V : Scheme.{u})
        (g : V ⟶ z.base), R g → ∃ (q : Q.toSchPseudofunctor.obj ⟨op V⟩) (e : at(V,q) ⟶ z),
          e.base = g ∧ F₂.map e.op σ = F₂.map e.op σ') → σ = σ')
    (O₁ : ∀ z : CoGrothendieck Q.toSchPseudofunctor, F₁.obj (op z) → z.base.Opens)
    (o₁ : ∀ {z z' : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ z') σ,
      O₁ z (F₁.map f.op σ) = f.base ⁻¹ᵁ O₁ z' σ) :
    ∃ (A : StackInGroupoids.{u})
      (j : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π₁ π₂),
      (∀ T : Scheme.{u}, (j.app ⟨op T⟩).toFunctor.Full) ∧
      (∀ T : Scheme.{u}, (j.app ⟨op T⟩).toFunctor.Faithful) ∧
      ∀ (T : Scheme.{u}) (b : CategoricalPullback (π₁.app ⟨op T⟩).toFunctor
        (π₂.app ⟨op T⟩).toFunctor), (j.app ⟨op T⟩).toFunctor.essImage b ↔ matched(O₁,T,b) := by
  let B := twoFibreProductStack (X := P₁) (Y := Q) (Z := P₂) π₁ π₂
  let f₁ : B.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst π₁ π₂
  let f₂ : B.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd π₁ π₂
  let cell : f₁ ≫ π₁ ≅ f₂ ≫ π₂ := TauCeti.Stack.twoFiberProduct.iso π₁ π₂
  let v (b : CoGrothendieck B.toSchPseudofunctor) :
      (CoGrothendieck.map (f₁ ≫ π₁)).obj b ⟶ (CoGrothendieck.map (f₂ ≫ π₂)).obj b :=
    (CoGrothendieck.ι Q.toSchPseudofunctor b.base).map
      ((cell.hom.as.app ⟨op b.base⟩).toNatTrans.app b.fiber)
  let C (b : CoGrothendieck B.toSchPseudofunctor) : Prop :=
    F₂.map (v b).op (a₂ ((CoGrothendieck.map f₂).obj b)) =
      L.app _ (a₁ ((CoGrothendieck.map f₁).obj b)) ∧
    O₁ _ (a₁ ((CoGrothendieck.map f₁).obj b)) = ⊤
  have na₁ {w w' : CoGrothendieck P₁.toSchPseudofunctor} (g : w ⟶ w') :
      O₁ _ (a₁ w) = g.base ⁻¹ᵁ O₁ _ (a₁ w') :=
    (congrArg (O₁ _) (n₁ g).symm).trans (o₁ ((CoGrothendieck.map π₁).map g) _)
  have ml {b b' : CoGrothendieck B.toSchPseudofunctor} (f : b ⟶ b') :
      F₂.map ((CoGrothendieck.map (f₁ ≫ π₁)).map f).op
          (F₂.map (v b').op (a₂ ((CoGrothendieck.map f₂).obj b'))) =
        F₂.map (v b).op (a₂ ((CoGrothendieck.map f₂).obj b)) := by
    have h := presheaf_cell_naturality π₁ π₂ a₂ f₁ f₂ n₂ (coGrothendieckMapIso cell).hom f
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app] at h
    exact h
  have arrow {b b' : CoGrothendieck B.toSchPseudofunctor} (f : b ⟶ b') (h : C b') : C b :=
    ⟨(ml f).symm.trans ((congrArg (F₂.map _) h.1).trans
      (matching_right π₁ L a₁ f₁ n₁ f)),
      (na₁ ((CoGrothendieck.map f₁).map f)).trans (by rw [h.2]; rfl)⟩
  exact exists_full_substack B C arrow (by
    intro T x R hR h
    let g' {V : Scheme.{u}} (g : V ⟶ T) :
        at(V,((B.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) ⟶ at(T,x) := ⟨g, 𝟙 _⟩
    refine ⟨sep _ R hR _ _ fun V g hg => ⟨_, (CoGrothendieck.map (f₁ ≫ π₁)).map (g' g), rfl,
      (ml (g' g)).trans ((h V g hg).1.trans
        (matching_right π₁ L a₁ f₁ n₁ (g' g)).symm)⟩, top_le_iff.mp ?_⟩
    intro t _
    obtain ⟨V, g, hg, y, rfl⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR t
    exact ((na₁ ((CoGrothendieck.map f₁).map (g' g))).symm.trans (h V g hg).2).ge
      (show y ∈ (⊤ : V.Opens) from trivial))

private theorem matching_fst_open
    (n₁ : ∀ {w w'} (f : w ⟶ w'), F₁.map ((CoGrothendieck.map π₁).map f).op (a₁ w') = a₁ w)
    (l₂ : ∀ (T : Scheme.{u}) (u u' : P₂.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : (π₂.app ⟨op T⟩).toFunctor.obj u ⟶ (π₂.app ⟨op T⟩).toFunctor.obj u'),
      F₂.map ((CoGrothendieck.ι _ T).map θ).op (a₂ at(T,u')) = a₂ at(T,u) →
      ∃! e : u ⟶ u', (π₂.app ⟨op T⟩).toFunctor.map e = θ)
    (s₂ : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩) (σ : F₂.obj (op at(T,q))),
      ∃ (u : P₂.toSchPseudofunctor.obj ⟨op T⟩) (θ : q ≅ (π₂.app ⟨op T⟩).toFunctor.obj u),
        F₂.map ((CoGrothendieck.ι _ T).map θ.hom).op (a₂ at(T,u)) = σ)
    (O₁ : ∀ z : CoGrothendieck Q.toSchPseudofunctor, F₁.obj (op z) → z.base.Opens)
    (o₁ : ∀ {z z' : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ z') σ,
      O₁ z (F₁.map f.op σ) = f.base ⁻¹ᵁ O₁ z' σ)
    {A : StackInGroupoids.{u}}
    (j : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π₁ π₂)
    (full : ∀ T : Scheme.{u}, (j.app ⟨op T⟩).toFunctor.Full)
    (faith : ∀ T : Scheme.{u}, (j.app ⟨op T⟩).toFunctor.Faithful)
    (image : ∀ (T : Scheme.{u}) (b : CategoricalPullback (π₁.app ⟨op T⟩).toFunctor
      (π₂.app ⟨op T⟩).toFunctor), (j.app ⟨op T⟩).toFunctor.essImage b ↔ matched(O₁,T,b)) :
    representableOpenImmersion P₁.toSchPseudofunctor A.toSchPseudofunctor
      (j ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π₁ π₂) := by
  let f₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π₁ π₂
  let u₁ : A.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor := j ≫ f₁
  have na₁ {w w' : CoGrothendieck P₁.toSchPseudofunctor} (g : w ⟶ w') :
      O₁ _ (a₁ w) = g.base ⁻¹ᵁ O₁ _ (a₁ w') :=
    (congrArg (O₁ _) (n₁ g).symm).trans (o₁ ((CoGrothendieck.map π₁).map g) _)
  let G₁ (T : Scheme.{u}) := (CoGrothendieck.ι Q.toSchPseudofunctor T).op ⋙ F₁
  let G₂ (T : Scheme.{u}) := (CoGrothendieck.ι Q.toSchPseudofunctor T).op ⋙ F₂
  let L' (T : Scheme.{u}) : G₁ T ⟶ G₂ T := Functor.whiskerLeft _ L
  have n₁' (T : Scheme.{u}) {x x' : P₁.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ x') :
      (G₁ T).map ((π₁.app ⟨op T⟩).toFunctor.map f).op (a₁ at(T,x')) = a₁ at(T,x) := by
    have h := n₁ ((CoGrothendieck.ι _ T).map f)
    rw [coGrothendieck_map_ι_map] at h
    exact h
  have mem (T : Scheme.{u}) (y : A.toSchPseudofunctor.obj ⟨op T⟩) :
      matched(O₁,T,(show CategoricalPullback (π₁.app ⟨op T⟩).toFunctor (π₂.app ⟨op T⟩).toFunctor from
        (j.app ⟨op T⟩).toFunctor.obj y)) := (image T _).mp ⟨y, ⟨Iso.refl _⟩⟩
  have jbij (T : Scheme.{u}) (y y' : A.toSchPseudofunctor.obj ⟨op T⟩) :
      Function.Bijective (fun e : y ⟶ y' => (j.app ⟨op T⟩).toFunctor.map e) := by
    have := full T
    have := faith T
    exact ⟨(j.app ⟨op T⟩).toFunctor.map_injective, (j.app ⟨op T⟩).toFunctor.map_surjective⟩
  have bij₁ (T : Scheme.{u}) (y y' : A.toSchPseudofunctor.obj ⟨op T⟩) :
      Function.Bijective (fun e : y ⟶ y' => (u₁.app ⟨op T⟩).toFunctor.map e) :=
    (fibrePoints_fst_bijective (p₁ := (π₁.app ⟨op T⟩).toFunctor)
        (p₂ := (π₂.app ⟨op T⟩).toFunctor) (L := L' T) (fun x => a₁ at(T,x)) (fun x => a₂ at(T,x))
      (fun {x x'} => l₂ T x x') (n₁' T) _ _ (mem T y).1 (mem T y').1).comp (jbij T y y')
  refine representableOpenImmersion_of_natural_opens u₁ (fun T => ⟨fun {x y} => (bij₁ T x y).2⟩)
    (fun T => ⟨fun {x y} => (bij₁ T x y).1⟩) (fun w => O₁ _ (a₁ w)) na₁ fun T x => ⟨?_, ?_⟩
  · rintro ⟨y, ⟨e⟩⟩
    exact (na₁ ((CoGrothendieck.ι _ T).map e.inv)).trans
      (congrArg (fun U : T.Opens => 𝟙 T ⁻¹ᵁ U) (mem T y).2)
  · intro h
    obtain ⟨b, rfl, hb⟩ := fibrePoints_fst_exists (p₁ := (π₁.app ⟨op T⟩).toFunctor)
      (p₂ := (π₂.app ⟨op T⟩).toFunctor) (L := L' T) (fun x => a₁ at(T,x))
      (fun x => a₂ at(T,x)) (s₂ T) x
    obtain ⟨y, ⟨e⟩⟩ := (image T b).mpr ⟨hb, h⟩
    exact ⟨y, ⟨(f₁.app ⟨op T⟩).toFunctor.mapIso e⟩⟩

private theorem matching_snd_open
    (n₂ : ∀ {w w'} (f : w ⟶ w'), F₂.map ((CoGrothendieck.map π₂).map f).op (a₂ w') = a₂ w)
    (l₁ : ∀ (T : Scheme.{u}) (u u' : P₁.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : (π₁.app ⟨op T⟩).toFunctor.obj u ⟶ (π₁.app ⟨op T⟩).toFunctor.obj u'),
      F₁.map ((CoGrothendieck.ι _ T).map θ).op (a₁ at(T,u')) = a₁ at(T,u) →
      ∃! e : u ⟶ u', (π₁.app ⟨op T⟩).toFunctor.map e = θ)
    (s₁ : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩) (σ : F₁.obj (op at(T,q))),
      ∃ (u : P₁.toSchPseudofunctor.obj ⟨op T⟩) (θ : q ≅ (π₁.app ⟨op T⟩).toFunctor.obj u),
        F₁.map ((CoGrothendieck.ι _ T).map θ.hom).op (a₁ at(T,u)) = σ)
    (inj : ∀ z, Function.Injective (L.app z))
    (O₁ : ∀ z : CoGrothendieck Q.toSchPseudofunctor, F₁.obj (op z) → z.base.Opens)
    (O₂ : ∀ z : CoGrothendieck Q.toSchPseudofunctor, F₂.obj (op z) → z.base.Opens)
    (o₂ : ∀ {z z' : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ z') σ,
      O₂ z (F₂.map f.op σ) = f.base ⁻¹ᵁ O₂ z' σ)
    (oL : ∀ z σ, O₂ z (L.app _ σ) = O₁ z σ)
    (onto : ∀ z σ, O₂ z σ = ⊤ → ∃ τ, L.app _ τ = σ)
    {A : StackInGroupoids.{u}}
    (j : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π₁ π₂)
    (full : ∀ T : Scheme.{u}, (j.app ⟨op T⟩).toFunctor.Full)
    (faith : ∀ T : Scheme.{u}, (j.app ⟨op T⟩).toFunctor.Faithful)
    (image : ∀ (T : Scheme.{u}) (b : CategoricalPullback (π₁.app ⟨op T⟩).toFunctor
      (π₂.app ⟨op T⟩).toFunctor), (j.app ⟨op T⟩).toFunctor.essImage b ↔ matched(O₁,T,b)) :
    representableOpenImmersion P₂.toSchPseudofunctor A.toSchPseudofunctor
      (j ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π₁ π₂) := by
  let f₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π₁ π₂
  let u₂ : A.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor := j ≫ f₂
  have na₂ {w w' : CoGrothendieck P₂.toSchPseudofunctor} (g : w ⟶ w') :
      O₂ _ (a₂ w) = g.base ⁻¹ᵁ O₂ _ (a₂ w') :=
    (congrArg (O₂ _) (n₂ g).symm).trans (o₂ ((CoGrothendieck.map π₂).map g) _)
  let G₁ (T : Scheme.{u}) := (CoGrothendieck.ι Q.toSchPseudofunctor T).op ⋙ F₁
  let G₂ (T : Scheme.{u}) := (CoGrothendieck.ι Q.toSchPseudofunctor T).op ⋙ F₂
  let L' (T : Scheme.{u}) : G₁ T ⟶ G₂ T := Functor.whiskerLeft _ L
  have n₂' (T : Scheme.{u}) {x x' : P₂.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ x') :
      (G₂ T).map ((π₂.app ⟨op T⟩).toFunctor.map f).op (a₂ at(T,x')) = a₂ at(T,x) := by
    have h := n₂ ((CoGrothendieck.ι _ T).map f)
    rw [coGrothendieck_map_ι_map] at h
    exact h
  have mem (T : Scheme.{u}) (y : A.toSchPseudofunctor.obj ⟨op T⟩) :
      matched(O₁,T,(show CategoricalPullback (π₁.app ⟨op T⟩).toFunctor (π₂.app ⟨op T⟩).toFunctor from
        (j.app ⟨op T⟩).toFunctor.obj y)) := (image T _).mp ⟨y, ⟨Iso.refl _⟩⟩
  have jbij (T : Scheme.{u}) (y y' : A.toSchPseudofunctor.obj ⟨op T⟩) :
      Function.Bijective (fun e : y ⟶ y' => (j.app ⟨op T⟩).toFunctor.map e) := by
    have := full T
    have := faith T
    exact ⟨(j.app ⟨op T⟩).toFunctor.map_injective, (j.app ⟨op T⟩).toFunctor.map_surjective⟩
  have bij₂ (T : Scheme.{u}) (y y' : A.toSchPseudofunctor.obj ⟨op T⟩) :
      Function.Bijective (fun e : y ⟶ y' => (u₂.app ⟨op T⟩).toFunctor.map e) :=
    (fibrePoints_snd_bijective (p₁ := (π₁.app ⟨op T⟩).toFunctor)
        (p₂ := (π₂.app ⟨op T⟩).toFunctor) (L := L' T) (fun q => inj _) (fun x => a₁ at(T,x))
      (fun x => a₂ at(T,x)) (n₂' T) (fun {x x'} => l₁ T x x') _ _ (mem T y).1 (mem T y').1).comp
        (jbij T y y')
  have key (T : Scheme.{u}) (b : CategoricalPullback (π₁.app ⟨op T⟩).toFunctor
      (π₂.app ⟨op T⟩).toFunctor) (h : F₂.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
        b.iso.hom).op (a₂ at(T,b.snd)) = L.app _ (a₁ at(T,b.fst))) :
      O₂ _ (a₂ at(T,b.snd)) = O₁ _ (a₁ at(T,b.fst)) :=
    (opens_id _ rfl _).symm.trans ((o₂ ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
      b.iso.hom) _).symm.trans ((congrArg (O₂ _) h).trans (oL _ _)))
  refine representableOpenImmersion_of_natural_opens u₂ (fun T => ⟨fun {x y} => (bij₂ T x y).2⟩)
    (fun T => ⟨fun {x y} => (bij₂ T x y).1⟩) (fun w => O₂ _ (a₂ w)) na₂ fun T x => ⟨?_, ?_⟩
  · rintro ⟨y, ⟨e⟩⟩
    exact (na₂ ((CoGrothendieck.ι _ T).map e.inv)).trans
      (congrArg (fun U : T.Opens => 𝟙 T ⁻¹ᵁ U) ((key T _ (mem T y).1).trans (mem T y).2))
  · intro h
    obtain ⟨τ, hτ⟩ := onto _ _ h
    obtain ⟨b, rfl, hb⟩ := fibrePoints_snd_exists (p₁ := (π₁.app ⟨op T⟩).toFunctor)
      (p₂ := (π₂.app ⟨op T⟩).toFunctor) (L := L' T) (fun x => a₁ at(T,x))
      (fun x => a₂ at(T,x)) (s₁ T) x τ hτ
    obtain ⟨y, ⟨e⟩⟩ := (image T b).mpr ⟨hb, (key T b hb).symm.trans h⟩
    exact ⟨y, ⟨(f₂.app ⟨op T⟩).toFunctor.mapIso e⟩⟩

/-- Two families of points over a stack `Q`, of a sheaf `F₂` and of a part `F₁` of it that is
open in the sense that its members are the ones whose open `O₂` is everything. The pairs of
matching points in the open part `O₁` form an open substack of both, containing any pair of
matching sections. -/
theorem exists_matching_open
    (n₁ : ∀ {w w'} (f : w ⟶ w'), F₁.map ((CoGrothendieck.map π₁).map f).op (a₁ w') = a₁ w)
    (n₂ : ∀ {w w'} (f : w ⟶ w'), F₂.map ((CoGrothendieck.map π₂).map f).op (a₂ w') = a₂ w)
    (l₁ : ∀ (T : Scheme.{u}) (u u' : P₁.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : (π₁.app ⟨op T⟩).toFunctor.obj u ⟶ (π₁.app ⟨op T⟩).toFunctor.obj u'),
      F₁.map ((CoGrothendieck.ι _ T).map θ).op (a₁ at(T,u')) = a₁ at(T,u) →
      ∃! e : u ⟶ u', (π₁.app ⟨op T⟩).toFunctor.map e = θ)
    (l₂ : ∀ (T : Scheme.{u}) (u u' : P₂.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : (π₂.app ⟨op T⟩).toFunctor.obj u ⟶ (π₂.app ⟨op T⟩).toFunctor.obj u'),
      F₂.map ((CoGrothendieck.ι _ T).map θ).op (a₂ at(T,u')) = a₂ at(T,u) →
      ∃! e : u ⟶ u', (π₂.app ⟨op T⟩).toFunctor.map e = θ)
    (s₁ : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩) (σ : F₁.obj (op at(T,q))),
      ∃ (u : P₁.toSchPseudofunctor.obj ⟨op T⟩) (θ : q ≅ (π₁.app ⟨op T⟩).toFunctor.obj u),
        F₁.map ((CoGrothendieck.ι _ T).map θ.hom).op (a₁ at(T,u)) = σ)
    (s₂ : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩) (σ : F₂.obj (op at(T,q))),
      ∃ (u : P₂.toSchPseudofunctor.obj ⟨op T⟩) (θ : q ≅ (π₂.app ⟨op T⟩).toFunctor.obj u),
        F₂.map ((CoGrothendieck.ι _ T).map θ.hom).op (a₂ at(T,u)) = σ)
    (inj : ∀ z, Function.Injective (L.app z))
    (sep : ∀ (z : CoGrothendieck Q.toSchPseudofunctor) (R : Sieve z.base),
      R ∈ Scheme.fppfTopology z.base → ∀ σ σ' : F₂.obj (op z), (∀ (V : Scheme.{u})
        (g : V ⟶ z.base), R g → ∃ (q : Q.toSchPseudofunctor.obj ⟨op V⟩) (e : at(V,q) ⟶ z),
          e.base = g ∧ F₂.map e.op σ = F₂.map e.op σ') → σ = σ')
    (O₁ : ∀ z : CoGrothendieck Q.toSchPseudofunctor, F₁.obj (op z) → z.base.Opens)
    (O₂ : ∀ z : CoGrothendieck Q.toSchPseudofunctor, F₂.obj (op z) → z.base.Opens)
    (o₁ : ∀ {z z' : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ z') σ,
      O₁ z (F₁.map f.op σ) = f.base ⁻¹ᵁ O₁ z' σ)
    (o₂ : ∀ {z z' : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ z') σ,
      O₂ z (F₂.map f.op σ) = f.base ⁻¹ᵁ O₂ z' σ)
    (oL : ∀ z σ, O₂ z (L.app _ σ) = O₁ z σ)
    (onto : ∀ z σ, O₂ z σ = ⊤ → ∃ τ, L.app _ τ = σ)
    (t₁ : Q.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor)
    (t₂ : Q.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor) (c : t₁ ≫ π₁ ≅ t₂ ≫ π₂)
    (ht : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩),
      F₂.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
        ((c.hom.as.app ⟨op T⟩).toNatTrans.app q)).op (a₂ at(T,(t₂.app ⟨op T⟩).toFunctor.obj q)) =
          L.app _ (a₁ at(T,(t₁.app ⟨op T⟩).toFunctor.obj q)))
    (hO : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩),
      O₁ _ (a₁ at(T,(t₁.app ⟨op T⟩).toFunctor.obj q)) = ⊤) :
    ∃ (A : StackInGroupoids.{u}) (u₁ : A.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor)
      (u₂ : A.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor)
      (s : Q.toSchPseudofunctor ⟶ A.toSchPseudofunctor),
      representableOpenImmersion P₁.toSchPseudofunctor A.toSchPseudofunctor u₁ ∧
      representableOpenImmersion P₂.toSchPseudofunctor A.toSchPseudofunctor u₂ ∧
      Nonempty (u₁ ≫ π₁ ≅ u₂ ≫ π₂) ∧ Nonempty (s ≫ u₁ ≅ t₁) ∧ Nonempty (s ≫ u₂ ≅ t₂) := by
  obtain ⟨A, j, full, faith, image⟩ := exists_matching_substack π₁ π₂ L a₁ a₂ n₁ n₂ sep O₁ o₁
  let f₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π₁ π₂
  let f₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π₁ π₂
  let l : Q.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π₁ π₂ :=
    TauCeti.Stack.twoFiberProduct.lift π₁ π₂ t₁ t₂ c
  obtain ⟨s, ⟨es⟩⟩ := HodgeAtoms.exists_strongTrans_lift_of_fullyFaithful.{u, u+1, u, u+1}
    (F := Q.toSchPseudofunctor) (G := A.toSchPseudofunctor) (H := TauCeti.Stack.twoFiberProduct.{u + 1, u} π₁ π₂) l j
    (by
      rintro ⟨⟨T⟩⟩
      have := full T
      have := faith T
      exact Functor.FullyFaithful.ofFullyFaithful _)
    (by
      rintro ⟨⟨T⟩⟩ x
      exact (image T _).mpr ⟨ht T x, hO T x⟩)
  refine ⟨A, j ≫ f₁, j ≫ f₂, s,
    matching_fst_open π₁ π₂ L a₁ a₂ n₁ l₂ s₂ O₁ o₁ j full faith image,
    matching_snd_open π₁ π₂ L a₁ a₂ n₂ l₁ s₁ inj O₁ O₂ o₂ oL onto j full faith image,
    ⟨α_ j f₁ π₁ ≪≫ whiskerLeftIso j (TauCeti.Stack.twoFiberProduct.iso π₁ π₂) ≪≫ (α_ j f₂ π₂).symm⟩,
    ⟨(α_ s j f₁).symm ≪≫ whiskerRightIso es f₁ ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst π₁ π₂ t₁ t₂ c⟩,
    ⟨(α_ s j f₂).symm ≪≫ whiskerRightIso es f₂ ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd π₁ π₂ t₁ t₂ c⟩⟩

end HodgeAtoms.Stack
