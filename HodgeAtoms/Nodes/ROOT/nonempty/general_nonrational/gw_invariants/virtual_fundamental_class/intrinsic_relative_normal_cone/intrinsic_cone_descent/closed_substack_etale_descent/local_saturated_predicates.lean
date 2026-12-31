module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates_public.IsLocalObjectProperty

/-!
# Local saturated predicates on a stack

For a pseudofunctor `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` and a property of objects
`P : F.ObjectProperty`, we say `P` is `J`-local if an object whose pullbacks along a
covering sieve all satisfy `P` satisfies `P`. The local closure `P^loc` is the property
of having a covering sieve on which all pullbacks satisfy `P`.
-/

@[expose] public section

universe v' u' v u

open CategoryTheory Bicategory Opposite

namespace HodgeAtoms.SmoothArtin

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}


/-- The local closure `P^loc`: `P^loc_T(x)` holds if there is a covering sieve `R ∈ J(T)`
such that `P (f^* x)` holds for every arrow `f : T' ⟶ T` in `R`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates.local_closure"]
def localClosure (P : F.ObjectProperty) : F.ObjectProperty where
  prop X x := ∃ R : Sieve X.as.unop, R ∈ J X.as.unop ∧
    ∀ ⦃T' : C⦄ (f : T' ⟶ X.as.unop), R f →
      P.prop ⟨op T'⟩ ((F.map f.op.toLoc).toFunctor.obj x)

/-- For a stack `F` with groupoid fibres and a property `P` closed under isomorphisms and
restriction, the full subpseudofunctor `P.fullsubcategory` is a `J`-stack if and only if
`P` is `J`-local. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates.fullsubcategory_is_stack_iff"]
theorem fullsubcategory_isStack_iff [F.IsStack J] (_hF : ∀ S : Cᵒᵖ, IsGroupoid (F.obj ⟨S⟩))
    (P : F.ObjectProperty) [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderMapObj] :
    P.fullsubcategory.IsStack J ↔ IsLocalObjectProperty J P := by
  -- the structure isomorphisms of `P.fullsubcategory` are those of `F`
  have hcomp {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
      (h : f ≫ g = fg) (M : P.Obj X) :
      ((P.fullsubcategory.mapComp' f g fg h).hom.toNatTrans.app M).hom =
        (F.mapComp' f g fg h).hom.toNatTrans.app M.obj ∧
      ((P.fullsubcategory.mapComp' f g fg h).inv.toNatTrans.app M).hom =
        (F.mapComp' f g fg h).inv.toNatTrans.app M.obj := by
    subst h
    exact ⟨by simp [Pseudofunctor.mapComp'_eq_mapComp]; rfl,
      by simp [Pseudofunctor.mapComp'_eq_mapComp]; rfl⟩
  have hpull ⦃X₁ X₂ : C⦄ ⦃M₁ : P.Obj (.mk (op X₁))⦄ ⦃M₂ : P.Obj (.mk (op X₂))⦄ ⦃Y : C⦄
      ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
      (φ : (P.fullsubcategory.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
        (P.fullsubcategory.map f₂.op.toLoc).toFunctor.obj M₂) ⦃Y' : C⦄
      (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
      (hgf₂ : g ≫ f₂ = gf₂) :
      (Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ g gf₁ gf₂ hgf₁ hgf₂).hom =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) (M₁ := M₁.obj) (M₂ := M₂.obj)
          (f₁ := f₁) (f₂ := f₂) φ.hom g gf₁ gf₂ hgf₁ hgf₂ := by
    unfold Pseudofunctor.LocallyDiscreteOpToCat.pullHom
    rw [← (hcomp _ _ _ _ _).1, ← (hcomp _ _ _ _ _).2]
    rfl
  have hobj {S : C} (R : Sieve S) (M : P.Obj (.mk (op S))) ⦃Y : C⦄ (q : Y ⟶ S)
      ⦃i₁ i₂ : R.arrows.category⦄ (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
      (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q) :
      (((P.fullsubcategory.toDescentData (fun i : R.arrows.category ↦ i.obj.hom)).obj M).hom
        q f₁ f₂ hf₁ hf₂).hom =
        ((F.toDescentData (fun i : R.arrows.category ↦ i.obj.hom)).obj M.obj).hom
          q f₁ f₂ hf₁ hf₂ :=
    congr_arg₂ (· ≫ ·)
      (hcomp i₁.obj.hom.op.toLoc f₁.op.toLoc q.op.toLoc (by rw [← hf₁]; rfl) M).2
      (hcomp i₂.obj.hom.op.toLoc f₂.op.toLoc q.op.toLoc (by rw [← hf₂]; rfl) M).1
  constructor
  · intro hP T x R hR hx
    let f := fun (i : R.arrows.category) ↦ i.obj.hom
    -- the descent datum of `x` lies in `P.fullsubcategory`
    let D : P.fullsubcategory.DescentData f :=
      { obj i := ⟨(F.map (f i).op.toLoc).toFunctor.obj x, hx _ i.property⟩
        hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
          ObjectProperty.homMk (((F.toDescentData f).obj x).hom q f₁ f₂ hf₁ hf₂)
        pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
          apply ObjectProperty.hom_ext
          exact (hpull _ _ _ _ _ _).trans
            (((F.toDescentData f).obj x).pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
        hom_self Y q i g hg := by
          apply ObjectProperty.hom_ext
          exact ((F.toDescentData f).obj x).hom_self q g hg
        hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
          apply ObjectProperty.hom_ext
          exact ((F.toDescentData f).obj x).hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃ }
    have := Pseudofunctor.IsStack.essSurj_of_sieve P.fullsubcategory R hR
    obtain ⟨y, ⟨e⟩⟩ : ∃ y, Nonempty ((P.fullsubcategory.toDescentData f).obj y ≅ D) :=
      ⟨_, ⟨(P.fullsubcategory.toDescentData f).objObjPreimageIso D⟩⟩
    -- the glued object `y` of `P.fullsubcategory` has the same descent datum as `x` in `F`
    let e' : (F.toDescentData f).obj y.obj ≅ (F.toDescentData f).obj x :=
      Pseudofunctor.DescentData.isoMk (fun i ↦ (P.prop _).ι.mapIso
        { hom := e.hom.hom i
          inv := e.inv.hom i
          hom_inv_id := congr_arg (fun φ ↦ Pseudofunctor.DescentData.Hom.hom φ i) e.hom_inv_id
          inv_hom_id := congr_arg (fun φ ↦ Pseudofunctor.DescentData.Hom.hom φ i) e.inv_hom_id })
        (fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ (congr_arg (fun φ ↦ φ.hom)
          (e.hom.comm q f₁ f₂ hf₁ hf₂)).trans
            (congr_arg (· ≫ _) (hobj R y q f₁ f₂ hf₁ hf₂)))
    exact (P.prop _).prop_of_iso ((F.isPrestackFor' R hR).fullyFaithful.preimageIso e') y.property
  · intro hP
    refine Pseudofunctor.IsStack.of_isStackFor fun S R hR ↦ ?_
    let f := fun (i : R.arrows.category) ↦ i.obj.hom
    have hFF := (F.isPrestackFor' R hR).fullyFaithful
    have := Pseudofunctor.IsStack.essSurj_of_sieve F R hR
    rw [Pseudofunctor.isStackFor_iff]
    have : (P.fullsubcategory.toDescentData f).Faithful := ⟨fun {M N} φ ψ h ↦ by
      apply ObjectProperty.hom_ext
      apply hFF.map_injective
      ext i
      exact congr_arg (fun g ↦ (g.hom i).hom) h⟩
    have : (P.fullsubcategory.toDescentData f).Full := ⟨fun {M N} g ↦ by
      let g' : (F.toDescentData f).obj M.obj ⟶ (F.toDescentData f).obj N.obj :=
        { hom i := (g.hom i).hom
          comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
            (congr_arg (_ ≫ ·) (hobj R N q f₁ f₂ hf₁ hf₂)).symm.trans
              ((congr_arg (fun φ ↦ φ.hom) (g.comm q f₁ f₂ hf₁ hf₂)).trans
                (congr_arg (· ≫ _) (hobj R M q f₁ f₂ hf₁ hf₂))) }
      refine ⟨ObjectProperty.homMk (hFF.preimage g'), ?_⟩
      ext i
      apply ObjectProperty.hom_ext
      exact congr_arg (fun φ ↦ φ.hom i) (hFF.map_preimage g')⟩
    have : (P.fullsubcategory.toDescentData f).EssSurj := ⟨fun D ↦ by
      -- glue the underlying descent datum in `F`, then use that `P` is local
      let D' : F.DescentData f :=
        { obj i := (D.obj i).obj
          hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := (D.hom q f₁ f₂ hf₁ hf₂).hom
          pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
            (hpull _ _ _ _ _ _).symm.trans (congr_arg (fun φ ↦ φ.hom)
              (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂))
          hom_self Y q i g hg := congr_arg (fun φ ↦ φ.hom) (D.hom_self q g hg)
          hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
            congr_arg (fun φ ↦ φ.hom) (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃) }
      obtain ⟨x, ⟨e⟩⟩ : ∃ x, Nonempty ((F.toDescentData f).obj x ≅ D') :=
        ⟨_, ⟨(F.toDescentData f).objObjPreimageIso D'⟩⟩
      let e₀ (i : R.arrows.category) : (F.map (f i).op.toLoc).toFunctor.obj x ≅ D'.obj i :=
        { hom := e.hom.hom i
          inv := e.inv.hom i
          hom_inv_id := congr_arg (fun φ ↦ Pseudofunctor.DescentData.Hom.hom φ i) e.hom_inv_id
          inv_hom_id := congr_arg (fun φ ↦ Pseudofunctor.DescentData.Hom.hom φ i) e.inv_hom_id }
      have hx : P.prop _ x := hP x R hR fun T' g hg ↦
        (P.prop _).prop_of_iso (e₀ ⟨Over.mk g, hg⟩).symm (D.obj ⟨Over.mk g, hg⟩).property
      refine ⟨⟨x, hx⟩, ⟨Pseudofunctor.DescentData.isoMk
        (fun i ↦ ObjectProperty.isoMk _ (e₀ i)) ?_⟩⟩
      intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
      apply ObjectProperty.hom_ext
      exact (e.hom.comm q f₁ f₂ hf₁ hf₂).trans
        (congr_arg (· ≫ _) (hobj R ⟨x, hx⟩ q f₁ f₂ hf₁ hf₂).symm)⟩
    exact { }

/-- Local saturated predicates on a groupoid-valued `J`-stack `F`. For `P` closed under
isomorphisms and restriction: `P.fullsubcategory` is a `J`-stack iff `P` is `J`-local;
`P^loc` is restriction-stable, saturated, `J`-local, contains `P` and is the least such;
it is monotone and idempotent, can be checked on any covering sieve, and fixes `J`-local
predicates; and it commutes with inverse images along strong transformations `E ⟶ F`
of groupoid-valued `J`-stacks. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates"]
theorem local_saturated_predicates [F.IsStack J] (hF : ∀ S : Cᵒᵖ, IsGroupoid (F.obj ⟨S⟩))
    (P : F.ObjectProperty) [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderMapObj] :
    (P.fullsubcategory.IsStack J ↔ IsLocalObjectProperty J P) ∧
    (localClosure J P).IsClosedUnderMapObj ∧
    (localClosure J P).IsClosedUnderIsomorphisms ∧
    IsLocalObjectProperty J (localClosure J P) ∧
    (∀ (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X), P.prop X x → (localClosure J P).prop X x) ∧
    (∀ Q : F.ObjectProperty, Q.IsClosedUnderIsomorphisms → Q.IsClosedUnderMapObj →
      IsLocalObjectProperty J Q →
      (∀ (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X), P.prop X x → Q.prop X x) →
      ∀ (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X), (localClosure J P).prop X x → Q.prop X x) ∧
    (∀ Q : F.ObjectProperty,
      (∀ (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X), P.prop X x → Q.prop X x) →
      ∀ (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X),
        (localClosure J P).prop X x → (localClosure J Q).prop X x) ∧
    (∀ (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X),
      (localClosure J (localClosure J P)).prop X x ↔ (localClosure J P).prop X x) ∧
    (∀ ⦃T : C⦄ (x : F.obj ⟨op T⟩) (R : Sieve T), R ∈ J T →
      ((localClosure J P).prop ⟨op T⟩ x ↔ ∀ ⦃T' : C⦄ (f : T' ⟶ T), R f →
        (localClosure J P).prop ⟨op T'⟩ ((F.map f.op.toLoc).toFunctor.obj x))) ∧
    (IsLocalObjectProperty J P →
      ∀ (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X), (localClosure J P).prop X x ↔ P.prop X x) ∧
    (∀ (E : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}), E.IsStack J →
      (∀ S : Cᵒᵖ, IsGroupoid (E.obj ⟨S⟩)) → ∀ h : Pseudofunctor.StrongTrans E F,
      ∀ (X : LocallyDiscrete Cᵒᵖ) (y : E.obj X),
        (localClosure J (⟨fun X ↦ (P.prop X).inverseImage (h.app X).toFunctor⟩ :
          E.ObjectProperty)).prop X y ↔
          (localClosure J P).prop X ((h.app X).toFunctor.obj y)) := by
  -- restriction along a composite agrees with iterated restriction, up to saturation
  have key {Q : F.ObjectProperty} [Q.IsClosedUnderIsomorphisms] {T T' T'' : C}
      (g : T' ⟶ T) (f : T'' ⟶ T') (x : F.obj ⟨op T⟩) :
      Q.prop ⟨op T''⟩ ((F.map (f ≫ g).op.toLoc).toFunctor.obj x) ↔
        Q.prop ⟨op T''⟩ ((F.map f.op.toLoc).toFunctor.obj
          ((F.map g.op.toLoc).toFunctor.obj x)) :=
    (Q.prop _).prop_iff_of_iso ((Cat.Hom.toNatIso (F.mapComp g.op.toLoc f.op.toLoc)).app x)
  have stable {Q : F.ObjectProperty} [Q.IsClosedUnderIsomorphisms] :
      (localClosure J Q).IsClosedUnderMapObj := by
    refine ⟨fun {X Y} M ⟨R, hR, hRQ⟩ g ↦ ⟨R.pullback g.as.unop,
      J.pullback_stable _ hR, fun T'' f hf ↦ ?_⟩⟩
    exact (key g.as.unop f M).1 (hRQ _ hf)
  have sat {Q : F.ObjectProperty} [Q.IsClosedUnderIsomorphisms] :
      (localClosure J Q).IsClosedUnderIsomorphisms := by
    refine ⟨fun X ↦ ⟨fun {x x'} e ⟨R, hR, hRQ⟩ ↦ ⟨R, hR, fun T' f hf ↦ ?_⟩⟩⟩
    exact (Q.prop _).prop_of_iso ((F.map f.op.toLoc).toFunctor.mapIso e) (hRQ f hf)
  have local' {Q : F.ObjectProperty} [Q.IsClosedUnderIsomorphisms] :
      IsLocalObjectProperty J (localClosure J Q) := by
    intro T x R hR hRx
    choose S hS hSQ using hRx
    refine ⟨Sieve.bind R.arrows (fun _ f hf ↦ S f hf), J.bind_covering hR hS, ?_⟩
    rintro T'' _ ⟨T', g, f, hf, hg, rfl⟩
    exact (key f g x).2 (hSQ f hf g hg)
  have contains {Q : F.ObjectProperty} [Q.IsClosedUnderMapObj] (X : LocallyDiscrete Cᵒᵖ)
      (x : F.obj X) (hx : Q.prop X x) : (localClosure J Q).prop X x :=
    ⟨⊤, J.top_mem _, fun _ f _ ↦ Q.map_obj hx f.op.toLoc⟩
  have least {P Q : F.ObjectProperty} (hQ : IsLocalObjectProperty J Q)
      (hPQ : ∀ (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X), P.prop X x → Q.prop X x)
      (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X) (hx : (localClosure J P).prop X x) :
      Q.prop X x := by
    obtain ⟨R, hR, hRP⟩ := hx
    exact hQ x R hR fun _ f hf ↦ hPQ _ _ (hRP f hf)
  have hstable := stable (Q := P)
  have hsat := sat (Q := P)
  refine ⟨fullsubcategory_isStack_iff J hF P, hstable, hsat, local', contains, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact fun Q _ _ hQ hPQ ↦ least hQ hPQ
  · rintro Q hPQ X x ⟨R, hR, hRP⟩
    exact ⟨R, hR, fun _ f hf ↦ hPQ _ _ (hRP f hf)⟩
  · exact fun X x ↦ ⟨least local' (fun _ _ h ↦ h) X x, contains X x⟩
  · intro T x R hR
    exact ⟨fun hx T' f _ ↦ hstable.map_obj hx f.op.toLoc, fun hx ↦ local' x R hR hx⟩
  · exact fun hP X x ↦ ⟨least hP (fun _ _ h ↦ h) X x, contains X x⟩
  · intro E _ _ h X y
    have nat {T' : C} (f : T' ⟶ X.as.unop) :
        P.prop ⟨op T'⟩ ((h.app ⟨op T'⟩).toFunctor.obj ((E.map f.op.toLoc).toFunctor.obj y)) ↔
          P.prop ⟨op T'⟩ ((F.map f.op.toLoc).toFunctor.obj ((h.app X).toFunctor.obj y)) :=
      (P.prop _).prop_iff_of_iso ((Cat.Hom.toNatIso (h.naturality f.op.toLoc)).app y)
    exact ⟨fun ⟨R, hR, hRP⟩ ↦ ⟨R, hR, fun _ f hf ↦ (nat f).1 (hRP f hf)⟩,
      fun ⟨R, hR, hRP⟩ ↦ ⟨R, hR, fun _ f hf ↦ (nat f).2 (hRP f hf)⟩⟩

end HodgeAtoms.SmoothArtin
