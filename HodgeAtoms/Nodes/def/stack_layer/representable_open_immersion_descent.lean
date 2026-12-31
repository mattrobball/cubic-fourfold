module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Representable open immersions of stacks descend along covers

If the base change of a morphism of stacks along a morphism that is fppf locally surjective on
objects is a representable open immersion, then so is the morphism. -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
/-- Restriction of an object of a stack along a morphism of test schemes. -/
local notation "res" Z:max g:max z:max =>
  (((StackInGroupoids.toSchPseudofunctor Z).map (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj
    z)

/-- The morphism of schemes under a section of the stack of a scheme. -/
local notation "pt" s:max => Pseudofunctor.ofPresheaf.objEquiv _ s

/-- Morphisms between two objects of a stack are unique if they are so on a covering sieve. -/
private theorem unique_hom_of_sieve (Z : StackInGroupoids.{u}) {V : Scheme.{u}} (R : Sieve V)
    (hR : R ∈ Scheme.fppfTopology V) (z z' : Z.toSchPseudofunctor.obj ⟨op V⟩)
    (h : ∀ ⦃V' : Scheme.{u}⦄ (g : V' ⟶ V), R g → Nonempty (Unique (res Z g z ⟶ res Z g z'))) :
    Nonempty (Unique (z ⟶ z')) := by
  have := Z.isStack
  have ff := (Z.toSchPseudofunctor.isPrestackFor' R hR).fullyFaithful
  have iso : ∀ {X Y : Scheme.{u}} (i : X ⟶ V) (a : Y ⟶ X) (q : Y ⟶ V) (_ : a ≫ i = q)
      (w : Z.toSchPseudofunctor.obj ⟨op V⟩), Nonempty (res Z q w ≅ res Z a (res Z i w)) :=
    fun i a q e w => ⟨(Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp' i.op.toLoc a.op.toLoc
      q.op.toLoc (by rw [← e]; rfl))).app w⟩
  have uq : ∀ i : R.arrows.category,
      Unique (res Z i.obj.hom z ⟶ res Z i.obj.hom z') := fun i =>
    Classical.choice (h i.obj.hom i.property)
  let φ : (Z.toSchPseudofunctor.toDescentData (fun i : R.arrows.category => i.obj.hom)).obj z ⟶
      (Z.toSchPseudofunctor.toDescentData (fun i : R.arrows.category => i.obj.hom)).obj z' :=
    { hom := fun i => (uq i).default
      comm := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => by
        have hq : R q := by
          rw [← hf₁]
          exact R.downward_closed i₁.property f₁
        obtain ⟨e₁⟩ := iso i₁.obj.hom f₁ q hf₁ z
        obtain ⟨e₂⟩ := iso i₂.obj.hom f₂ q hf₂ z'
        obtain ⟨u⟩ := h q hq
        have : Subsingleton (res Z f₁ (res Z i₁.obj.hom z) ⟶ res Z f₂ (res Z i₂.obj.hom z')) :=
          (Iso.homCongr e₁ e₂).symm.subsingleton
        exact Subsingleton.elim (α := res Z f₁ (res Z i₁.obj.hom z) ⟶
          res Z f₂ (res Z i₂.obj.hom z')) _ _ }
  refine ⟨⟨⟨ff.preimage φ⟩, fun m => ff.map_injective ?_⟩⟩
  refine Pseudofunctor.DescentData.hom_ext fun i => ?_
  exact ((uq i).uniq _).trans ((uq i).uniq _).symm

/-- A morphism from a stack to the stack of a scheme commutes with restriction of sections. -/
private theorem pt_res (Z : StackInGroupoids.{u}) {T : Scheme.{u}}
    (p : Z.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) {V V' : Scheme.{u}}
    (g : V' ⟶ V) (z : Z.toSchPseudofunctor.obj ⟨op V⟩) :
    (pt ((p.app ⟨op V'⟩).toFunctor.obj (res Z g z)) : V' ⟶ T) =
      g ≫ (pt ((p.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T) :=
  Pseudofunctor.ofPresheaf.eq_of_hom ((p.naturality g.op.toLoc).hom.toNatTrans.app z)

/-- The sieve of the arrows whose composite to `T` factors through a member of a cover of `T`
is covering. -/
private theorem exists_factor_sieve {T V : Scheme.{u}} {ι : Type u} {U : ι → Scheme.{u}}
    (g : ∀ i, U i ⟶ T) (hg : Sieve.ofArrows U g ∈ Scheme.fppfTopology T) (a : V ⟶ T) :
    ∃ R ∈ Scheme.fppfTopology V, ∀ ⦃V' : Scheme.{u}⦄ (f : V' ⟶ V), R f →
      ∃ (i : ι) (v : V' ⟶ U i), f ≫ a = v ≫ g i := by
  refine ⟨_, Scheme.fppfTopology.pullback_stable a hg, fun V' f hf => ?_⟩
  rw [Sieve.pullback_apply, Sieve.mem_ofArrows_iff] at hf
  exact hf

/-- A representable open immersion can be recognised locally on the target: if the second
projection to `h_T` has, over the members of a cover, unique morphisms and the image of an open,
then it has unique morphisms and the image of an open over `T`. -/
private theorem exists_open_of_local (Z : StackInGroupoids.{u}) {T : Scheme.{u}}
    (p : Z.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) {ι : Type u}
    (U : ι → Scheme.{u}) (g : ∀ i, U i ⟶ T) (hg : Sieve.ofArrows U g ∈ Scheme.fppfTopology T)
    [∀ i, Flat (g i)] [∀ i, LocallyOfFinitePresentation (g i)]
    (hsurj : ∀ t : T, ∃ i, t ∈ Set.range (g i)) (W : ∀ i, (U i).Opens)
    (hlift : ∀ (i : ι) (V : Scheme.{u}) (v : V ⟶ U i),
      (∃ z : Z.toSchPseudofunctor.obj ⟨op V⟩, (pt ((p.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T) =
        v ≫ g i) ↔ Set.range v ⊆ W i)
    (huniq : ∀ (i : ι) (V : Scheme.{u}) (v : V ⟶ U i) (z z' : Z.toSchPseudofunctor.obj ⟨op V⟩),
      (pt ((p.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T) = v ≫ g i →
      (pt ((p.app ⟨op V⟩).toFunctor.obj z') : V ⟶ T) = v ≫ g i → Nonempty (Unique (z ⟶ z'))) :
    ∃ O : T.Opens,
      (∀ (V : Scheme.{u}) (z z' : Z.toSchPseudofunctor.obj ⟨op V⟩),
        (pt ((p.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T) =
          pt ((p.app ⟨op V⟩).toFunctor.obj z') → Nonempty (Unique (z ⟶ z'))) ∧
      ∀ (V : Scheme.{u}) (a : V ⟶ T),
        (∃ z : Z.toSchPseudofunctor.obj ⟨op V⟩,
          (pt ((p.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T) = a) ↔ Set.range a ⊆ O := by
  have uniq : ∀ (V : Scheme.{u}) (z z' : Z.toSchPseudofunctor.obj ⟨op V⟩),
      (pt ((p.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T) =
        pt ((p.app ⟨op V⟩).toFunctor.obj z') → Nonempty (Unique (z ⟶ z')) := by
    intro V z z' e
    obtain ⟨R, hR, h⟩ := exists_factor_sieve g hg (pt ((p.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T)
    refine unique_hom_of_sieve Z R hR z z' fun V' f hf => ?_
    obtain ⟨i, v, hv⟩ := h f hf
    exact huniq i V' v _ _ ((pt_res Z p f z).trans hv)
      ((pt_res Z p f z').trans ((congrArg (f ≫ ·) e.symm).trans hv))
  let O : T.Opens := ⨆ i, ⟨g i '' W i, (g i).isOpenMap _ (W i).isOpen⟩
  have memO : ∀ t : T, t ∈ O ↔ ∃ i, ∃ y ∈ W i, g i y = t := fun t => by
    simp only [O, TopologicalSpace.Opens.mem_iSup]
    rfl
  have saturated : ∀ (i : ι) (x : U i), g i x ∈ O → x ∈ W i := by
    intro i x hx
    obtain ⟨k, y, hy, e⟩ := (memO _).mp hx
    obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := g i) (g := g k) x y e.symm
    let s := (pullback (g i) (g k)).fromSpecResidueField w
    have hs : ∀ q : Spec ((pullback (g i) (g k)).residueField w), s q = w := fun q => by
      have h : s q ∈ Set.range s := ⟨q, rfl⟩
      rw [Scheme.range_fromSpecResidueField] at h
      exact h
    have hk : Set.range (s ≫ pullback.snd (g i) (g k)) ⊆ W k := by
      rintro _ ⟨q, rfl⟩
      rw [Scheme.Hom.comp_apply, hs, hw₂]
      exact hy
    obtain ⟨z, hz⟩ := (hlift k _ _).mpr hk
    have hi := (hlift i _ (s ≫ pullback.fst (g i) (g k))).mp
      ⟨z, hz.trans (by rw [Category.assoc, Category.assoc, pullback.condition])⟩
    have q : Spec ((pullback (g i) (g k)).residueField w) := Classical.choice inferInstance
    have := hi ⟨q, rfl⟩
    rwa [Scheme.Hom.comp_apply, hs, hw₁] at this
  refine ⟨O, uniq, fun V a => ⟨?_, fun ha => ?_⟩⟩
  · rintro ⟨z, rfl⟩ _ ⟨x, rfl⟩
    let a : V ⟶ T := pt ((p.app ⟨op V⟩).toFunctor.obj z)
    obtain ⟨i, y, hy⟩ := hsurj (a x)
    obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := g i) x y hy.symm
    let s := (pullback a (g i)).fromSpecResidueField w
    have hs : ∀ q : Spec ((pullback a (g i)).residueField w), s q = w := fun q => by
      have h : s q ∈ Set.range s := ⟨q, rfl⟩
      rw [Scheme.range_fromSpecResidueField] at h
      exact h
    have hi := (hlift i _ (s ≫ pullback.snd a (g i))).mp
      ⟨res Z (s ≫ pullback.fst a (g i)) z, (pt_res Z p _ z).trans
        (show (s ≫ pullback.fst a (g i)) ≫ a = _ by
          rw [Category.assoc, Category.assoc, pullback.condition])⟩
    have q : Spec ((pullback a (g i)).residueField w) := Classical.choice inferInstance
    have h := hi ⟨q, rfl⟩
    rw [Scheme.Hom.comp_apply, hs, hw₂] at h
    exact (memO _).mpr ⟨i, y, h, hy⟩
  · obtain ⟨R, hR, h⟩ := exists_factor_sieve g hg a
    have loc : ∀ i : R.arrows.category, ∃ z : Z.toSchPseudofunctor.obj ⟨op i.obj.left⟩,
        (pt ((p.app ⟨op i.obj.left⟩).toFunctor.obj z) : i.obj.left ⟶ T) = i.obj.hom ≫ a := by
      intro i
      obtain ⟨k, v, hv⟩ := h i.obj.hom i.property
      have hr : Set.range v ⊆ W k := by
        rintro _ ⟨x, rfl⟩
        refine saturated k _ ?_
        rw [← Scheme.Hom.comp_apply, ← hv]
        exact ha ⟨_, rfl⟩
      obtain ⟨z, hz⟩ := (hlift k _ v).mpr hr
      exact ⟨z, hz.trans hv.symm⟩
    choose z hz using loc
    have := Z.isStack
    have sub : ∀ (Y : Scheme.{u}) (x y : Z.toSchPseudofunctor.obj ⟨op Y⟩),
        Subsingleton (x ⟶ y) := fun Y x y => ⟨fun m n => by
      obtain ⟨w⟩ := uniq Y x y (Pseudofunctor.ofPresheaf.eq_of_hom
        ((p.app ⟨op Y⟩).toFunctor.map m))
      exact (w.uniq m).trans (w.uniq n).symm⟩
    have hom : ∀ (Y : Scheme.{u}) (q : Y ⟶ V) (i₁ i₂ : R.arrows.category) (f₁ : Y ⟶ i₁.obj.left)
        (f₂ : Y ⟶ i₂.obj.left), f₁ ≫ i₁.obj.hom = q → f₂ ≫ i₂.obj.hom = q →
        Nonempty (res Z f₁ (z i₁) ⟶ res Z f₂ (z i₂)) := fun Y q i₁ i₂ f₁ f₂ h₁ h₂ => by
      have e : ∀ (i : R.arrows.category) (f : Y ⟶ i.obj.left), f ≫ i.obj.hom = q →
          (pt ((p.app ⟨op Y⟩).toFunctor.obj (res Z f (z i))) : Y ⟶ T) = q ≫ a := fun i f hf => by
        rw [pt_res, hz, ← hf, Category.assoc]
      obtain ⟨w⟩ := uniq Y _ _ ((e i₁ f₁ h₁).trans (e i₂ f₂ h₂).symm)
      exact ⟨w.default⟩
    let D : Z.toSchPseudofunctor.DescentData (fun i : R.arrows.category => i.obj.hom) :=
      { obj := z
        hom := fun Y q i₁ i₂ f₁ f₂ h₁ h₂ => Classical.choice (hom Y q i₁ i₂ f₁ f₂ h₁ h₂)
        pullHom_hom := by intros; exact (sub _ _ _).elim _ _
        hom_self := by intros; exact (sub _ _ _).elim _ _
        hom_comp := by intros; exact (sub _ _ _).elim _ _ }
    have := (Z.toSchPseudofunctor.isStackFor' R hR).essSurj
    let E := Z.toSchPseudofunctor.toDescentData (fun i : R.arrows.category => i.obj.hom)
    refine ⟨E.objPreimage D, ?_⟩
    have subc : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj T) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    refine (subc R hR).isSeparatedFor.ext fun Y f hf => ?_
    let i : R.arrows.category := ⟨Over.mk f, hf⟩
    have e := Pseudofunctor.ofPresheaf.eq_of_hom
      ((p.app ⟨op Y⟩).toFunctor.map ((E.objObjPreimageIso D).hom.hom i))
    exact (pt_res Z p f _).symm.trans (e.trans (hz i))

/-- A morphism of stacks whose base change to every scheme has unique morphisms over the scheme
and the image of an open is a representable open immersion. -/
@[blueprint "representable_open_immersion_of_fibres"]
theorem representableOpenImmersion_of_fibres {A B : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A B)
    (h : ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans
        B.toSchPseudofunctor), ∃ O : T.Opens,
      (∀ (V : Scheme.{u})
          (z z' : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩),
        (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj z) :
            V ⟶ T) =
          pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj z') →
          Nonempty (Unique (z ⟶ z'))) ∧
      ∀ (V : Scheme.{u}) (a : V ⟶ T),
        (∃ z : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩,
          (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj z) :
            V ⟶ T) = a) ↔ Set.range a ⊆ O) :
    representableOpenImmersion B.toSchPseudofunctor A.toSchPseudofunctor f := by
  change IsRepresentableWith (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
    IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) f
  refine ⟨fun T => A.isGroupoid T, fun T => B.isGroupoid T, fun T t => ?_⟩
  obtain ⟨O, uniq, img⟩ := h T t
  have ex : ∀ (V : Scheme.{u}) (w : V ⟶ O.toScheme),
      ∃ z : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩,
        (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj z) :
          V ⟶ T) = w ≫ O.ι := fun V w => by
    refine (img V _).mpr ?_
    rintro _ ⟨x, rfl⟩
    exact (w x).2
  choose z hz using ex
  have sub : ∀ (V : Scheme.{u}) (x y : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩),
      Subsingleton (x ⟶ y) := fun V x y => ⟨fun m n => by
    obtain ⟨w⟩ := uniq V x y (Pseudofunctor.ofPresheaf.eq_of_hom
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.map m))
    exact (w.uniq m).trans (w.uniq n).symm⟩
  have iso : ∀ (V : Scheme.{u}) (x y : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩),
      (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj x) :
          V ⟶ T) =
        pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj y) →
      Nonempty (x ≅ y) := fun V x y e => by
    obtain ⟨w⟩ := uniq V x y e
    have := (twoFibreProductStack f t).isGroupoid V
    exact ⟨asIso w.default⟩
  let E : ∀ b : Scheme.{u}ᵒᵖ, (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj O.toScheme)).obj ⟨b⟩ ⥤
      (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨b⟩ := fun b =>
    { obj := fun w => z b.unop (pt w)
      map := fun {w w'} m => eqToHom (congrArg (z b.unop) (Pseudofunctor.ofPresheaf.eq_of_hom m))
      map_id := fun _ => (sub _ _ _).elim _ _
      map_comp := fun _ _ => (sub _ _ _).elim _ _ }
  have hE : ∀ b, (E b).IsEquivalence := fun b => by
    have : (E b).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    have : (E b).Full := ⟨fun {w w'} m => by
      have e := Pseudofunctor.ofPresheaf.eq_of_hom
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨b⟩).toFunctor.map m)
      have e' : (pt w : b.unop ⟶ O.toScheme) = pt w' :=
        (cancel_mono O.ι).mp ((hz _ _).symm.trans (e.trans (hz _ _)))
      exact ⟨Pseudofunctor.ofPresheaf.homMk e', (sub _ _ _).elim _ _⟩⟩
    have : (E b).EssSurj := ⟨fun y => by
      let a : b.unop ⟶ T :=
        pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨b⟩).toFunctor.obj y)
      have ha : Set.range a ⊆ Set.range O.ι := by
        rw [Scheme.Opens.range_ι]
        exact (img b.unop a).mp ⟨y, rfl⟩
      let w := IsOpenImmersion.lift O.ι a ha
      exact ⟨(Pseudofunctor.ofPresheaf.objEquiv b).symm w,
        iso b.unop _ _ ((hz _ _).trans (IsOpenImmersion.lift_fac O.ι a ha))⟩⟩
    exact { }
  have nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      ∀ w : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj O.toScheme)).obj ⟨b⟩,
      Nonempty ((E b').obj (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj O.toScheme)).map
          v.toLoc).toFunctor.obj w) ≅
        ((twoFibreProductStack f t).toSchPseudofunctor.map v.toLoc).toFunctor.obj ((E b).obj w)) :=
    fun {b b'} v w => by
      refine iso b'.unop _ _ ?_
      refine (hz _ _).trans (Eq.trans ?_ (pt_res (twoFibreProductStack f t)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) v.unop ((E b).obj w)).symm)
      refine Eq.trans ?_ (congrArg (v.unop ≫ ·) (hz _ _).symm)
      exact Category.assoc _ _ _
  let R : SpaceRep f t :=
    { space := yoneda.obj O.toScheme
      isAlgebraicSpace := (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj O.toScheme).property
      equiv := E
      isEquivalence := hE
      naturality := fun v => NatIso.ofComponents (fun w => (nat v w).some)
        (fun _ => (sub _ _ _).elim _ _) }
  have hR : R.toBase = yoneda.map O.ι := by
    ext b w
    exact hz b.unop w
  refine ⟨R, O.toScheme, Iso.refl _, ?_⟩
  rw [hR, Iso.refl_inv, Category.id_comp, Functor.preimage_map]
  infer_instance

/-- A morphism of stacks whose base change to every scheme has unique morphisms over the scheme
and the image of a closed open is representable with proper projections. -/
@[blueprint "representable_proper_of_fibres"]
theorem isRepresentableWith_isProper_of_fibres {A B : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A B)
    (h : ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans
        B.toSchPseudofunctor), ∃ O : T.Opens, IsClosed (O : Set T) ∧
      (∀ (V : Scheme.{u})
          (z z' : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩),
        (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj z) :
            V ⟶ T) =
          pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj z') →
          Nonempty (Unique (z ⟶ z'))) ∧
      ∀ (V : Scheme.{u}) (a : V ⟶ T),
        (∃ z : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩,
          (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj z) :
            V ⟶ T) = a) ↔ Set.range a ⊆ O) :
    IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf @IsProper q) f := by
  refine ⟨fun T => A.isGroupoid T, fun T => B.isGroupoid T, fun T t => ?_⟩
  obtain ⟨O, hOclosed, uniq, img⟩ := h T t
  have ex : ∀ (V : Scheme.{u}) (w : V ⟶ O.toScheme),
      ∃ z : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩,
        (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj z) :
          V ⟶ T) = w ≫ O.ι := fun V w => by
    refine (img V _).mpr ?_
    rintro _ ⟨x, rfl⟩
    exact (w x).2
  choose z hz using ex
  have sub : ∀ (V : Scheme.{u}) (x y : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩),
      Subsingleton (x ⟶ y) := fun V x y => ⟨fun m n => by
    obtain ⟨w⟩ := uniq V x y (Pseudofunctor.ofPresheaf.eq_of_hom
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.map m))
    exact (w.uniq m).trans (w.uniq n).symm⟩
  have iso : ∀ (V : Scheme.{u}) (x y : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩),
      (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj x) :
          V ⟶ T) =
        pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj y) →
      Nonempty (x ≅ y) := fun V x y e => by
    obtain ⟨w⟩ := uniq V x y e
    have := (twoFibreProductStack f t).isGroupoid V
    exact ⟨asIso w.default⟩
  let E : ∀ b : Scheme.{u}ᵒᵖ, (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj O.toScheme)).obj ⟨b⟩ ⥤
      (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨b⟩ := fun b =>
    { obj := fun w => z b.unop (pt w)
      map := fun {w w'} m => eqToHom (congrArg (z b.unop) (Pseudofunctor.ofPresheaf.eq_of_hom m))
      map_id := fun _ => (sub _ _ _).elim _ _
      map_comp := fun _ _ => (sub _ _ _).elim _ _ }
  have hE : ∀ b, (E b).IsEquivalence := fun b => by
    have : (E b).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    have : (E b).Full := ⟨fun {w w'} m => by
      have e := Pseudofunctor.ofPresheaf.eq_of_hom
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨b⟩).toFunctor.map m)
      have e' : (pt w : b.unop ⟶ O.toScheme) = pt w' :=
        (cancel_mono O.ι).mp ((hz _ _).symm.trans (e.trans (hz _ _)))
      exact ⟨Pseudofunctor.ofPresheaf.homMk e', (sub _ _ _).elim _ _⟩⟩
    have : (E b).EssSurj := ⟨fun y => by
      let a : b.unop ⟶ T :=
        pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨b⟩).toFunctor.obj y)
      have ha : Set.range a ⊆ Set.range O.ι := by
        rw [Scheme.Opens.range_ι]
        exact (img b.unop a).mp ⟨y, rfl⟩
      let w := IsOpenImmersion.lift O.ι a ha
      exact ⟨(Pseudofunctor.ofPresheaf.objEquiv b).symm w,
        iso b.unop _ _ ((hz _ _).trans (IsOpenImmersion.lift_fac O.ι a ha))⟩⟩
    exact { }
  have nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      ∀ w : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj O.toScheme)).obj ⟨b⟩,
      Nonempty ((E b').obj (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj O.toScheme)).map
          v.toLoc).toFunctor.obj w) ≅
        ((twoFibreProductStack f t).toSchPseudofunctor.map v.toLoc).toFunctor.obj ((E b).obj w)) :=
    fun {b b'} v w => by
      refine iso b'.unop _ _ ?_
      refine (hz _ _).trans (Eq.trans ?_ (pt_res (twoFibreProductStack f t)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) v.unop ((E b).obj w)).symm)
      refine Eq.trans ?_ (congrArg (v.unop ≫ ·) (hz _ _).symm)
      exact Category.assoc _ _ _
  let R : SpaceRep f t :=
    { space := yoneda.obj O.toScheme
      isAlgebraicSpace := (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj O.toScheme).property
      equiv := E
      isEquivalence := hE
      naturality := fun v => NatIso.ofComponents (fun w => (nat v w).some)
        (fun _ => (sub _ _ _).elim _ _) }
  have hR : R.toBase = yoneda.map O.ι := by
    ext b w
    exact hz b.unop w
  refine ⟨R, ?_⟩
  rw [hR]
  haveI : IsClosedImmersion O.ι :=
    IsClosedImmersion.of_isPreimmersion O.ι (by rw [Scheme.Opens.range_ι]; exact hOclosed)
  exact MorphismProperty.relative_map (F := yoneda) (show IsProper O.ι from inferInstance)

/-- The fibres of the base change of a representable open immersion to a scheme. -/
private theorem exists_open_of_representableOpenImmersion {X Y : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom X Y)
    (hj : representableOpenImmersion Y.toSchPseudofunctor X.toSchPseudofunctor j)
    (T : Scheme.{u}) (y : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor) :
    ∃ O : T.Opens,
      (∀ (V : Scheme.{u})
          (w w' : (twoFibreProductStack j y).toSchPseudofunctor.obj ⟨op V⟩),
        (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y).app ⟨op V⟩).toFunctor.obj w) :
            V ⟶ T) =
          pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y).app ⟨op V⟩).toFunctor.obj w') →
          Nonempty (Unique (w ⟶ w'))) ∧
      ∀ (V : Scheme.{u}) (v : V ⟶ T),
        (∃ w : (twoFibreProductStack j y).toSchPseudofunctor.obj ⟨op V⟩,
          (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y).app ⟨op V⟩).toFunctor.obj w) :
            V ⟶ T) = v) ↔ Set.range v ⊆ O := by
  have hj' : IsRepresentableWith (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
    IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) j := hj
  obtain ⟨R, Uo, e, ho⟩ := hj'.2.2 T y
  let o : Uo ⟶ T := yoneda.preimage (e.inv ≫ R.toBase)
  have hmap : yoneda.map o = e.inv ≫ R.toBase := yoneda.map_preimage _
  have base : ∀ (V : Scheme.{u}) (x : R.space.obj (op V)),
      (e.hom.app (op V) x : V ⟶ Uo) ≫ o = R.toBase.app (op V) x := fun V x => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op V)) (e.hom.app (op V) x)
    exact h.trans (congrArg (R.toBase.app (op V))
      (ConcreteCategory.congr_hom (e.hom_inv_id_app (op V)) x))
  have mono : ∀ (V : Scheme.{u}) (x x' : R.space.obj (op V)),
      R.toBase.app (op V) x = R.toBase.app (op V) x' → x = x' := fun V x x' h => by
    rw [← base, ← base, cancel_mono] at h
    exact (e.app (op V)).toEquiv.injective h
  have img : ∀ (V : Scheme.{u}) (v : V ⟶ T),
      (∃ x : R.space.obj (op V), R.toBase.app (op V) x = v) ↔ Set.range v ⊆ o.opensRange := by
    intro V v
    constructor
    · rintro ⟨x, rfl⟩ _ ⟨q, rfl⟩
      rw [← base]
      exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · intro h
      refine ⟨e.inv.app (op V) (IsOpenImmersion.lift o v h), ?_⟩
      refine Eq.trans ?_ (IsOpenImmersion.lift_fac o v h)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op V))
        (IsOpenImmersion.lift o v h)).symm
  have eqv := R.isEquivalence
  have value : ∀ (V : Scheme.{u}) (x : R.space.obj (op V)),
      (pt (((R.equiv (op V)).obj ((Pseudofunctor.ofPresheaf.objEquiv (op V)).symm x)).snd) :
        V ⟶ T) = R.toBase.app (op V) x := fun _ _ => rfl
  have split : ∀ (V : Scheme.{u}) (w : (twoFibreProductStack j y).toSchPseudofunctor.obj ⟨op V⟩),
      ∃ x : R.space.obj (op V),
        Nonempty ((R.equiv (op V)).obj ((Pseudofunctor.ofPresheaf.objEquiv (op V)).symm x) ≅ w) ∧
        R.toBase.app (op V) x =
          pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y).app ⟨op V⟩).toFunctor.obj w) := by
    intro V w
    have := eqv (op V)
    let d := (R.equiv (op V)).objPreimage w
    let i : (R.equiv (op V)).obj d ≅ w := (R.equiv (op V)).objObjPreimageIso w
    exact ⟨Pseudofunctor.ofPresheaf.objEquiv (op V) d, ⟨i⟩,
      (value V _).symm.trans (Pseudofunctor.ofPresheaf.eq_of_hom
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y).app ⟨op V⟩).toFunctor.map i.hom))⟩
  refine ⟨o.opensRange, fun V w w' h => ?_, fun V v => ?_⟩
  · obtain ⟨x, ⟨i⟩, hx⟩ := split V w
    obtain ⟨x', ⟨i'⟩, hx'⟩ := split V w'
    obtain rfl : x = x' := mono V _ _ (hx.trans (h.trans hx'.symm))
    have := eqv (op V)
    have sub : Subsingleton (w ⟶ w') := by
      have ff := (Functor.FullyFaithful.ofFullyFaithful (R.equiv (op V))).homEquiv
        (X := (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm x)
        (Y := (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm x)
      have : Subsingleton ((R.equiv (op V)).obj ((Pseudofunctor.ofPresheaf.objEquiv (op V)).symm x) ⟶
          (R.equiv (op V)).obj ((Pseudofunctor.ofPresheaf.objEquiv (op V)).symm x)) :=
        ff.symm.subsingleton
      exact (Iso.homCongr i i').symm.subsingleton
    exact ⟨⟨⟨i.inv ≫ i'.hom⟩, fun _ => sub.elim _ _⟩⟩
  · refine Iff.trans ?_ (img V v)
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨x, -, hx⟩ := split V w
      exact ⟨x, hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, (value V x)⟩

/-- A morphism of stacks is a representable open immersion if its base change along a morphism
that is fppf locally surjective on objects is one. -/
@[blueprint "representable_open_immersion_descent"]
theorem representableOpenImmersion_of_isTwoCartesian_of_locallyLiftable
    {X A Y B : StackInGroupoids.{u}} {k : StackInGroupoids.Hom X A}
    {j : StackInGroupoids.Hom X Y} {f : StackInGroupoids.Hom A B} {t : StackInGroupoids.Hom Y B}
    (hsq : IsTwoCartesian k j f t)
    (ht : ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅ res B g b))
    (hj : representableOpenImmersion Y.toSchPseudofunctor X.toSchPseudofunctor j) :
    representableOpenImmersion B.toSchPseudofunctor A.toSchPseudofunctor f := by
  obtain ⟨θ, hθ⟩ : ∃ θ :
        ((show X.toSchPseudofunctor ⟶ A.toSchPseudofunctor from k) ≫
          (show A.toSchPseudofunctor ⟶ B.toSchPseudofunctor from f)) ≅
        ((show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from j) ≫
          (show Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor from t)),
      ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
        ((twoFibreProductLift.{u, u + 1, u, u + 1} f t k j θ).app b).toFunctor.IsEquivalence := by
    obtain ⟨Q, hapex, hfst, hsnd⟩ := hsq
    exact ⟨_, twoCartesianSquareAt_lift_app_isEquivalence Q k j hapex hfst hsnd⟩
  refine representableOpenImmersion_of_fibres f fun T s => ?_
  obtain ⟨ι, U, g, hg, hflat, hlfp, hsurj, hy⟩ : ∃ (ι : Type u) (U : ι → Scheme.{u})
      (g : ∀ i, U i ⟶ T), Sieve.ofArrows U g ∈ Scheme.fppfTopology T ∧ (∀ i, Flat (g i)) ∧
      (∀ i, LocallyOfFinitePresentation (g i)) ∧ (∀ x : T, ∃ i, x ∈ Set.range (g i)) ∧
      ∀ i, ∃ y : (schemeStack (U i)).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor,
        Nonempty (
          ((show (schemeStack (U i)).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from y) ≫
            (show Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor from t)) ≅
          ((show (schemeStack (U i)).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
              schemeStackMap (g i)) ≫
            (show (schemeStack T).toSchPseudofunctor ⟶ B.toSchPseudofunctor from s))) := by
    obtain ⟨W, g₀, hflat, hlfp, hsurj₀, y₀, ⟨e₀⟩⟩ :=
      ht T ((Pseudofunctor.yonedaEvaluation.{u + 1} B.toSchPseudofunctor T).obj s)
    have := hflat
    have := hlfp
    have := hsurj₀
    refine ⟨PUnit.{u + 1}, fun _ => W, fun _ => g₀, ?_, fun _ => hflat, fun _ => hlfp,
      fun x => ⟨⟨⟩, g₀.surjective x⟩, fun _ => ?_⟩
    · rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
      exact Precoverage.generate_mem_toGrothendieck g₀.singleton_mem_fppfPrecoverage
    let E := Pseudofunctor.yonedaEquiv.{u + 1} Y.toSchPseudofunctor W
    refine ⟨E.inverse.obj y₀,
      ⟨(Pseudofunctor.yonedaEquiv.{u + 1} B.toSchPseudofunctor W).functor.preimageIso ?_⟩⟩
    refine (show _ ≅ (t.app ⟨op W⟩).toFunctor.obj y₀ from
      (t.app ⟨op W⟩).toFunctor.mapIso (E.counitIso.app y₀)) ≪≫ e₀ ≪≫ ?_
    refine ((Cat.Hom.toNatIso (s.naturality g₀.op.toLoc)).app
      ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T))).symm ≪≫
      eqToIso (congrArg (s.app ⟨op W⟩).toFunctor.obj ?_)
    refine (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective ?_
    change g₀ ≫ 𝟙 T = 𝟙 W ≫ g₀
    rw [Category.comp_id, Category.id_comp]
  have := hflat
  have := hlfp
  choose y φ using hy
  choose O ouniq oimg using fun i =>
    exists_open_of_representableOpenImmersion j hj (U i) (y i)
  let p := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s
  let α := fun i => Classical.choice (φ i)
  have := B.isGroupoid
  let Φ : ∀ (i : ι) (V : Scheme.{u}),
      (twoFibreProductStack j (y i)).toSchPseudofunctor.obj ⟨op V⟩ →
        (twoFibreProductStack f s).toSchPseudofunctor.obj ⟨op V⟩ := fun i V w =>
    ⟨(k.app ⟨op V⟩).toFunctor.obj w.fst,
      ((schemeStackMap (g i)).app ⟨op V⟩).toFunctor.obj w.snd,
      asIso ((θ.hom.as.app ⟨op V⟩).toNatTrans.app w.fst) ≪≫
        (t.app ⟨op V⟩).toFunctor.mapIso w.iso ≪≫
        asIso (((α i).hom.as.app ⟨op V⟩).toNatTrans.app w.snd)⟩
  have key : ∀ (i : ι) (V : Scheme.{u}) (v : V ⟶ U i)
      (z : (twoFibreProductStack f s).toSchPseudofunctor.obj ⟨op V⟩),
      (pt ((p.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T) = v ≫ g i →
      ∃ w : (twoFibreProductStack j (y i)).toSchPseudofunctor.obj ⟨op V⟩,
        (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j (y i)).app
          ⟨op V⟩).toFunctor.obj w) : V ⟶ U i) = v ∧ Nonempty (Φ i V w ≅ z) := by
    intro i V v z hz
    let v' : (schemeStack (U i)).toSchPseudofunctor.obj ⟨op V⟩ :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm v
    have e : ((schemeStackMap (g i)).app ⟨op V⟩).toFunctor.obj v' = z.snd :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective hz.symm
    let c : (t.app ⟨op V⟩).toFunctor.obj (((y i).app ⟨op V⟩).toFunctor.obj v') ≅
        (s.app ⟨op V⟩).toFunctor.obj z.snd :=
      asIso (((α i).hom.as.app ⟨op V⟩).toNatTrans.app v') ≪≫
        eqToIso (congrArg (s.app ⟨op V⟩).toFunctor.obj e)
    let target : CategoricalPullback (f.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor :=
      ⟨z.fst, ((y i).app ⟨op V⟩).toFunctor.obj v', z.iso ≪≫ c.symm⟩
    let L := ((twoFibreProductLift.{u, u + 1, u, u + 1} f t k j θ).app ⟨op V⟩).toFunctor
    have : L.IsEquivalence := hθ ⟨op V⟩
    let x := L.objPreimage target
    let m : L.obj x ≅ target := L.objObjPreimageIso target
    let c' : (j.app ⟨op V⟩).toFunctor.obj x ≅ ((y i).app ⟨op V⟩).toFunctor.obj v' :=
      (CategoricalPullback.π₂ _ _).mapIso m
    let w : (twoFibreProductStack j (y i)).toSchPseudofunctor.obj ⟨op V⟩ := ⟨x, v', c'⟩
    refine ⟨w, rfl, ⟨CategoricalPullback.mkIso ((CategoricalPullback.π₁ _ _).mapIso m)
      (eqToIso e) ?_⟩⟩
    have hm : (f.app ⟨op V⟩).toFunctor.map m.hom.fst ≫ z.iso.hom ≫ c.inv =
        (θ.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ (t.app ⟨op V⟩).toFunctor.map m.hom.snd := m.hom.w
    have h := congrArg (· ≫ c.hom) hm
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    change (f.app ⟨op V⟩).toFunctor.map m.hom.fst ≫ z.iso.hom =
      ((θ.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ (t.app ⟨op V⟩).toFunctor.map m.hom.snd ≫
        (((α i).hom.as.app ⟨op V⟩).toNatTrans.app v')) ≫
        (s.app ⟨op V⟩).toFunctor.map (eqToHom e)
    refine h.trans ?_
    simp only [c, Iso.trans_hom, asIso_hom, eqToIso.hom, eqToHom_map, Category.assoc]
  have hlift : ∀ (i : ι) (V : Scheme.{u}) (v : V ⟶ U i),
      (∃ z : (twoFibreProductStack f s).toSchPseudofunctor.obj ⟨op V⟩,
        (pt ((p.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T) = v ≫ g i) ↔ Set.range v ⊆ O i := by
    intro i V v
    refine Iff.trans ⟨fun ⟨z, hz⟩ => ?_, fun ⟨w, hw⟩ => ?_⟩ (oimg i V v)
    · obtain ⟨w, hw, -⟩ := key i V v z hz
      exact ⟨w, hw⟩
    · exact ⟨Φ i V w, congrArg (· ≫ g i) hw⟩
  refine exists_open_of_local (twoFibreProductStack f s) p U g hg hsurj O hlift
    fun i V v z z' hz hz' => ?_
  obtain ⟨w, hw, ⟨a⟩⟩ := key i V v z hz
  obtain ⟨w', hw', ⟨a'⟩⟩ := key i V v z' hz'
  obtain ⟨uw⟩ := ouniq i V w w' (hw.trans hw'.symm)
  suffices h : Nonempty (Unique (Φ i V w ⟶ Φ i V w')) by
    obtain ⟨u⟩ := h
    have : Subsingleton (z ⟶ z') := (Iso.homCongr a a').symm.subsingleton
    exact ⟨⟨⟨a.inv ≫ u.default ≫ a'.hom⟩, fun _ => Subsingleton.elim _ _⟩⟩
  have subh : ∀ x x' : (schemeStack T).toSchPseudofunctor.obj ⟨op V⟩, Subsingleton (x ⟶ x') :=
    fun x x' => (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T)
      ⟨op V⟩).subsingleton x x'
  have natθ : ∀ {x x' : X.toSchPseudofunctor.obj ⟨op V⟩} (ξ : x ⟶ x'),
      (f.app ⟨op V⟩).toFunctor.map ((k.app ⟨op V⟩).toFunctor.map ξ) ≫
          (θ.hom.as.app ⟨op V⟩).toNatTrans.app x' =
        (θ.hom.as.app ⟨op V⟩).toNatTrans.app x ≫
          (t.app ⟨op V⟩).toFunctor.map ((j.app ⟨op V⟩).toFunctor.map ξ) := fun ξ =>
    (θ.hom.as.app ⟨op V⟩).toNatTrans.naturality ξ
  have natα : ∀ {v v' : (schemeStack (U i)).toSchPseudofunctor.obj ⟨op V⟩} (σ : v ⟶ v'),
      (t.app ⟨op V⟩).toFunctor.map (((y i).app ⟨op V⟩).toFunctor.map σ) ≫
          (((α i).hom.as.app ⟨op V⟩).toNatTrans.app v') =
        (((α i).hom.as.app ⟨op V⟩).toNatTrans.app v) ≫
          (s.app ⟨op V⟩).toFunctor.map
            (((schemeStackMap (g i)).app ⟨op V⟩).toFunctor.map σ) := fun σ =>
    ((α i).hom.as.app ⟨op V⟩).toNatTrans.naturality σ
  let m := uw.default
  have ex : Φ i V w ⟶ Φ i V w' :=
    { fst := (k.app ⟨op V⟩).toFunctor.map m.fst
      snd := ((schemeStackMap (g i)).app ⟨op V⟩).toFunctor.map m.snd
      w := by
        have hm : (j.app ⟨op V⟩).toFunctor.map m.fst ≫ w'.iso.hom =
            w.iso.hom ≫ ((y i).app ⟨op V⟩).toFunctor.map m.snd := m.w
        change (f.app ⟨op V⟩).toFunctor.map ((k.app ⟨op V⟩).toFunctor.map m.fst) ≫
            ((θ.hom.as.app ⟨op V⟩).toNatTrans.app w'.fst ≫
              (t.app ⟨op V⟩).toFunctor.map w'.iso.hom ≫
              (((α i).hom.as.app ⟨op V⟩).toNatTrans.app w'.snd)) =
          ((θ.hom.as.app ⟨op V⟩).toNatTrans.app w.fst ≫
              (t.app ⟨op V⟩).toFunctor.map w.iso.hom ≫
              (((α i).hom.as.app ⟨op V⟩).toNatTrans.app w.snd)) ≫
            (s.app ⟨op V⟩).toFunctor.map
              (((schemeStackMap (g i)).app ⟨op V⟩).toFunctor.map m.snd)
        rw [reassoc_of% (natθ m.fst), ← Functor.map_comp_assoc, hm, Functor.map_comp_assoc,
          natα]
        simp only [Category.assoc] }
  have sub : Subsingleton (Φ i V w ⟶ Φ i V w') := by
    have e : w.snd = w'.snd :=
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective (hw.trans hw'.symm)
    let σ : w.snd ⟶ w'.snd := eqToHom e
    have lift : ∀ n : Φ i V w ⟶ Φ i V w', ∃ μ : w ⟶ w',
        (k.app ⟨op V⟩).toFunctor.map μ.fst = n.fst := by
      intro n
      have hn : (f.app ⟨op V⟩).toFunctor.map n.fst ≫
            ((θ.hom.as.app ⟨op V⟩).toNatTrans.app w'.fst ≫
              (t.app ⟨op V⟩).toFunctor.map w'.iso.hom ≫
              (((α i).hom.as.app ⟨op V⟩).toNatTrans.app w'.snd)) =
          ((θ.hom.as.app ⟨op V⟩).toNatTrans.app w.fst ≫
              (t.app ⟨op V⟩).toFunctor.map w.iso.hom ≫
              (((α i).hom.as.app ⟨op V⟩).toNatTrans.app w.snd)) ≫
            (s.app ⟨op V⟩).toFunctor.map n.snd := n.w
      have hs : n.snd = ((schemeStackMap (g i)).app ⟨op V⟩).toFunctor.map σ :=
        (subh _ _).elim _ _
      rw [hs, Category.assoc, Category.assoc, ← natα] at hn
      simp only [← Category.assoc] at hn
      rw [cancel_mono] at hn
      let γ : (j.app ⟨op V⟩).toFunctor.obj w.fst ⟶ (j.app ⟨op V⟩).toFunctor.obj w'.fst :=
        w.iso.hom ≫ ((y i).app ⟨op V⟩).toFunctor.map σ ≫ w'.iso.inv
      let L := ((twoFibreProductLift.{u, u + 1, u, u + 1} f t k j θ).app ⟨op V⟩).toFunctor
      have : L.IsEquivalence := hθ ⟨op V⟩
      let n' : L.obj w.fst ⟶ L.obj w'.fst :=
        { fst := n.fst
          snd := γ
          w := by
            change (f.app ⟨op V⟩).toFunctor.map n.fst ≫
                (θ.hom.as.app ⟨op V⟩).toNatTrans.app w'.fst =
              (θ.hom.as.app ⟨op V⟩).toNatTrans.app w.fst ≫ (t.app ⟨op V⟩).toFunctor.map γ
            have h : (t.app ⟨op V⟩).toFunctor.map γ ≫
                  (t.app ⟨op V⟩).toFunctor.map w'.iso.hom =
                (t.app ⟨op V⟩).toFunctor.map w.iso.hom ≫
                  (t.app ⟨op V⟩).toFunctor.map (((y i).app ⟨op V⟩).toFunctor.map σ) := by
              rw [← Functor.map_comp, ← Functor.map_comp]
              exact congrArg _ (by simp only [γ, Category.assoc, Iso.inv_hom_id,
                Category.comp_id])
            rw [← cancel_mono ((t.app ⟨op V⟩).toFunctor.map w'.iso.hom), Category.assoc,
              Category.assoc, h]
            simpa only [Category.assoc] using hn }
      let ξ := L.preimage n'
      have hξ : L.map ξ = n' := L.map_preimage n'
      have h₁ : (k.app ⟨op V⟩).toFunctor.map ξ = n.fst :=
        congrArg CategoricalPullback.Hom.fst hξ
      have h₂ : (j.app ⟨op V⟩).toFunctor.map ξ = γ := congrArg CategoricalPullback.Hom.snd hξ
      refine ⟨{ fst := ξ, snd := σ, w := ?_ }, h₁⟩
      change (j.app ⟨op V⟩).toFunctor.map ξ ≫ w'.iso.hom =
        w.iso.hom ≫ ((y i).app ⟨op V⟩).toFunctor.map σ
      rw [h₂]
      simp only [γ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ⟨fun n n' => CategoricalPullback.hom_ext ?_ ((subh _ _).elim _ _)⟩
    obtain ⟨μ, hμ⟩ := lift n
    obtain ⟨μ', hμ'⟩ := lift n'
    have : Subsingleton (w ⟶ w') := ⟨fun a b => (uw.uniq a).trans (uw.uniq b).symm⟩
    rw [← hμ, ← hμ', Subsingleton.elim μ μ']
  exact ⟨⟨⟨ex⟩, fun _ => sub.elim _ _⟩⟩

end HodgeAtoms.Stack
