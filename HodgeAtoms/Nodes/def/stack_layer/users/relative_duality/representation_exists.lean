module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# Base changes of morphisms of the small étale site are represented by algebraic spaces

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…dm_stack_qcoh_derived_category.etale_site_hom_is_etale.representation_exists` (stated there
over `Spec ℂ` at universe 0, with comma categories as fibres; nothing in it uses the complex
numbers).
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For any pseudofunctor `X` on all schemes, objects `U`, `V` of `X_et`, a morphism
`f : U ⟶ V` of `X_et`, a scheme `T` and a morphism `t : h_T ⟶ h_{V}` from the stack of `T` to
the stack of the algebraic space `V`, the 2-fibre product of the stack morphism
`h_φ : h_U ⟶ h_V` induced by the underlying map `φ` of `f` with `t` is represented by an
algebraic space (the fibre product presheaf `U ×_V h_T`). -/
@[blueprint "def.stack_layer.users.relative_duality.representation_exists"]
theorem representation_exists {X : SchPseudofunctor.{u}} (U V : AlgebraicSpaceEtaleObject X)
    (f : U ⟶ V) (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace V.V).toSchPseudofunctor) :
    Nonempty (SpaceRep
      (show StackInGroupoids.Hom (ofAlgSpace U.V) (ofAlgSpace V.V) from
        HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ f).hom) t) := by
  let φ : U.V.obj ⟶ V.V.obj := (EtaleSiteHom.φ f).hom
  let g : yoneda.obj T ⟶ V.V.obj := homOfStrongTrans (C := Scheme.{u}) t
  let P := pullback φ g
  have hP : IsAlgebraicSpace P :=
    pullback_is_algebraic_space U.V.property V.V.property φ T g
  have hpull : IsPullback (pullback.fst φ g) (pullback.snd φ g) φ g :=
    IsPullback.of_hasPullback _ _
  have hb := fun b => (Types.isPullback_iff _ _ _ _).1 (hpull.app b)
  let m : StackInGroupoids.Hom (ofAlgSpace U.V) (ofAlgSpace V.V) :=
    HodgeAtoms.Stack.ofPresheafHom φ
  -- fibres of discrete pseudofunctors: morphisms are equalities of points
  have sd : ∀ {A : Type u} {a b : ULift.{u + 1} (Discrete A)} (p q : a ⟶ b), p = q :=
    fun _ _ => Discrete.hom_eq
  have ss : ∀ {b : Scheme.{u}ᵒᵖ}
      {c d : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} (p q : c ⟶ d),
      p = q := fun p q =>
    CategoricalPullback.hom_ext (sd _ _) (sd _ _)
  let isoOfEq : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk b)}, pt F (T := b.unop) M = pt F N → (M ≅ N) :=
    fun h => ⟨homOfEq _ h, homOfEq _ h.symm, sd _ _, sd _ _⟩
  let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
      CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x =>
        ⟨⟨⟨(pullback.fst φ g).app b (pt P (T := b.unop) x)⟩⟩,
          ⟨⟨(pullback.snd φ g).app b (pt P (T := b.unop) x)⟩⟩,
          isoOfEq (ConcreteCategory.congr_hom (hb b).1 (pt P (T := b.unop) x))⟩
      map := fun {x y} k =>
        { fst := homOfEq _ (congrArg ((pullback.fst φ g).app b) (hom_eq P k))
          snd := homOfEq _ (congrArg ((pullback.snd φ g).app b) (hom_eq P k))
          w := sd _ _ }
      map_id := fun _ => ss _ _
      map_comp := fun _ _ => ss _ _ }
  refine ⟨{
    space := P
    isAlgebraicSpace := hP
    equiv := E
    isEquivalence := fun b =>
      { faithful := ⟨fun _ => sd _ _⟩
        full := ⟨fun {x y} k => ⟨homOfEq P ((hb b).2.1 _ _
          ⟨by exact hom_eq U.V.obj k.fst, by exact hom_eq (yoneda.obj T) k.snd⟩), ss _ _⟩⟩
        essSurj := ⟨fun c => by
          obtain ⟨x, hx₁, hx₂⟩ := (hb b).2.2 (pt U.V.obj (T := b.unop) c.fst)
            (pt (yoneda.obj T) (T := b.unop) c.snd) (by exact hom_eq V.V.obj c.iso.hom)
          exact ⟨⟨⟨x⟩⟩, ⟨CategoricalPullback.mkIso (isoOfEq hx₁) (isoOfEq hx₂) (sd _ _)⟩⟩⟩ }
    naturality := fun {b b'} u => NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso
        (isoOfEq (by exact NatTrans.naturality_apply (pullback.fst φ g) u (pt P (T := b.unop) x)))
        (isoOfEq (by exact NatTrans.naturality_apply (pullback.snd φ g) u (pt P (T := b.unop) x)))
        (sd _ _))
      (fun _ => ss _ _) }⟩

end HodgeAtoms.Stack
