module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

/-!
# The comparison functor from the small étale category of a scheme to its scheme-object site

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…scheme_etale_comparison.comparison_functor` (stated there for `ℂ`-schemes at universe 0;
nothing in it uses the complex numbers). The 2-fibre products in the representability proof are
Mathlib's categorical pullbacks.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The Yoneda comparison from the small étale category of a scheme `S` to the scheme-object site
of the stack `h_S`: an étale `T → S` goes to the object `(h_T, h_T → h_S)` with stored chart `T`
(identity isomorphism), and an arrow over `S` goes to the induced morphism of algebraic spaces
with its identity modification. -/
@[blueprint "def.stack_layer.users.obstruction_theory.comparison_functor"]
def schemeEtaleComparisonFunctor (S : Scheme.{u}) : S.Etale ⥤
    InducedCategory (AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (schemeStack S).toSchPseudofunctor => A.object) := by
  have hsub : ∀ (U : Scheme.{u}) (C : Scheme.{u}ᵒᵖ)
      (M N : (schemeStack U).toSchPseudofunctor.obj ⟨C⟩), Subsingleton (M ⟶ N) :=
    fun _ _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have hgroup : ∀ U : Scheme.{u}, IsGroupoidValued (schemeStack U).toSchPseudofunctor :=
    fun U T => isGroupoid (yoneda.obj U) T
  have hrep : ∀ {U : Scheme.{u}} (f : U ⟶ S), Etale f →
      IsRepresentableWith (HoldsViaSome @Etale)
        (show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U))
            (ofAlgSpace (AlgSpace.ofScheme.obj S)) from
          HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map f).hom) := by
    intro U f hf
    refine ⟨hgroup U, hgroup S, ?_⟩
    intro T t
    have : Etale f := hf
    -- a point of a fibre of `h_X` is a morphism; two objects with the same point are isomorphic
    let isoOf : ∀ {X : Scheme.{u}} {C : Scheme.{u}ᵒᵖ} {M N : (schemeStack X).toSchPseudofunctor.obj ⟨C⟩},
        pt (yoneda.obj X) (T := C.unop) M = pt (yoneda.obj X) (T := C.unop) N → (M ≅ N) :=
      fun h => ⟨homOfEq _ h, homOfEq _ h.symm, (hsub _ _ _ _).elim _ _, (hsub _ _ _ _).elim _ _⟩
    let g : T ⟶ S := pt (yoneda.obj S) (T := T)
      ((t.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    have ht : ∀ (B : Scheme.{u}ᵒᵖ) (k : B.unop ⟶ T),
        pt (yoneda.obj S) (T := B.unop) ((t.app ⟨B⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (B.unop ⟶ T)) from ⟨⟨k⟩⟩)) = k ≫ g := by
      intro B k
      have h := hom_eq (yoneda.obj S) (T := B.unop)
        ((t.naturality k.op.toLoc).hom.toNatTrans.app
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
      change pt (yoneda.obj S) (T := B.unop) ((t.app ⟨B⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (B.unop ⟶ T)) from ⟨⟨k ≫ 𝟙 T⟩⟩)) = k ≫ g at h
      simpa only [Category.comp_id] using h
    let P := pullback f g
    let fb := fun (B : Scheme.{u}ᵒᵖ) =>
      ((show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U))
            (ofAlgSpace (AlgSpace.ofScheme.obj S)) from
          HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map f).hom).app ⟨B⟩).toFunctor
    let tb := fun (B : Scheme.{u}ᵒᵖ) => (t.app ⟨B⟩).toFunctor
    let e : ∀ B : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)).obj ⟨B⟩ ⥤
        CategoricalPullback (fb B) (tb B) := fun B =>
      { obj := fun a =>
          { fst := show ULift.{u + 1} (Discrete (B.unop ⟶ U)) from
              ⟨⟨pt (yoneda.obj P) (T := B.unop) a ≫ pullback.fst f g⟩⟩
            snd := show ULift.{u + 1} (Discrete (B.unop ⟶ T)) from
              ⟨⟨pt (yoneda.obj P) (T := B.unop) a ≫ pullback.snd f g⟩⟩
            iso := isoOf (by
              refine Eq.trans ?_ (ht B _).symm
              change (pt (yoneda.obj P) (T := B.unop) a ≫ pullback.fst f g) ≫ f = _
              simp only [Category.assoc, pullback.condition]) }
        map := fun {a a'} h =>
          { fst := homOfEq _ (congrArg (· ≫ pullback.fst f g) (hom_eq _ h))
            snd := homOfEq _ (congrArg (· ≫ pullback.snd f g) (hom_eq _ h))
            w := (hsub _ _ _ _).elim _ _ }
        map_id := fun _ => CategoricalPullback.hom_ext ((hsub _ _ _ _).elim _ _)
          ((hsub _ _ _ _).elim _ _)
        map_comp := fun _ _ => CategoricalPullback.hom_ext ((hsub _ _ _ _).elim _ _)
          ((hsub _ _ _ _).elim _ _) }
    have hw : ∀ (B : Scheme.{u}ᵒᵖ) (x : CategoricalPullback (fb B) (tb B)),
        pt (yoneda.obj U) (T := B.unop) x.fst ≫ f = pt (yoneda.obj T) (T := B.unop) x.snd ≫ g := by
      intro B x
      exact (hom_eq (yoneda.obj S) (T := B.unop) x.iso.hom).trans (ht B _)
    let einv : ∀ B : Scheme.{u}ᵒᵖ, CategoricalPullback (fb B) (tb B) ⥤
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)).obj ⟨B⟩ := fun B =>
      { obj := fun x => show ULift.{u + 1} (Discrete (B.unop ⟶ P)) from
          ⟨⟨pullback.lift _ _ (hw B x)⟩⟩
        map := fun {x x'} h => homOfEq _ (pullback.hom_ext
          ((pullback.lift_fst _ _ _).trans ((hom_eq _ h.fst).trans (pullback.lift_fst _ _ _).symm))
          ((pullback.lift_snd _ _ _).trans ((hom_eq _ h.snd).trans (pullback.lift_snd _ _ _).symm)))
        map_id := fun _ => (hsub _ _ _ _).elim _ _
        map_comp := fun _ _ => (hsub _ _ _ _).elim _ _ }
    have he : ∀ B, (e B).IsEquivalence := fun B =>
      Functor.IsEquivalence.mk' (einv B)
        (NatIso.ofComponents (fun a => isoOf (pullback.hom_ext
          (by exact (pullback.lift_fst _ _ _).symm) (by exact (pullback.lift_snd _ _ _).symm)))
          (fun _ => (hsub _ _ _ _).elim _ _))
        (NatIso.ofComponents (fun x => CategoricalPullback.mkIso
            (isoOf (pullback.lift_fst _ _ (hw B x))) (isoOf (pullback.lift_snd _ _ (hw B x)))
            ((hsub _ _ _ _).elim _ _))
          (fun _ => CategoricalPullback.hom_ext ((hsub _ _ _ _).elim _ _)
            ((hsub _ _ _ _).elim _ _)))
    let R : SpaceRep _ t :=
      { space := yoneda.obj P
        isAlgebraicSpace := (AlgSpace.ofScheme.obj P).property
        equiv := e
        isEquivalence := he
        naturality := fun {B B'} v => NatIso.ofComponents
          (fun a => CategoricalPullback.mkIso
            (isoOf (show (v.unop ≫ pt (yoneda.obj P) (T := B.unop) a) ≫ pullback.fst f g =
              v.unop ≫ (pt (yoneda.obj P) (T := B.unop) a ≫ pullback.fst f g) from
              Category.assoc _ _ _))
            (isoOf (show (v.unop ≫ pt (yoneda.obj P) (T := B.unop) a) ≫ pullback.snd f g =
              v.unop ≫ (pt (yoneda.obj P) (T := B.unop) a ≫ pullback.snd f g) from
              Category.assoc _ _ _)) ((hsub _ _ _ _).elim _ _))
          (fun _ => CategoricalPullback.hom_ext ((hsub _ _ _ _).elim _ _)
            ((hsub _ _ _ _).elim _ _)) }
    refine ⟨R, ?_⟩
    have hbase : R.toBase = yoneda.map (pullback.snd f g) := rfl
    rw [hbase, holdsViaSome_etale_iff_scheme_etale_component]
    infer_instance
  let obj : S.Etale → InducedCategory (AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (schemeStack S).toSchPseudofunctor => A.object) :=
    fun T =>
      ⟨⟨AlgSpace.ofScheme.obj T.left,
        HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map T.hom).hom,
        hrep T.hom T.prop⟩, T.left, Iso.refl _⟩
  have hhom : ∀ {A B : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor}
      (a b : EtaleSiteHom A B), a.φ = b.φ → a = b := by
    intro A B a b h
    exact EtaleSiteHom.ext_α h (fun C x => by
      cases a; cases b
      dsimp at h
      subst h
      exact heq_of_eq ((hsub _ _ _ _).elim _ _))
  exact
    { obj := obj
      map := fun {T T'} k => InducedCategory.homMk
        (EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map k.left)
          (fun B x => eqToIso (by
            have hk : k.left ≫ T'.hom = T.hom := by simp
            have hx : ∀ y : B.unop ⟶ T.left, y ≫ T.hom = (y ≫ k.left) ≫ T'.hom := fun y => by
              rw [Category.assoc, hk]
            exact congrArg (fun y => ULift.up (Discrete.mk y)) (hx x)))
          (fun _ _ => (hsub _ _ _ _).elim _ _))
      map_id := fun T => by
        apply InducedCategory.hom_ext
        apply hhom
        exact AlgSpace.ofScheme.map_id _
      map_comp := fun k l => by
        apply InducedCategory.hom_ext
        apply hhom
        exact AlgSpace.ofScheme.map_comp _ _ }

end HodgeAtoms.Stack
