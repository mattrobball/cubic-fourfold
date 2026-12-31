module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.comp_classes
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.assembly
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.comp_classes_public.compClasses
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points

/-! # Algebraic-space representation of a composite with a representable morphism -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {A B C : SchPseudofunctor.{u}} (f : A.StrongTrans B) (g : B.StrongTrans C)
  {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)

/-- Every base change of `compClassesToSpace R : compClasses f g t ⟶ R.space` along a morphism
from a representable presheaf `h_Z` is represented by an algebraic space whose projection to `h_Z`
satisfies `P`, whenever `f` is representable by algebraic spaces with property `P`. -/
theorem compClasses_pullback_of_representable {P : BaseHomProperty.{u}}
    (hf : IsRepresentableWith P f) (R : SpaceRep g t)
    [∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))]
    (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ R.space) :
    ∃ (W : SchemePresheaf.{u}) (k : W ⟶ compClasses f g t) (q : W ⟶ yoneda.obj Z),
      IsPullback k q (compClassesToSpace R) z ∧ IsAlgebraicSpace W ∧ P q := by
  let x₀ : R.space.obj (op Z) := yonedaEquiv z
  let c₀ := R.objOf x₀
  obtain ⟨S, hS⟩ := hf.2.2 Z (pointTrans B Z c₀.fst)
  have hzs : ∀ (b : Scheme.{u}ᵒᵖ) (s : b.unop ⟶ Z),
      z.app b (show (yoneda.obj Z).obj b from s) =
        R.space.map (show op Z ⟶ b from s.op) x₀ := fun b s => by
    have h := NatTrans.naturality_apply z (show op Z ⟶ b from s.op)
      (show (yoneda.obj Z).obj (op Z) from 𝟙 Z)
    refine Eq.trans ?_ h
    exact congrArg (z.app b) (Category.comp_id s).symm
  let k : S.space ⟶ compClasses f g t :=
    { app := fun b => TypeCat.ofHom fun y => compClass f g t (baseChangeToComp f g t c₀ (S.objOf y))
      naturality := fun b b' v => by
        apply ConcreteCategory.hom_ext
        intro y
        change compClass f g t (baseChangeToComp f g t c₀ (S.objOf (S.space.map v y))) =
          (compClasses f g t).map v (compClass f g t (baseChangeToComp f g t c₀ (S.objOf y)))
        rw [map_isoClass]
        refine (isoClass_eq_iff _ _ _).2 ?_
        obtain ⟨e₁⟩ := baseChangeToComp_iso (f := f) (g := g) (t := t) c₀
          (show S.objOf (S.space.map v y) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f _ v).obj (S.objOf y) from
            (S.naturality v).app (show ULift.{u + 1} (Discrete (S.space.obj b)) from ⟨⟨y⟩⟩))
        obtain ⟨e₂⟩ := baseChangeToComp_restrict f g t c₀ v (S.objOf y)
        exact ⟨e₁ ≪≫ e₂⟩ }
  refine ⟨S.space, k, S.toBase, IsPullback.of_forall_isPullback_app fun b => ?_,
    S.isAlgebraicSpace, hS⟩
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro y
    change compClassPoint R b (compClass f g t (baseChangeToComp f g t c₀ (S.objOf y))) =
      z.app b (show (yoneda.obj Z).obj b from pt (yoneda.obj Z) (T := b.unop) (S.objOf y).snd)
    rw [compClassPoint_compClass, hzs]
    obtain ⟨e⟩ := compFibreToBase_baseChangeToComp (f := f) (g := g) (t := t) c₀ (S.objOf y)
    rw [(R.pointOf_eq_iff).2 ⟨e⟩, R.pointOf_restrict, R.pointOf_objOf]
  · rintro y y' ⟨h₁, h₂⟩
    obtain ⟨e⟩ := (compClass_eq_iff (c := baseChangeToComp f g t c₀ (S.objOf y))
      (d := baseChangeToComp f g t c₀ (S.objOf y'))).1 h₁
    obtain ⟨e'⟩ := baseChangeToComp_reflect R hf.2.1 c₀ h₂ e
    have := (S.pointOf_eq_iff (c := S.objOf y) (d := S.objOf y')).2 ⟨e'⟩
    exact (S.pointOf_objOf y).symm.trans (this.trans (S.pointOf_objOf y'))
  · intro ξ s hξs
    obtain ⟨c, rfl⟩ := exists_isoClass_eq _ _ _ ξ
    have h₀ : R.pointOf ((compFibreToBase f g t b).obj c) =
        R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (show op Z ⟶ b from Quiver.Hom.op s)).obj c₀) := by
      rw [R.pointOf_restrict, R.pointOf_objOf, ← hzs b s, ← compClassPoint_compClass]
      exact hξs
    obtain ⟨e⟩ := (R.pointOf_eq_iff).1 h₀
    obtain ⟨d, hd, ⟨i⟩⟩ := exists_baseChangeToComp_iso c₀ c s e
    obtain ⟨j⟩ := (S.pointOf_eq_iff (c := S.objOf (S.pointOf d)) (d := d)).1 (S.pointOf_objOf _)
    refine ⟨S.pointOf d, ?_, ?_⟩
    · obtain ⟨j'⟩ := baseChangeToComp_iso (f := f) (g := g) (t := t) c₀ j
      exact (compClass_eq_iff (c := baseChangeToComp f g t c₀ (S.objOf (S.pointOf d)))
        (d := c)).2 ⟨j' ≪≫ i⟩
    · exact (hom_eq (yoneda.obj Z) (T := b.unop) j.hom.snd).trans hd

/-- The presheaf of isomorphism classes of `A ×_C h_T` is an algebraic space when `f` is
representable by algebraic spaces. -/
theorem compClasses_isAlgebraicSpace_of_representable {P : BaseHomProperty.{u}}
    (hf : IsRepresentableWith P f) (R : SpaceRep g t)
    [∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))] :
    IsAlgebraicSpace (compClasses f g t) :=
  isAlgebraicSpace_of_relative (compClassesToSpace R) R.isAlgebraicSpace fun Z z => by
    obtain ⟨W, k, q, hpb, hW, -⟩ := compClasses_pullback_of_representable f g t hf R Z z
    exact ⟨W, k, q, hpb, hW⟩

/-- If `f` is representable by algebraic spaces with property `P` and `B ×_C h_T` is represented
by an algebraic space `R`, then `A ×_C h_T` is represented by an algebraic space `Q` whose
projection to `h_T` factors through `R.toBase` via a morphism `φ : Q.space ⟶ R.space` whose base
changes along representable presheaves satisfy `P`. -/
theorem spaceRep_vcomp_of_representable {P : BaseHomProperty.{u}}
    (hf : IsRepresentableWith P f)
    (R : SpaceRep g t) :
    ∃ (Q : SpaceRep (f.vcomp g) t) (φ : Q.space ⟶ R.space),
      Q.toBase = φ ≫ R.toBase ∧
      ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ R.space),
        ∃ (W : SchemePresheaf.{u}) (k : W ⟶ Q.space) (q : W ⟶ yoneda.obj Z),
          IsPullback k q φ z ∧ P q := by
  classical
  have : ∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) :=
    compFibre_small_of_representable hf R
  have hthin := compFibre_subsingleton_of_representable hf R
  have hrep : ∀ (b : Scheme.{u}ᵒᵖ) (x : (compClasses f g t).obj b),
      ∃ c, compClass f g t c = x := fun b x => exists_isoClass_eq _ _ _ x
  choose rep hrep' using hrep
  let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (compClasses f g t)).obj ⟨b⟩ ⥤
      CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x => rep b (pt _ (T := b.unop) x)
      map := fun {x y} k => eqToHom (congrArg (rep b) (hom_eq _ (T := b.unop) k))
      map_id := fun _ => (hthin b _ _).elim _ _
      map_comp := fun _ _ => (hthin b _ _).elim _ _ }
  let Q : SpaceRep (f.vcomp g) t := {
    space := compClasses f g t
    isAlgebraicSpace := compClasses_isAlgebraicSpace_of_representable f g t hf R
    equiv := E
    isEquivalence := fun b => by
      refine
        { faithful := ⟨fun _ => Discrete.hom_eq⟩
          full := ⟨fun {x y} k => ⟨homOfEq _ (T := b.unop) ?_, (hthin b _ _).elim _ _⟩⟩
          essSurj := ⟨fun c => ⟨(show ULift.{u + 1} (Discrete ((compClasses f g t).obj b)) from
            ⟨⟨compClass f g t c⟩⟩), ⟨Classical.choice (compClass_eq_iff.1 (hrep' b _))⟩⟩⟩ }
      have : IsGroupoid (A.obj ⟨b⟩) := hf.1 b.unop
      have : IsGroupoid (((schemeStack T).toSchPseudofunctor.obj ⟨b⟩)) :=
        (schemeStack T).isGroupoid b.unop
      have := compFibre_isIso ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor k
      exact (hrep' b _).symm.trans ((compClass_eq_iff.2 ⟨asIso k⟩).trans (hrep' b _))
    naturality := fun {b b'} v => NatIso.ofComponents (fun x => by
      refine Classical.choice (compClass_eq_iff.1 ?_)
      refine (hrep' b' _).trans ?_
      exact (congrArg ((compClasses f g t).map v) (hrep' b _).symm).trans (map_isoClass _ _ _ v _))
      (fun _ => (hthin b' _ _).elim _ _) }
  refine ⟨Q, compClassesToSpace R, ?_, fun Z z => ?_⟩
  · ext b x
    have hx : compClass f g t (Q.objOf x) = x := hrep' b x
    have hpoint : compClassPoint R b x =
        R.pointOf ((compFibreToBase f g t b).obj (Q.objOf x)) :=
      (congrArg (compClassPoint R b) hx.symm).trans (compClassPoint_compClass R (Q.objOf x))
    change pt (yoneda.obj T) (Q.objOf x).snd =
      pt (yoneda.obj T) (R.objOf (compClassPoint R b x)).snd
    rw [hpoint]
    let d := (compFibreToBase f g t b).obj (Q.objOf x)
    obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf d)) (d := d)).1
      (R.pointOf_objOf _)
    exact (hom_eq (yoneda.obj T) (T := b.unop) e.hom.snd).symm
  · obtain ⟨W, k, q, hpb, -, hq⟩ := compClasses_pullback_of_representable f g t hf R Z z
    exact ⟨W, k, q, hpb, hq⟩

end HodgeAtoms.Stack
