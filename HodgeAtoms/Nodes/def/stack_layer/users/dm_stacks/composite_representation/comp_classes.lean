module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.fibre_comparison
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.comp_classes_public.compClasses

/-! # The presheaf of isomorphism classes of `A ×_C h_T` is an algebraic space representing it -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {A B C : SchPseudofunctor.{u}} (f : A.StrongTrans B) (g : B.StrongTrans C)
  {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)
  [∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
    (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))]



variable {f g t}

theorem compClass_eq_iff {b : Scheme.{u}ᵒᵖ}
    {c d : CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} :
    compClass f g t c = compClass f g t d ↔ Nonempty (c ≅ d) :=
  isoClass_eq_iff _ _ _




/-- The presheaf of classes of `A ×_C h_T` is an algebraic space. -/
theorem compClasses_isAlgebraicSpace (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (R : SpaceRep g t) : IsAlgebraicSpace (compClasses f g t) := by
  refine isAlgebraicSpace_of_relative (compClassesToSpace R) R.isAlgebraicSpace fun Z z => ?_
  let x₀ : R.space.obj (op Z) := yonedaEquiv z
  let c₀ := R.objOf x₀
  obtain ⟨S, -⟩ := hf.2.2 Z (pointTrans B Z c₀.fst)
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
    S.isAlgebraicSpace⟩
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

end HodgeAtoms.Stack
