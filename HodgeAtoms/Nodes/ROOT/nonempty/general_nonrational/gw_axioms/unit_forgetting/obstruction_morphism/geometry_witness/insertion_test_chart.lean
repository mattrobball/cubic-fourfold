module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.comp_classes_public.compClasses
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.comp_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.assembly
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space


public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {A B C : SchPseudofunctor.{u}} (f : A.StrongTrans B) (g : B.StrongTrans C)
  {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)

/-- A test of a composite represents the presheaf of classes of its fibre categories,
with its given points corresponding to the classes of the represented objects. -/
@[blueprint "HodgeAtoms.Stack.insertion_comp_iso"]
theorem insertion_comp_iso (Q : SpaceRep (f.vcomp g) t)
    [∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))] :
    ∃ e : Q.space ≅ compClasses f g t, ∀ b (x : Q.space.obj b),
      e.hom.app b x = compClass f g t (Q.objOf x) := by
  let E : Q.space ⟶ compClasses f g t := {
    app := fun b => TypeCat.ofHom fun x => compClass f g t (Q.objOf x)
    naturality := by
      intro b b' v
      apply ConcreteCategory.hom_ext
      intro x
      change compClass f g t (Q.objOf (Q.space.map v x)) =
        (compClasses f g t).map v (compClass f g t (Q.objOf x))
      rw [map_isoClass]
      apply (compClass_eq_iff (f := f) (g := g) (t := t)).mpr
      exact ⟨(Q.naturality v).app (show ULift.{u + 1} (Discrete (Q.space.obj b)) from ⟨⟨x⟩⟩)⟩ }
  have : IsIso E := by
    suffices ∀ b, IsIso (E.app b) from NatIso.isIso_of_isIso_app E
    intro b
    apply (isIso_iff_bijective _).mpr
    constructor
    · intro x y he
      have h : Nonempty (Q.objOf x ≅ Q.objOf y) :=
        (compClass_eq_iff (f := f) (g := g) (t := t)).mp he
      simpa only [Q.pointOf_objOf] using Q.pointOf_eq_iff.mpr h
    · intro x
      obtain ⟨c, rfl⟩ := (show ∃ c, compClass f g t c = x from exists_isoClass_eq _ _ _ x)
      exact ⟨Q.pointOf c, (compClass_eq_iff (f := f) (g := g) (t := t)).mpr
        (Q.pointOf_eq_iff.mp (Q.pointOf_objOf (Q.pointOf c)))⟩
  exact ⟨asIso E, fun _ _ => rfl⟩

/-- The map between tests induced by a chart preserves the chart property by
base change and covers every point whose first component lifts to the chart. -/
@[blueprint "HodgeAtoms.Stack.insertion_test_chart"]
theorem insertion_test_chart {P : BaseHomProperty.{u}} (hf : IsRepresentableWith P f)
    (R : SpaceRep g t) (Q : SpaceRep (f.vcomp g) t) :
    ∃ φ : Q.space ⟶ R.space, Q.toBase = φ ≫ R.toBase ∧
      (∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ R.space),
        ∃ (W : SchemePresheaf.{u}) (k : W ⟶ Q.space) (q : W ⟶ yoneda.obj Z),
          IsPullback k q φ z ∧ IsAlgebraicSpace W ∧ P q) ∧
      ∀ b (x : R.space.obj b) (a : A.obj ⟨b⟩),
        ((f.app ⟨b⟩).toFunctor.obj a ≅ (R.objOf x).fst) →
        ∃ y : Q.space.obj b, φ.app b y = x := by
  have : ∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) :=
    compFibre_small_of_representable hf R
  obtain ⟨e, he⟩ := insertion_comp_iso f g t Q
  let φ := e.hom ≫ compClassesToSpace (f := f) R
  have hφ (b) (x : Q.space.obj b) : φ.app b x =
      R.pointOf ((compFibreToBase f g t b).obj (Q.objOf x)) := by
    change compClassPoint R b (e.hom.app b x) = _
    rw [he, compClassPoint_compClass]
  refine ⟨φ, ?_, ?_, ?_⟩
  · ext b x
    change pt (yoneda.obj T) (Q.objOf x).snd =
      pt (yoneda.obj T) (R.objOf (φ.app b x)).snd
    rw [hφ]
    let d := (compFibreToBase f g t b).obj (Q.objOf x)
    obtain ⟨i⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf d)) (d := d)).1
      (R.pointOf_objOf _)
    exact (hom_eq (yoneda.obj T) (T := b.unop) i.hom.snd).symm
  · intro Z z
    obtain ⟨W,k,q,hpb,hW,hq⟩ := compClasses_pullback_of_representable f g t hf R Z z
    refine ⟨W,k ≫ e.inv,q,?_,hW,hq⟩
    exact hpb.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [φ]) (by simp)
  · intro b x a i
    let d := R.objOf x
    let c : CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      ⟨a, d.snd, (g.app ⟨b⟩).toFunctor.mapIso i ≪≫ d.iso⟩
    refine ⟨Q.pointOf c, ?_⟩
    rw [hφ]
    refine Eq.trans (R.pointOf_eq_iff.mpr ?_) (R.pointOf_objOf x)
    obtain ⟨j⟩ := (Q.pointOf_eq_iff (c := Q.objOf (Q.pointOf c)) (d := c)).mp
      (Q.pointOf_objOf _)
    refine ⟨(compFibreToBase f g t b).mapIso j ≪≫ CategoricalPullback.mkIso i (Iso.refl _) ?_⟩
    exact (Category.comp_id _).symm.trans
      (congrArg (((compFibreToBase f g t b).obj c).iso.hom ≫ ·)
        ((t.app ⟨b⟩).toFunctor.map_id d.snd).symm)

end HodgeAtoms.Stack
