module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBase
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.comp_classes_public.compClasses
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.comp_classes
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space

/-! # The map between the spaces representing a composite and its second factor -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If `f` is representable with property `P`, the space representing `A ×_C h_T` maps to the
space representing `B ×_C h_T` by the expected formula on points, and the base changes of this
map to schemes have property `P`. -/
theorem exists_compositeSpaceMap_of_representable {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)
    {P : BaseHomProperty.{u}} (hf : IsRepresentableWith P f)
    (Q : SpaceRep (f.vcomp g) t) (R : SpaceRep g t) :
    ∃ θ : Q.space ⟶ R.space,
      (∀ (b : Scheme.{u}ᵒᵖ) (x : Q.space.obj b),
        θ.app b x = R.pointOf ((compFibreToBase f g t b).obj (Q.objOf x))) ∧
      ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ R.space),
        ∃ (W : SchemePresheaf.{u}) (k : W ⟶ Q.space) (q : W ⟶ yoneda.obj Z),
          IsPullback k q θ z ∧ P q := by
  classical
  have : ∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) :=
    compFibre_small_of_representable hf R
  have hQ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : Q.space.obj b) :
      Nonempty (Q.objOf (Q.space.map v x) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t v).obj (Q.objOf x)) := by
    apply (Q.pointOf_eq_iff).1
    rw [Q.pointOf_restrict, Q.pointOf_objOf, Q.pointOf_objOf]
  let η : Q.space ⟶ compClasses f g t :=
    { app := fun b => TypeCat.ofHom fun x => compClass f g t (Q.objOf x)
      naturality := fun b b' v => by
        apply ConcreteCategory.hom_ext
        intro x
        change compClass f g t (Q.objOf (Q.space.map v x)) =
          (compClasses f g t).map v (compClass f g t (Q.objOf x))
        rw [map_isoClass]
        exact compClass_eq_iff.2 (hQ v x) }
  have hη : IsIso η := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro b
    rw [CategoryTheory.isIso_iff_bijective]
    constructor
    · intro x y hxy
      have h1 : compClass f g t (Q.objOf x) = compClass f g t (Q.objOf y) := hxy
      have h2 := (Q.pointOf_eq_iff).2 (compClass_eq_iff.1 h1)
      rwa [Q.pointOf_objOf, Q.pointOf_objOf] at h2
    · intro y
      obtain ⟨c, rfl⟩ := exists_isoClass_eq _ _ _ y
      exact ⟨Q.pointOf c, compClass_eq_iff.2 (Q.objOf_pointOf_iso c)⟩
  refine ⟨η ≫ compClassesToSpace R, fun b x => compClassPoint_compClass R _, fun Z z => ?_⟩
  obtain ⟨W, k, q, hpb, -, hq⟩ := compClasses_pullback_of_representable f g t hf R Z z
  refine ⟨W, k ≫ inv η, q, ?_, hq⟩
  exact IsPullback.of_iso hpb (Iso.refl _) (asIso η).symm (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end HodgeAtoms.Stack
