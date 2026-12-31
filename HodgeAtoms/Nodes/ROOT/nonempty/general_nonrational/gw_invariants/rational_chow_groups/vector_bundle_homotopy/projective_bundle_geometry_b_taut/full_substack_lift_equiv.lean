module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem categoricalPullback_fullSubcategory_isEquivalence
    {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    (p : A ⥤ B) (PW : ObjectProperty B) [PW.IsClosedUnderIsomorphisms]
    (PZ : ObjectProperty A) (hPZ : ∀ a, PZ a ↔ PW (p.obj a)) :
    let K : CategoricalPullback p PW.ι ⥤ PZ.FullSubcategory :=
      { obj := fun c => ⟨c.fst, (hPZ c.fst).mpr (PW.prop_of_iso c.iso.symm c.snd.property)⟩
        map := fun f => ⟨f.fst⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    K.IsEquivalence := by
  intro K
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro c₁ c₂ f g hfg
    have hfst : f.fst = g.fst := by
      have h := PZ.ι.congr_map hfg
      simp only [ObjectProperty.ι_map] at h
      exact h
    apply CategoricalPullback.hom_ext hfst
    apply PW.fullyFaithfulι.map_injective
    have hw1 := f.w
    have hw2 := g.w
    rw [hfst] at hw1
    exact (cancel_epi c₁.iso.hom).mp (hw1.symm.trans hw2)
  · intro c₁ c₂ h
    let k : c₁.snd ⟶ c₂.snd :=
      PW.fullyFaithfulι.preimage (c₁.iso.inv ≫ p.map h.hom ≫ c₂.iso.hom)
    refine ⟨⟨h.hom, k, ?_⟩, rfl⟩
    change p.map h.hom ≫ c₂.iso.hom = c₁.iso.hom ≫ PW.ι.map k
    rw [PW.fullyFaithfulι.map_preimage, Iso.hom_inv_id_assoc]
  · intro z
    let w : PW.FullSubcategory := ⟨p.obj z.obj, (hPZ z.obj).mp z.property⟩
    refine ⟨⟨z.obj, w, Iso.refl _⟩, ⟨Iso.refl _⟩⟩

theorem fullSubstackLift_isFiberwiseEquiv_of_twoCartesian
    {G P Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom P Y)
    (W : ClosedSubstack Y) (Z : ClosedSubstack P)
    (hprop : Z.objects.prop = (inverseImage p W.objects).prop)
    (u : StackInGroupoids.Hom G P)
    (q : StackInGroupoids.Hom G W.toStack)
    (hZprop : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
      Z.objects.prop T ((u.app T).toFunctor.obj w))
    (sqAt : TwoCartesianSquareAt.{u + 1, u, u + 1, u} p (by
      letI := W.isClosedUnderMapObj
      exact W.objects.ι) u q) :
    letI := Z.isClosedUnderMapObj
    StackInGroupoids.Hom.IsFiberwiseEquiv
      (fullSubstackLift Z.objects Z.isStack u hZprop) := by
  letI := W.isClosedUnderMapObj
  letI := Z.isClosedUnderMapObj
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  obtain ⟨sq, hapex, hfst, hsnd⟩ : ∃ Q : TwoCartesianSquare p W.objects.ι,
      Q.apex = G.toSchPseudofunctor ∧ HEq Q.fst u ∧ HEq Q.snd q :=
    ⟨sqAt.square, sqAt.apex_eq, sqAt.fst_heq, sqAt.snd_heq⟩
  cases sq with
  | mk _ _ _ apex fst snd comm isEquiv =>
    dsimp only at hapex hfst hsnd
    subst hapex
    cases hfst
    cases hsnd
    have hJ0 : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (p.app ⟨op T⟩).toFunctor (W.objects.ι.app ⟨op T⟩).toFunctor
        (G.toSchPseudofunctor.obj ⟨op T⟩)).obj
        ({ fst := (u.app ⟨op T⟩).toFunctor
           snd := (q.app ⟨op T⟩).toFunctor
           iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨op T⟩) } :
          CategoricalPullback.CatCommSqOver (p.app ⟨op T⟩).toFunctor
            (W.objects.ι.app ⟨op T⟩).toFunctor
            (G.toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence := isEquiv (op T)
    haveI : (W.objects.prop ⟨op T⟩).IsClosedUnderIsomorphisms := by
      letI := W.isClosedUnderIsomorphisms
      exact CategoryTheory.Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
        (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
    have hPZ : ∀ a, Z.objects.prop ⟨op T⟩ a ↔
        W.objects.prop ⟨op T⟩ ((p.app ⟨op T⟩).toFunctor.obj a) := by
      intro a
      rw [hprop]
      rfl
    let K : CategoricalPullback (p.app ⟨op T⟩).toFunctor (W.objects.ι.app ⟨op T⟩).toFunctor ⥤
        (Z.objects.prop ⟨op T⟩).FullSubcategory :=
      { obj := fun c => ⟨c.fst, (hPZ c.fst).mpr
          ((W.objects.prop ⟨op T⟩).prop_of_iso c.iso.symm c.snd.property)⟩
        map := fun f => ⟨f.fst⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    have hK : K.IsEquivalence :=
      categoricalPullback_fullSubcategory_isEquivalence
        (p.app ⟨op T⟩).toFunctor (W.objects.prop ⟨op T⟩) (Z.objects.prop ⟨op T⟩) hPZ
    let J := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (p.app ⟨op T⟩).toFunctor (W.objects.ι.app ⟨op T⟩).toFunctor
      (G.toSchPseudofunctor.obj ⟨op T⟩)).obj
      ({ fst := (u.app ⟨op T⟩).toFunctor
         snd := (q.app ⟨op T⟩).toFunctor
         iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨op T⟩) } :
        CategoricalPullback.CatCommSqOver (p.app ⟨op T⟩).toFunctor
          (W.objects.ι.app ⟨op T⟩).toFunctor
          (G.toSchPseudofunctor.obj ⟨op T⟩))
    have hJ : J.IsEquivalence := hJ0
    have hJK : J ⋙ K = ((fullSubstackLift Z.objects Z.isStack u hZprop).app ⟨op T⟩).toFunctor := by
      rfl
    rw [← hJK]
    haveI := hJ
    haveI := hK
    exact CategoryTheory.Functor.isEquivalence_trans J K

end HodgeAtoms.Stack
