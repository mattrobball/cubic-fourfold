module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_lft.smooth_atlas_equiv_transport
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A 2-commutative square whose top and bottom morphisms are equivalences is 2-Cartesian. -/
theorem isTwoCartesian_of_isFiberwiseEquiv {A B C D : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom A B} {l : StackInGroupoids.Hom A C}
    {r : StackInGroupoids.Hom B D} {b : StackInGroupoids.Hom C D}
    (ht : t.IsFiberwiseEquiv) (hb : b.IsFiberwiseEquiv)
    (w : Pseudofunctor.StrongTrans.Modification (t.vcomp r) (l.vcomp b))
    (hw : ∀ U, IsIso (w.app U)) : IsTwoCartesian t l r b := by
  refine ⟨{
    isGroupoidValued_source := fun T => B.isGroupoid T
    isGroupoidValued_target := fun T => D.isGroupoid T
    isGroupoidValued_base := fun T => C.isGroupoid T
    apex := A.toSchPseudofunctor
    fst := t
    snd := l
    comm := Pseudofunctor.StrongTrans.isoMk (fun a => asIso (w.app a)) (fun g => w.naturality g)
    isEquivalence := fun U => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  have : (b.app ⟨U⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hb U.unop
  have : (t.app ⟨U⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 ht U.unop
  have : IsGroupoid (C.toSchPseudofunctor.obj ⟨U⟩) := C.isGroupoid U.unop
  have : IsGroupoid (D.toSchPseudofunctor.obj ⟨U⟩) := D.isGroupoid U.unop
  have : (((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (r.app ⟨U⟩).toFunctor (b.app ⟨U⟩).toFunctor (A.toSchPseudofunctor.obj ⟨U⟩)).obj
      ({ fst := (t.app ⟨U⟩).toFunctor
         snd := (l.app ⟨U⟩).toFunctor
         iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
           (Pseudofunctor.StrongTrans.isoMk (fun a => asIso (w.app a)) (fun g => w.naturality g))
           ⟨U⟩) } :
        CategoricalPullback.CatCommSqOver (r.app ⟨U⟩).toFunctor (b.app ⟨U⟩).toFunctor
          (A.toSchPseudofunctor.obj ⟨U⟩))) ⋙
      CategoricalPullback.π₁ (r.app ⟨U⟩).toFunctor (b.app ⟨U⟩).toFunctor).IsEquivalence :=
    inferInstanceAs ((t.app ⟨U⟩).toFunctor.IsEquivalence)
  exact Functor.isEquivalence_of_comp_right _
    (CategoricalPullback.π₁ (r.app ⟨U⟩).toFunctor (b.app ⟨U⟩).toFunctor)

/-- Separatedness, finite type, flatness and pure relative dimension pass from a morphism of
stacks to an equivalent one. -/
theorem flat_pure_of_equiv {K : Type u} [Field K]
    {M₁ N₁ M₂ N₂ : StackOver (Spec (CommRingCat.of K))}
    (m₁ : StackOver.Hom M₁ N₁) (m₂ : StackOver.Hom M₂ N₂)
    (d : StackInGroupoids.Hom M₂.X M₁.X) (hd : d.IsFiberwiseEquiv)
    (e : StackOver.Hom N₂ N₁) (he : e.left.IsFiberwiseEquiv)
    (i : Pseudofunctor.StrongTrans.Modification (d.vcomp m₁.left)
      (Pseudofunctor.StrongTrans.vcomp m₂.left e.left))
    (hi : ∀ U, IsIso (i.app U))
    (h₂ : IsSeparatedDMFiniteType M₂) (h₂N : IsSeparatedDMFiniteType N₂) :
    IsSeparatedDMFiniteType M₁ ∧ IsSeparatedDMFiniteType N₁ ∧
      ∀ n : ℕ, IsFlatMorphismDMStacks m₂.left → IsPureRelativeDimensionDMStacks m₂.left n →
        IsFlatMorphismDMStacks m₁.left ∧ IsPureRelativeDimensionDMStacks m₁.left n := by
  have hstr : ∀ (T : Scheme.{u}) (x : M₂.X.toSchPseudofunctor.obj (.mk (op T))),
      M₁.str ((d.app (.mk (op T))).toFunctor.obj x) = M₂.str x := by
    intro T x
    exact (StackOver.Hom.str_app m₁ T _).symm.trans
      ((StacksBridge.str_eq_of_hom N₁ ((i.app (.mk (op T))).toNatTrans.app x)).trans
        ((StackOver.Hom.str_app e T _).trans (StackOver.Hom.str_app m₂ T x)))
  let d' : StackOver.Hom M₂ M₁ := StackOver.Hom.mk' d hstr
  have hd' : d'.left.IsFiberwiseEquiv := hd
  have h₁ := isSeparatedDMFiniteType_of_isFiberwiseEquiv d' hd' h₂
  have h₁N := isSeparatedDMFiniteType_of_isFiberwiseEquiv e he h₂N
  refine ⟨h₁, h₁N, fun n hf hp => ?_⟩
  obtain ⟨g, hg, ⟨σ⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv d' hd'
  obtain ⟨-, hgf, hgp⟩ := equiv_isProper_flat_pureDimensionZero h₁ h₂ g hg
  obtain ⟨-, hef, hep⟩ := equiv_isProper_flat_pureDimensionZero h₂N h₁N e he
  obtain ⟨hc, hcp⟩ := flat_and_pure_rel_dim_comp h₁ h₂ h₂N g m₂ hgf hf 0 n hgp hp
  let gm : StackOver.Hom M₁ N₂ :=
    Over.homMk (g.left ≫ m₂.left) (by rw [Category.assoc, Over.w m₂, Over.w g])
  obtain ⟨hc', hcp'⟩ := flat_and_pure_rel_dim_comp h₁ h₂N h₁N gm e hc hef (n + 0) 0 hcp hep
  have j : @Iso (M₁.X.toSchPseudofunctor ⟶ N₁.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (gm.left ≫ e.left) m₁.left := by
    let gL : M₁.X.toSchPseudofunctor ⟶ M₂.X.toSchPseudofunctor := g.left
    let dL : M₂.X.toSchPseudofunctor ⟶ M₁.X.toSchPseudofunctor := d
    let m₁L : M₁.X.toSchPseudofunctor ⟶ N₁.X.toSchPseudofunctor := m₁.left
    let m₂L : M₂.X.toSchPseudofunctor ⟶ N₂.X.toSchPseudofunctor := m₂.left
    let eL : N₂.X.toSchPseudofunctor ⟶ N₁.X.toSchPseudofunctor := e.left
    let iL : dL ≫ m₁L ≅ m₂L ≫ eL :=
      Pseudofunctor.StrongTrans.isoMk (fun a => @asIso _ _ _ _ (i.app a) (hi a)) (fun g => i.naturality g)
    let σL : gL ≫ dL ≅ 𝟙 M₁.X.toSchPseudofunctor := σ
    exact Bicategory.associator gL m₂L eL ≪≫ Bicategory.whiskerLeftIso gL iL.symm ≪≫
      (Bicategory.associator gL dL m₁L).symm ≪≫ Bicategory.whiskerRightIso σL m₁L ≪≫
      Bicategory.leftUnitor m₁L
  refine ⟨dmStacks_iso_transfer_flat j hc', ?_⟩
  have := dmStacks_iso_transfer_pure j hcp'
  have hn : 0 + (n + 0) = n := by omega
  rw [hn] at this
  exact this

/-- A regular closed immersion of codimension `n` stays one after composing with equivalences on
both sides. -/
theorem regularClosedImmersion_of_equiv {M₁ N₁ M₂ N₂ : StackInGroupoids.{u}}
    (m₁ : StackInGroupoids.Hom M₁ N₁) (m₂ : StackInGroupoids.Hom M₂ N₂)
    (d : StackInGroupoids.Hom M₂ M₁) (hd : d.IsFiberwiseEquiv)
    (e : StackInGroupoids.Hom N₂ N₁) (he : e.IsFiberwiseEquiv)
    (i : Pseudofunctor.StrongTrans.Modification (d.vcomp m₁) (m₂.vcomp e))
    (hi : ∀ U, IsIso (i.app U))
    (n : ℕ) (hm : IsStackRegularClosedImmersionOfCodimension n m₂) :
    IsStackRegularClosedImmersionOfCodimension n m₁ := by
  let dL : M₂.toSchPseudofunctor ⟶ M₁.toSchPseudofunctor := d
  let m₁L : M₁.toSchPseudofunctor ⟶ N₁.toSchPseudofunctor := m₁
  let m₂L : M₂.toSchPseudofunctor ⟶ N₂.toSchPseudofunctor := m₂
  let eL : N₂.toSchPseudofunctor ⟶ N₁.toSchPseudofunctor := e
  have : ∀ a, (dL.app a).toFunctor.IsEquivalence :=
    fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hd a.as.unop
  have : ∀ a, (eL.app a).toFunctor.IsEquivalence :=
    fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 he a.as.unop
  let D := dL.equivalenceOfIsEquivalence
  let E := eL.equivalenceOfIsEquivalence
  let iL : dL ≫ m₁L ≅ m₂L ≫ eL :=
    Pseudofunctor.StrongTrans.isoMk (fun a => @asIso _ _ _ _ (i.app a) (hi a)) (fun g => i.naturality g)
  let j : D.inv ≫ m₂L ≫ eL ≅ m₁L :=
    Bicategory.whiskerLeftIso D.inv iL.symm ≪≫ (Bicategory.associator D.inv dL m₁L).symm ≪≫
      Bicategory.whiskerRightIso D.counit m₁L ≪≫ Bicategory.leftUnitor m₁L
  let w : D.inv ≫ m₂L ≅ m₁L ≫ E.inv :=
    (Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso (D.inv ≫ m₂L) E.unit ≪≫
      (Bicategory.associator _ eL E.inv).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.associator D.inv m₂L eL ≪≫ j) E.inv
  have hDinv : StackInGroupoids.Hom.IsFiberwiseEquiv (X := M₁) (Y := M₂) D.inv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T =>
      Bicategory.Equivalence.isEquivalence_inv_app D _
  have hEinv : StackInGroupoids.Hom.IsFiberwiseEquiv (X := N₁) (Y := N₂) E.inv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T =>
      Bicategory.Equivalence.isEquivalence_inv_app E _
  have hX : IsTwoCartesian (A := M₁) (B := M₂) (C := N₁) (D := N₂) D.inv m₁ m₂ E.inv :=
    isTwoCartesian_of_isFiberwiseEquiv hDinv hEinv w.hom.as fun U => ⟨w.inv.as.app U,
      congrArg (fun x => x.as.app U) w.hom_inv_id, congrArg (fun x => x.as.app U) w.inv_hom_id⟩
  obtain ⟨hci, ⟨a₀⟩, hreg⟩ := (isStackRegularClosedImmersionOfCodimension_iff n m₂).1 hm
  refine (isStackRegularClosedImmersionOfCodimension_iff n m₁).2 ⟨?_, ?_, fun a U k _ q hsq => ?_⟩
  · have h1 : IsClosedImmersion (X := M₂) (Y := N₁) (m₂L ≫ eL) := by
      refine isRepresentableWith_comp_of_section _ m₂L eL E.inv (fun b => ?_) E.counit
        (fun T => N₁.isGroupoid T) hci
      exact ⟨inferInstance, inferInstance⟩
    have h2 := IsClosedImmersion.precomp_fiberwiseEquiv (X := M₁) D.inv hDinv (m₂L ≫ eL) h1
    exact isRepresentableWith_of_iso j h2
  · exact ⟨{
      U := a₀.U
      map := a₀.map ≫ E.hom
      isSmooth := (smoothAtlas_equiv_transport E a₀).1
      isSurjective := (smoothAtlas_equiv_transport E a₀).2 }⟩
  · let a' : SmoothAtlas N₂.toSchPseudofunctor :=
      { U := a.U
        map := a.map ≫ E.symm.hom
        isSmooth := (smoothAtlas_equiv_transport E.symm a).1
        isSurjective := (smoothAtlas_equiv_transport E.symm a).2 }
    have hsq' := isTwoCartesian_paste_left (A := M₁) (A' := schemeStack U) hX hsq rfl rfl
    exact hreg a' U k _ hsq'

end HodgeAtoms.Stack
