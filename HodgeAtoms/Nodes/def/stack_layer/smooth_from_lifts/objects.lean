module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.smooth_from_lifts.space
import HodgeAtoms.Nodes.«def».stack_layer.smooth_from_lifts.chart
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso

/-! # Smoothness of a representable map of stacks from lifting objects -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- Let `f : M ⟶ B` be a map of stacks representable by algebraic spaces, and `V` a locally
Noetherian smooth atlas of `B` over which the pullback of `M` is locally of finite type. Suppose that
for each small extension `Spec A ⟶ Spec A'` with `Spec A'` of finite type over the atlas, each object
`x` of `M` over `Spec A` and each identification of `f x` with the restriction of the object `d` of
the atlas over `Spec A'`, the object `x` extends to `Spec A'` together with the identification.
Then `f` is smooth. -/
theorem isRepresentableWith_smooth_of_object_lifts {M B : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom M B) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (V : SmoothAtlas B.toSchPseudofunctor) [IsLocallyNoetherian V.U]
    (hft : ∀ R : SpaceRep f V.map, HoldsViaSome @LocallyOfFiniteType R.toBase)
    (hlift : ∀ ⦃A' A : CommRingCat.{u}⦄ (φ : A' ⟶ A),
      Stacks.InfinitesimalLifting.IsSmallExtension φ →
      ∀ (β : Spec A' ⟶ V.U), LocallyOfFiniteType β →
      ∀ (d : B.toSchPseudofunctor.obj ⟨op (Spec A')⟩),
        d = (V.map.app ⟨op (Spec A')⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec A' ⟶ V.U)) from ⟨⟨β⟩⟩) →
      ∀ (x : M.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
        (h : (f.app ⟨op (Spec A)⟩).toFunctor.obj x ⟶
          (B.toSchPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj d),
        ∃ (y : M.toSchPseudofunctor.obj ⟨op (Spec A')⟩)
          (g : x ⟶ (M.toSchPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj y)
          (b : (f.app ⟨op (Spec A')⟩).toFunctor.obj y ⟶ d),
          (f.app ⟨op (Spec A)⟩).toFunctor.map g ≫
            (f.naturality (Spec.map φ).op.toLoc).hom.toNatTrans.app y ≫
            (B.toSchPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.map b = h) :
    IsRepresentableWith (HoldsViaSome @Smooth) f := by
  obtain ⟨R, -⟩ := hf.2.2 V.U V.map
  have hR : HoldsViaSome @Smooth R.toBase := by
    refine holdsViaSome_smooth_of_lifts R.toBase (hft R) fun A' A φ hφ α β hβ hα => ?_
    let a : R.space.obj (op (Spec A)) := yonedaEquiv α
    have ha : R.toBase.app (op (Spec A)) a = Spec.map φ ≫ β := by
      have h1 := congrArg yonedaEquiv hα
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map] at h1
      exact h1
    rw [R.toBase_app] at ha
    obtain ⟨o, ho⟩ : ∃ o, R.objOf a = o := ⟨_, rfl⟩
    have hao : R.pointOf o = a := by rw [← ho, R.pointOf_objOf]
    rw [ho] at ha
    obtain ⟨x, ⟨⟨s⟩⟩, i⟩ := o
    have hs : s = Spec.map φ ≫ β := ha
    subst hs
    have : IsGroupoid (B.toSchPseudofunctor.obj ⟨op (Spec A')⟩) := B.isGroupoid _
    have : IsGroupoid (M.toSchPseudofunctor.obj ⟨op (Spec A)⟩) := M.isGroupoid _
    obtain ⟨y, g, b, hgb⟩ := hlift φ hφ β hβ _ rfl x
      (i.hom ≫ (V.map.naturality (Spec.map φ).op.toLoc).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (Spec A' ⟶ V.U)) from ⟨⟨β⟩⟩))
    let c : CategoricalPullback (f.app ⟨op (Spec A')⟩).toFunctor
        (V.map.app ⟨op (Spec A')⟩).toFunctor :=
      ⟨y, (show ULift.{u + 1} (Discrete (Spec A' ⟶ V.U)) from ⟨⟨β⟩⟩), asIso b⟩
    have e : Nonempty (R.objOf a ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f V.map (Spec.map φ).op).obj c) := by
      rw [ho]
      refine ⟨CategoricalPullback.mkIso (asIso g) (Iso.refl _) ?_⟩
      have h3 := (Cat.Hom.toNatIso (V.map.naturality (Spec.map φ).op.toLoc)).hom_inv_id_app
        (show ULift.{u + 1} (Discrete (Spec A' ⟶ V.U)) from ⟨⟨β⟩⟩)
      have h4 : (V.map.app ⟨op (Spec A)⟩).toFunctor.map
          (𝟙 (show ULift.{u + 1} (Discrete (Spec A ⟶ V.U)) from ⟨⟨Spec.map φ ≫ β⟩⟩)) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      have h5 := congrArg (· ≫ (V.map.naturality (Spec.map φ).op.toLoc).inv.toNatTrans.app
        (show ULift.{u + 1} (Discrete (Spec A' ⟶ V.U)) from ⟨⟨β⟩⟩)) hgb
      refine Eq.trans ?_ (Eq.trans (Eq.trans h5 ?_) ((congrArg (i.hom ≫ ·) h4).symm))
      · refine Eq.trans ?_ (((congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans
          (Category.assoc _ _ _).symm))
        rfl
      · exact (Category.assoc _ _ _).trans (congrArg (i.hom ≫ ·) h3)
    have hc : R.space.map (Spec.map φ).op (R.pointOf c) = a := by
      rw [← R.pointOf_restrict, ← R.pointOf_objOf a]
      exact (R.pointOf_eq_iff.mpr e).symm
    refine ⟨yonedaEquiv.symm (R.pointOf c), ?_, ?_⟩
    · apply yonedaEquiv.injective
      rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact hc
    · apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map, R.toBase_app]
      obtain ⟨j⟩ := R.objOf_pointOf_iso c
      have : IsDiscrete ↑((schemeStack V.U).toSchPseudofunctor.obj ⟨op (Spec A')⟩) :=
        inferInstanceAs (IsDiscrete (ULift.{u + 1} (Discrete (Spec A' ⟶ V.U))))
      have h2 := IsDiscrete.eq_of_hom j.hom.snd
      rw [h2]
      rfl
  refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
  obtain ⟨RT, -⟩ := hf.2.2 T t
  exact ⟨RT, spaceRep_smooth_of_smoothAtlas f V R hR t RT⟩

end HodgeAtoms.Stack
