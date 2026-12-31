module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.fiberwise_equiv_of_total_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
/-! # The slice extension of the slice pseudofunctor of a stack over `S` is the stack itself -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
namespace HodgeAtoms.Stack
section General
universe v u v' u'
variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (S : C)

private theorem map₂_self {a b : LocallyDiscrete Cᵒᵖ} {p : a ⟶ b} (θ : p ⟶ p) :
    F.map₂ θ = 𝟙 _ := by
  rw [Subsingleton.elim θ (𝟙 p), F.map₂_id]

private theorem over_mapId_inv_app (U : Over S) (x : F.obj ⟨op U.left⟩) :
    ((F.over S).mapId ⟨op U⟩).inv.toNatTrans.app x =
      (F.mapId ⟨op U.left⟩).inv.toNatTrans.app x :=
  (congrArg (fun k => ((F.mapId ⟨op U.left⟩).inv ≫ k).toNatTrans.app x)
    (map₂_self F (p := 𝟙 (⟨op U.left⟩ : LocallyDiscrete Cᵒᵖ))
      ((Over.forget S).op.toPseudofunctor.mapId ⟨op U⟩).inv)).trans (Category.comp_id _)

private theorem over_mapComp_inv_app {U V W : Over S} (f : U ⟶ V) (g : V ⟶ W)
    (x : F.obj ⟨op W.left⟩) :
    ((F.over S).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app x =
      (F.mapComp g.left.op.toLoc f.left.op.toLoc).inv.toNatTrans.app x :=
  (congrArg (fun k => ((F.mapComp g.left.op.toLoc f.left.op.toLoc).inv ≫ k).toNatTrans.app x)
    (map₂_self F (p := g.left.op.toLoc ≫ f.left.op.toLoc)
      ((Over.forget S).op.toPseudofunctor.mapComp g.op.toLoc f.op.toLoc).inv)).trans
    (Category.comp_id _)

variable {F S} (P : (F.over S).ObjectProperty) [P.IsClosedUnderMapObj]

/-- The functor from the total category of a sub-pseudofunctor of `F` restricted to `C/S` to the
total category of `F`. -/
private def overPropertyTotal : P.fullsubcategory.CoGrothendieck ⥤ F.CoGrothendieck where
  obj A := ⟨A.base.left, A.fiber.obj⟩
  map f := ⟨f.base.left, f.fiber.hom⟩
  map_id A := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    exact (over_mapId_inv_app F S A.base A.fiber.obj).trans (Category.comp_id _).symm
  map_comp {A B D} f g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact congrArg (fun k => f.fiber.hom ≫
      (F.map f.base.left.op.toLoc).toFunctor.map g.fiber.hom ≫ k)
      (over_mapComp_inv_app F S f.base g.base D.fiber.obj)

private theorem overPropertyTotal_isEquivalence
    (h₁ : ∀ A B : P.fullsubcategory.CoGrothendieck,
      ∀ k : (⟨A.base.left, A.fiber.obj⟩ : F.CoGrothendieck) ⟶ ⟨B.base.left, B.fiber.obj⟩,
        k.base ≫ B.base.hom = A.base.hom)
    (h₂ : ∀ (T : C) (x : F.obj ⟨op T⟩), ∃ g : T ⟶ S, P.prop ⟨op (Over.mk g)⟩ x) :
    (overPropertyTotal P).IsEquivalence := by
  have hf : (overPropertyTotal P).Faithful := ⟨by
    rintro A B ⟨b, f⟩ ⟨b', f'⟩ h
    have hb : b = b' := Over.OverMorphism.ext (congrArg Pseudofunctor.CoGrothendieck.Hom.base h)
    subst hb
    have hfib : f.hom = f'.hom :=
      (Pseudofunctor.CoGrothendieck.Hom.congr h).trans (Category.comp_id _)
    exact congrArg _ (ObjectProperty.hom_ext _ hfib)⟩
  have hF : (overPropertyTotal P).Full := ⟨by
    intro A B k
    exact ⟨⟨Over.homMk k.base (h₁ A B k), ObjectProperty.homMk k.fiber⟩, rfl⟩⟩
  have hE : (overPropertyTotal P).EssSurj := ⟨by
    rintro ⟨T, x⟩
    obtain ⟨g, hg⟩ := h₂ T x
    exact ⟨⟨Over.mk g, ⟨x, hg⟩⟩, ⟨Iso.refl _⟩⟩⟩
  exact {}
end General

universe u

/-- A morphism in the total category of a stack over `S` commutes with the structure maps. -/
private theorem StackOver.total_hom_str {S : Scheme.{u}} (X : StackOver S)
    {A B : X.X.toSchPseudofunctor.CoGrothendieck} (k : A ⟶ B) :
    k.base ≫ X.str B.fiber = X.str A.fiber := by
  have h := eq_of_hom_schemeFibre
    ((Pseudofunctor.CoGrothendieck.map X.toBase).map k).fiber
  exact (congrArg (fun z => (ULift.down z).as) h).symm

private theorem StackOver.str_of_sliceProperty {S : Scheme.{u}} (X : StackOver S) (U : Over S)
    (x : X.X.toSchPseudofunctor.obj ⟨op U.left⟩) :
    X.sliceProperty.prop ⟨op U⟩ x ↔ X.str x = U.hom := by
  rw [X.sliceProperty_iff]
  constructor
  · intro h
    exact congrArg (fun z => (ULift.down z).as) h
  · intro h
    exact congrArg (fun g => (⟨⟨g⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op U.left⟩)) h

/-- `StackOver.ofSlice` of the slice pseudofunctor of `X` is equivalent to `X` over `S`. -/
theorem StackOver.ofSlice_sliceProperty_equiv {S : Scheme.{u}} (X : StackOver S) :
    ∃ e : StackOver.Hom
        (StackOver.ofSlice X.sliceProperty.fullsubcategory
          (fun U => X.sliceProperty_isGroupoid U) X.sliceProperty_isStack) X,
      e.left.IsFiberwiseEquiv := by
  have hstr : ∀ A : X.sliceProperty.fullsubcategory.CoGrothendieck,
      X.str (T := A.base.left) A.fiber.obj = A.base.hom := fun A =>
    (StackOver.str_of_sliceProperty X A.base A.fiber.obj).1 A.fiber.property
  have ht : (overPropertyTotal X.sliceProperty).IsEquivalence :=
    overPropertyTotal_isEquivalence X.sliceProperty
      (fun A B k => by rw [← hstr A, ← hstr B]; exact StackOver.total_hom_str X k)
      (fun T x => ⟨X.str x, (StackOver.str_of_sliceProperty X (Over.mk (X.str x)) x).2 rfl⟩)
  have hc := sliceExtensionTotalComparison_isEquivalence X.sliceProperty.fullsubcategory
  let t := sliceExtensionTotalComparison X.sliceProperty.fullsubcategory ⋙
    overPropertyTotal X.sliceProperty
  let over : t ⋙ Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor ≅
      Pseudofunctor.CoGrothendieck.forget (sliceExtension X.sliceProperty.fullsubcategory) :=
    sliceExtensionTotalComparisonProjection X.sliceProperty.fullsubcategory
  obtain ⟨α, e, he⟩ := HodgeAtoms.strongTrans_of_fibredFunctor (fun U => X.X.isGroupoid U.unop)
    t over
  have hα : (Pseudofunctor.CoGrothendieck.map α).IsEquivalence :=
    Functor.isEquivalence_of_iso e.symm
  refine ⟨StackOver.Hom.mk' (𝒳 := StackOver.ofSlice X.sliceProperty.fullsubcategory
    (fun U => X.sliceProperty_isGroupoid U) X.sliceProperty_isStack) α ?_, ?_⟩
  · intro T x
    change (totalProj X.sliceProperty.fullsubcategory).Fiber T at x
    rcases x with ⟨A, hA⟩
    subst hA
    let a : (sliceExtension X.sliceProperty.fullsubcategory).CoGrothendieck :=
      ⟨A.base.left, (⟨A, rfl⟩ : (totalProj X.sliceProperty.fullsubcategory).Fiber A.base.left)⟩
    have h1 := StackOver.total_hom_str X (e.hom.app a)
    have h2 : (e.hom.app a).base = 𝟙 A.base.left := (Category.comp_id _).symm.trans (he a)
    have h3 : (e.hom.app a).base ≫ X.str (T := A.base.left) A.fiber.obj = A.base.hom := by
      rw [hstr A]
      exact (congrArg (· ≫ A.base.hom) h2).trans (Category.id_comp _)
    exact h1.symm.trans h3
  · exact isFiberwiseEquiv_of_map_isEquivalence (V := (StackOver.ofSlice X.sliceProperty.fullsubcategory
      (fun U => X.sliceProperty_isGroupoid U) X.sliceProperty_isStack).X) (L := X.X) α hα

/-- The functor from the total category of the slice pseudofunctor of `X` to the total category
of `X`, forgetting the arrow to `S` and the condition that the point lies over it. -/
def StackOver.slicePropertyTotal {S : Scheme.{u}} (X : StackOver S) :
    X.sliceProperty.fullsubcategory.CoGrothendieck ⥤
      X.X.toSchPseudofunctor.CoGrothendieck :=
  overPropertyTotal X.sliceProperty

/-- The forgetful functor from the total category of the slice pseudofunctor of `X` to the
total category of `X` is an equivalence. -/
theorem StackOver.slicePropertyTotal_isEquivalence {S : Scheme.{u}} (X : StackOver S) :
    (StackOver.slicePropertyTotal X).IsEquivalence := by
  have hstr : ∀ A : X.sliceProperty.fullsubcategory.CoGrothendieck,
      X.str (T := A.base.left) A.fiber.obj = A.base.hom := fun A =>
    (StackOver.str_of_sliceProperty X A.base A.fiber.obj).1 A.fiber.property
  exact overPropertyTotal_isEquivalence X.sliceProperty
    (fun A B k => by rw [← hstr A, ← hstr B]; exact StackOver.total_hom_str X k)
    (fun T x => ⟨X.str x, (StackOver.str_of_sliceProperty X (Over.mk (X.str x)) x).2 rfl⟩)

end HodgeAtoms.Stack

