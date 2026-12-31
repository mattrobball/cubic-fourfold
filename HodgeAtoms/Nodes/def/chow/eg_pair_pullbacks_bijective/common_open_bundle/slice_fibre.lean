module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.scheme_fibre_data
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # A 2-fibre product of schemes over a stack given over a base scheme

Let `F` be a stack in groupoids on schemes over `S`, and let `D` be the stack over `S` whose
`T`-points are the pairs of a map `g : T ⟶ S` and an object of `F(T, g)`. Let `h_{X₁} ⟶ D` and
`h_{X₂} ⟶ D` classify objects `x₁` and `x₂`. If `h_W ⟶ h_{X₁}` represents the maps `t : T ⟶ X₂`
over `S` with an isomorphism `q^* x₁ ≅ t^* x₂` in `F`, then `h_W` is the 2-fibre product.
-/

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The base change of a morphism along `g`, for the composite maps, is the conjugate of its image
by the comparison isomorphisms. -/
theorem pullHom_comp_eq {C : Type*} [Category C]
    {Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    {A₁ A₂ Y Y' : C} {M₁ : Q.obj ⟨op A₁⟩} {M₂ : Q.obj ⟨op A₂⟩} {f₁ : Y ⟶ A₁} {f₂ : Y ⟶ A₂}
    (φ : (Q.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (Q.map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Q) φ g (g ≫ f₁) (g ≫ f₂) rfl rfl =
      (Q.mapComp f₁.op.toLoc g.op.toLoc).hom.toNatTrans.app M₁ ≫
        (Q.map g.op.toLoc).toFunctor.map φ ≫
        (Q.mapComp f₂.op.toLoc g.op.toLoc).inv.toNatTrans.app M₂ := by
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  have h1 : Q.mapComp' f₁.op.toLoc g.op.toLoc (g ≫ f₁).op.toLoc rfl =
      Q.mapComp f₁.op.toLoc g.op.toLoc := Q.mapComp'_eq_mapComp f₁.op.toLoc g.op.toLoc
  have h2 : Q.mapComp' f₂.op.toLoc g.op.toLoc (g ≫ f₂).op.toLoc rfl =
      Q.mapComp f₂.op.toLoc g.op.toLoc := Q.mapComp'_eq_mapComp f₂.op.toLoc g.op.toLoc
  rw [h1, h2]
  rfl

/-- A map from a scheme `X` to a stack sends `q : T ⟶ X` to the base change along `q` of its value
at the identity, compatibly with base change. -/
theorem exists_schemeStack_app_iso {B : SchPseudofunctor.{u}} {X : Scheme.{u}}
    (φ : (schemeStack X).toSchPseudofunctor ⟶ B) (y₀ : B.obj ⟨op X⟩)
    (mark : (φ.app ⟨op X⟩).toFunctor.obj ⟨⟨𝟙 X⟩⟩ ≅ y₀) :
    ∃ iso : ∀ {T : Scheme.{u}} (q : T ⟶ X), (φ.app ⟨op T⟩).toFunctor.obj ⟨⟨q⟩⟩ ≅
        (B.map q.op.toLoc).toFunctor.obj y₀,
      ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) (q : T ⟶ X),
        (Cat.Hom.toNatIso (φ.naturality s.op.toLoc)).hom.app ⟨⟨q⟩⟩ ≫
            (B.map s.op.toLoc).toFunctor.map (iso q).hom =
          (iso (s ≫ q)).hom ≫ (B.mapComp q.op.toLoc s.op.toLoc).hom.toNatTrans.app y₀ := by
  let iso : ∀ {T : Scheme.{u}} (q : T ⟶ X), (φ.app ⟨op T⟩).toFunctor.obj ⟨⟨q⟩⟩ ≅
      (B.map q.op.toLoc).toFunctor.obj y₀ := fun {T} q =>
    eqToIso (congrArg (φ.app ⟨op T⟩).toFunctor.obj
        (ULift.ext (Discrete.ext (Category.comp_id q).symm))) ≪≫
      (Cat.Hom.toNatIso (φ.naturality q.op.toLoc)).app ⟨⟨𝟙 X⟩⟩ ≪≫
      (B.map q.op.toLoc).toFunctor.mapIso mark
  refine ⟨iso, fun {T' T} s qp => ?_⟩
  have hgen : ∀ {A : SchPseudofunctor.{u}}
      (hsub : ∀ {W : LocallyDiscrete Scheme.{u}ᵒᵖ} {x y : A.obj W} (u v : x ⟶ y), u = v)
      (ψ : A ⟶ B) (x₀ : A.obj ⟨op X⟩)
      (m : (ψ.app ⟨op X⟩).toFunctor.obj x₀ ≅ y₀)
      (f : T ⟶ X)
      (x_T : A.obj ⟨op T⟩) (x_T' : A.obj ⟨op T'⟩)
      (hT : x_T = (A.map f.op.toLoc).toFunctor.obj x₀)
      (hT' : x_T' = (A.map (s ≫ f).op.toLoc).toFunctor.obj x₀)
      (hS : x_T' = (A.map s.op.toLoc).toFunctor.obj x_T),
      let isoT : (ψ.app ⟨op T⟩).toFunctor.obj x_T ≅ (B.map f.op.toLoc).toFunctor.obj y₀ :=
        eqToIso (congrArg (ψ.app ⟨op T⟩).toFunctor.obj hT) ≪≫
          (Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app x₀ ≪≫
          (B.map f.op.toLoc).toFunctor.mapIso m
      let isoT' : (ψ.app ⟨op T'⟩).toFunctor.obj x_T' ≅
          (B.map (s ≫ f).op.toLoc).toFunctor.obj y₀ :=
        eqToIso (congrArg (ψ.app ⟨op T'⟩).toFunctor.obj hT') ≪≫
          (Cat.Hom.toNatIso (ψ.naturality (s ≫ f).op.toLoc)).app x₀ ≪≫
          (B.map (s ≫ f).op.toLoc).toFunctor.mapIso m
      (eqToIso (congrArg (ψ.app ⟨op T'⟩).toFunctor.obj hS)).hom ≫
        (Cat.Hom.toNatIso (ψ.naturality s.op.toLoc)).hom.app x_T ≫
        (B.map s.op.toLoc).toFunctor.map isoT.hom =
      isoT'.hom ≫ ((B.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app y₀) := by
    intro A hsub ψ x₀ m f x_T x_T' hT hT' hS isoT isoT'
    subst hT; subst hT'
    have hcomp_raw := Pseudofunctor.StrongTrans.naturality_comp_hom_app ψ f.op.toLoc s.op.toLoc x₀
    have hinv := Cat.Hom.inv_hom_id_toNatTrans_app (B.mapComp f.op.toLoc s.op.toLoc)
      ((ψ.app ⟨op X⟩).toFunctor.obj x₀)
    have hcomp_cancel :
        ((ψ.naturality (f.op.toLoc ≫ s.op.toLoc)).hom.toNatTrans.app x₀) ≫
          ((B.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app
            ((ψ.app ⟨op X⟩).toFunctor.obj x₀)) =
        ((ψ.app ⟨op T'⟩).toFunctor.map
            ((A.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app x₀)) ≫
          ((ψ.naturality s.op.toLoc).hom.toNatTrans.app ((A.map f.op.toLoc).toFunctor.obj x₀)) ≫
          ((B.map s.op.toLoc).toFunctor.map
            ((ψ.naturality f.op.toLoc).hom.toNatTrans.app x₀)) := by
      have h1 := congrArg (· ≫ (B.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app
        ((ψ.app ⟨op X⟩).toFunctor.obj x₀)) hcomp_raw
      calc _ = _ := h1
        _ = _ ≫ _ ≫ _ ≫ ((B.mapComp f.op.toLoc s.op.toLoc).inv.toNatTrans.app _ ≫
              (B.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app _) :=
            (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
        _ = _ ≫ _ ≫ _ ≫ 𝟙 _ := congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hinv))
        _ = _ := congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))
    have hmark := ((B.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans).naturality m.hom
    have hA_eq : (eqToIso (congrArg (ψ.app ⟨op T'⟩).toFunctor.obj hS)).hom =
        (ψ.app ⟨op T'⟩).toFunctor.map
          ((A.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app x₀) := by
      have h1 : eqToHom hS = (A.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app x₀ := hsub _ _
      rw [← h1]
      exact (eqToHom_map (ψ.app ⟨op T'⟩).toFunctor hS).symm
    dsimp only [isoT, isoT', Iso.trans_hom, Functor.mapIso_hom]
    rw [eqToIso_refl, eqToIso_refl, Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.id_comp]
    rw [(B.map s.op.toLoc).toFunctor.map_comp, ← Category.assoc, ← Category.assoc, hA_eq]
    calc (((ψ.app ⟨op T'⟩).toFunctor.map
              ((A.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app x₀) ≫
            (ψ.naturality s.op.toLoc).hom.toNatTrans.app
              ((A.map f.op.toLoc).toFunctor.obj x₀)) ≫
          (B.map s.op.toLoc).toFunctor.map ((ψ.naturality f.op.toLoc).hom.toNatTrans.app x₀)) ≫
          (B.map s.op.toLoc).toFunctor.map ((B.map f.op.toLoc).toFunctor.map m.hom)
        = ((ψ.app ⟨op T'⟩).toFunctor.map
              ((A.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app x₀) ≫
            (ψ.naturality s.op.toLoc).hom.toNatTrans.app
              ((A.map f.op.toLoc).toFunctor.obj x₀) ≫
            (B.map s.op.toLoc).toFunctor.map
              ((ψ.naturality f.op.toLoc).hom.toNatTrans.app x₀)) ≫
          (B.map s.op.toLoc).toFunctor.map ((B.map f.op.toLoc).toFunctor.map m.hom) :=
          congrArg (· ≫ _) (Category.assoc _ _ _)
      _ = ((ψ.naturality (f.op.toLoc ≫ s.op.toLoc)).hom.toNatTrans.app x₀ ≫
            (B.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app
              ((ψ.app ⟨op X⟩).toFunctor.obj x₀)) ≫
          (B.map s.op.toLoc).toFunctor.map ((B.map f.op.toLoc).toFunctor.map m.hom) :=
          congrArg (· ≫ _) hcomp_cancel.symm
      _ = (ψ.naturality (f.op.toLoc ≫ s.op.toLoc)).hom.toNatTrans.app x₀ ≫
            ((B.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app
              ((ψ.app ⟨op X⟩).toFunctor.obj x₀) ≫
            (B.map s.op.toLoc).toFunctor.map ((B.map f.op.toLoc).toFunctor.map m.hom)) :=
          Category.assoc _ _ _
      _ = (ψ.naturality (f.op.toLoc ≫ s.op.toLoc)).hom.toNatTrans.app x₀ ≫
            ((B.map (f.op.toLoc ≫ s.op.toLoc)).toFunctor.map m.hom ≫
            (B.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app y₀) :=
          congrArg (_ ≫ ·) hmark.symm
      _ = _ := (Category.assoc _ _ _).symm
  have h0 := hgen (fun _ _ => Discrete.hom_eq) φ
    ⟨⟨𝟙 X⟩⟩ mark qp ⟨⟨qp⟩⟩ ⟨⟨s ≫ qp⟩⟩
    (ULift.ext (Discrete.ext (Category.comp_id qp).symm))
    (ULift.ext (Discrete.ext (Category.comp_id (s ≫ qp)).symm))
    rfl
  exact (Category.id_comp _).symm.trans h0

section Slice

variable {S : Scheme.{u}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1})
  {X₁ X₂ : Scheme.{u}} (w₁ : X₁ ⟶ S) (w₂ : X₂ ⟶ S)
  (x₁ : F.obj ⟨op (Over.mk w₁)⟩) (x₂ : F.obj ⟨op (Over.mk w₂)⟩)

/-- The base change of the morphism of the slice extension given by a morphism of `F` is the one
given by its base change. -/
theorem lam_pullHom {T' T : Scheme.{u}} (s : T' ⟶ T) (q : T ⟶ X₁)
    (t : Over.mk (q ≫ w₁) ⟶ Over.mk w₂)
    (v : (F.map (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl).op.toLoc).toFunctor.obj
        x₁ ⟶ (F.map t.op.toLoc).toFunctor.obj x₂)
    (s' : Over.mk ((s ≫ q) ≫ w₁) ⟶ Over.mk (q ≫ w₁)) (hs' : s'.left = s)
    (hq : s' ≫ (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl) =
      Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl) :
    HEq (lam (F := F)
        (Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl) (s' ≫ t)
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) v s'
          (Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl) (s' ≫ t)
          hq rfl))
      (((sliceExtension F).mapComp q.op.toLoc s.op.toLoc).hom.toNatTrans.app
          (SliceExtension.mk w₁ x₁) ≫
        ((sliceExtension F).map s.op.toLoc).toFunctor.map (lam (F := F)
          (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl) t v) ≫
        ((sliceExtension F).mapComp t.left.op.toLoc s.op.toLoc).inv.toNatTrans.app
          (SliceExtension.mk w₂ x₂)) := by
  obtain ⟨qb, hb, rfl⟩ : ∃ (qb : T ⟶ X₂) (hb : qb ≫ w₂ = q ≫ w₁), t = Over.homMk qb hb :=
    ⟨t.left, Over.w t, Over.OverMorphism.ext rfl⟩
  obtain rfl : s' = Over.homMk s (Category.assoc _ _ _).symm := Over.OverMorphism.ext hs'
  refine HEq.trans ?_ (heq_of_eq (pullHom_comp_eq (Q := sliceExtension F) (f₁ := q) (f₂ := qb)
    (M₁ := SliceExtension.mk w₁ x₁) (M₂ := SliceExtension.mk w₂ x₂)
    (lam (F := F) (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl)
      (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₂) qb hb) v) s))
  have hgoal : ∀ (tb₂ : Over.mk ((s ≫ q) ≫ w₁) ⟶ Over.mk w₂)
      (hcomp : (Over.homMk s (Category.assoc _ _ _).symm :
          Over.mk ((s ≫ q) ≫ w₁) ⟶ Over.mk (q ≫ w₁)) ≫
        (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₂) qb hb) = tb₂)
      (heq : Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₂) (s ≫ qb)
        (by simp only [Category.assoc]; exact congrArg (s ≫ ·) hb) = tb₂),
      HEq (lam (F := F)
            (Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl) tb₂
            (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) v _
              (Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl) tb₂
              hq hcomp))
          (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := sliceExtension F)
            (lam (F := F) (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl)
              (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₂) qb hb) v)
            s (s ≫ q) (s ≫ qb) rfl rfl) := by
    intro tb₂ hcomp heq
    subst heq
    exact heq_of_eq (pullHom_lam (F := F) q qb hb v s (s ≫ q) (s ≫ qb) rfl rfl).symm
  exact hgoal _ rfl (Over.OverMorphism.ext rfl)

/-- A morphism of the slice extension between base changes of `x₁` and `x₂` comes from a morphism
of `F`. -/
theorem lam_surjective {Y : Over S} (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂)
    (l : ((sliceExtension F).map f₁.left.op.toLoc).toFunctor.obj (SliceExtension.mk w₁ x₁) ⟶
      ((sliceExtension F).map f₂.left.op.toLoc).toFunctor.obj (SliceExtension.mk w₂ x₂)) :
    ∃ v, lam (F := F) (x₁ := x₁) (x₂ := x₂) f₁ f₂ v = l := by
  obtain ⟨v, hv⟩ := (inclFibre (F := F) Y.left Y.hom).map_surjective
    ((isoP f₁ x₁).hom ≫ l ≫ (isoP f₂ x₂).inv)
  refine ⟨v, (congrArg (fun m => (isoP f₁ x₁).inv ≫ m ≫ (isoP f₂ x₂).hom) hv).trans ?_⟩
  exact (Iso.inv_comp_eq _).2 ((Category.assoc _ _ _).trans (congrArg _
    ((Category.assoc _ _ _).trans ((congrArg _ (isoP f₂ x₂).inv_hom_id).trans
      (Category.comp_id _)))))

/-- Morphisms of `F` with the same image in the slice extension are equal. -/
theorem lam_injective {Y : Over S} (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂) :
    Function.Injective (lam (F := F) (x₁ := x₁) (x₂ := x₂) f₁ f₂) := fun _ _ h =>
  (inclFibre (F := F) Y.left Y.hom).map_injective
    ((cancel_mono (isoP f₂ x₂).hom).1 ((cancel_epi (isoP f₁ x₁).inv).1 h))

/-- Let `D` be the stack over `S` given by a stack in groupoids `F` on schemes over `S`, and let
`cA : h_{X₁} ⟶ D` and `cB : h_{X₂} ⟶ D` classify `x₁` and `x₂`. If the maps `T ⟶ W` over
`q : T ⟶ X₁` correspond, compatibly with base change, to the maps `t : T ⟶ X₂` over `S` with a
morphism `q^* x₁ ⟶ t^* x₂` in `F`, then `h_W` is the 2-fibre product of `cA` and `cB`. -/
theorem exists_twoFiber_slice_overEquiv
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (hS : F.IsStack (Scheme.fppfTopology.over S))
    (cA : StackInGroupoids.Hom (schemeStack X₁) (StackOver.ofSlice F hG hS).X)
    (cB : StackInGroupoids.Hom (schemeStack X₂) (StackOver.ofSlice F hG hS).X)
    (mA : (cA.app ⟨op X₁⟩).toFunctor.obj ⟨⟨𝟙 X₁⟩⟩ ≅ SliceExtension.mk w₁ x₁)
    (mB : (cB.app ⟨op X₂⟩).toFunctor.obj ⟨⟨𝟙 X₂⟩⟩ ≅ SliceExtension.mk w₂ x₂)
    {W : Scheme.{u}} (r : W ⟶ X₁)
    (pnt : ∀ {T : Scheme.{u}} (q : T ⟶ X₁) (t : Over.mk (q ≫ w₁) ⟶ Over.mk w₂),
      ((F.map (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl).op.toLoc).toFunctor.obj
        x₁ ⟶ (F.map t.op.toLoc).toFunctor.obj x₂) → (T ⟶ W))
    (pnt_r : ∀ {T : Scheme.{u}} (q : T ⟶ X₁) (t) (v), pnt q t v ≫ r = q)
    (pnt_inj : ∀ {T : Scheme.{u}} (q : T ⟶ X₁) (t t') (v v'), pnt q t v = pnt q t' v' →
      (⟨t, v⟩ : Σ t : Over.mk (q ≫ w₁) ⟶ Over.mk w₂,
        ((F.map (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q
          rfl).op.toLoc).toFunctor.obj x₁ ⟶ (F.map t.op.toLoc).toFunctor.obj x₂)) = ⟨t', v'⟩)
    (pnt_surj : ∀ {T : Scheme.{u}} (g : T ⟶ W), ∃ t v, pnt (g ≫ r) t v = g)
    (pnt_pull : ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) (q : T ⟶ X₁) (t) (v)
      (s' : Over.mk ((s ≫ q) ≫ w₁) ⟶ Over.mk (q ≫ w₁)) (_ : s'.left = s)
      (hq : s' ≫ (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl) =
        Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl),
      pnt (s ≫ q) (s' ≫ t) (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) v s'
        (Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl) (s' ≫ t)
        hq rfl) = s ≫ pnt q t v) :
    ∃ G : TauCeti.Stack.twoFiberProduct.{u + 1, u} cA cB ⟶ (schemeStack W).toSchPseudofunctor,
      (∀ X, (G.app X).toFunctor.IsEquivalence) ∧
      Nonempty (G ≫ schemeStackMap r ≅ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cA cB) := by
  obtain ⟨isoA, natA⟩ := exists_schemeStack_app_iso cA (SliceExtension.mk w₁ x₁) mA
  obtain ⟨isoB, natB⟩ := exists_schemeStack_app_iso cB (SliceExtension.mk w₂ x₂) mB
  have hpull : ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) (q : T ⟶ X₁),
      ∃ s' : Over.mk ((s ≫ q) ≫ w₁) ⟶ Over.mk (q ≫ w₁), s'.left = s ∧
        s' ≫ (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl) =
          Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl :=
    fun s q => ⟨Over.homMk s (Category.assoc _ _ _).symm, rfl, Over.OverMorphism.ext rfl⟩
  choose bc hbc hbcq using @hpull
  refine exists_twoFiber_scheme_overEquiv_of_data cA cB r _ _ isoA isoB natA natB
    (Dat := fun {T} q => Σ t : Over.mk (q ≫ w₁) ⟶ Over.mk w₂,
      ((F.map (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q
        rfl).op.toLoc).toFunctor.obj x₁ ⟶ (F.map t.op.toLoc).toFunctor.obj x₂))
    (snd := fun d => d.1.left)
    (lam := fun {T q} d => lam (F := F)
      (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl) d.1 d.2)
    (lam_inj := ?_) (lam_surj := ?_)
    (pull := fun {T' T} s {q} d => ⟨bc s q ≫ d.1,
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) d.2 (bc s q)
        (Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl)
        (bc s q ≫ d.1) (hbcq s q) rfl⟩)
    (snd_pull := fun {T' T} s {q} d => (Over.comp_left _ _).trans (congrArg (· ≫ d.1.left) (hbc s q)))
    (lam_pull := fun {T' T} s {q} d => lam_pullHom F w₁ w₂ x₁ x₂ s q d.1 d.2 (bc s q) (hbc s q) (hbcq s q))
    (pnt := fun {T q} d => pnt q d.1 d.2)
    (pnt_r := fun {T q} d => pnt_r q d.1 d.2)
    (pnt_inj := fun {T q} d d' h => pnt_inj q d.1 d'.1 d.2 d'.2 h)
    (pnt_surj := fun {T} g => ?_)
    (pnt_pull := fun {T' T} s {q} d => pnt_pull s q d.1 d.2 (bc s q) (hbc s q) (hbcq s q))
  · rintro T q ⟨t, v⟩ ⟨t', v'⟩ h h'
    obtain rfl : t = t' := Over.OverMorphism.ext h
    exact congrArg (Sigma.mk t) (lam_injective F w₁ w₂ x₁ x₂ _ _ (eq_of_heq h'))
  · intro T q qb l
    have hb : qb ≫ w₂ = q ≫ w₁ := (SliceExtension.g_eq_of_hom l).symm
    obtain ⟨v, hv⟩ := lam_surjective F w₁ w₂ x₁ x₂
      (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl)
      (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₂) qb hb) l
    exact ⟨⟨_, v⟩, rfl, heq_of_eq hv⟩
  · obtain ⟨t, v, h⟩ := pnt_surj g
    exact ⟨⟨t, v⟩, h⟩

end Slice

end HodgeAtoms.Stack
