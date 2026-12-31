module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.slice_translation_algebra
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.twist_normal
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Pulling back a 2-fibre product over `BG` along `f` and twisting the gluing isomorphism by `1`
recovers `f` up to 2-isomorphism. -/
theorem twoFiberProduct_lift_twist_one_iso {S : Scheme.{u}} (G : Grp (Over S))
    [IsCommMonObj G.X]
    {Q B K : SchPseudofunctor.{u}}
    (q : Q ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (c : B ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (f : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q c)
    (s : ∀ (V : Scheme.{u}), K.obj ⟨op V⟩ → (V ⟶ G.X.left))
    (s_hom : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩}, (x ⟶ y) → s V x = s V y)
    (s_pull : ∀ {V' V : Scheme.{u}} (u : V' ⟶ V) (x : K.obj ⟨op V⟩),
      s V' ((K.map u.op.toLoc).toFunctor.obj x) = u ≫ s V x)
    (s_over : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      s V x ≫ G.X.hom = SliceExtension.g
        ((((f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c).app ⟨op V⟩).toFunctor.obj x))
    (hs_one : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      s V x = (1 : Over.mk (SliceExtension.g
        ((((f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c).app ⟨op V⟩).toFunctor.obj x)) ⟶ G.X).left) :
    Nonempty (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
        (f ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c)
        (f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c)
        ((α_ f (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c) q) ≪≫
          Bicategory.whiskerLeftIso f (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
          (α_ f (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) c).symm ≪≫
          sliceQuotientTranslationIso G
            ((f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c)
            s s_hom s_pull s_over) ≅ f) := by
  have hT : sliceQuotientTranslationIso G
      ((f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c) s s_hom s_pull s_over =
      Iso.refl _ :=
    sliceQuotientTranslationIso_one G
      ((f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c) s s_hom s_pull s_over hs_one
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk q c
    (TauCeti.Stack.twoFiberProduct.liftCompFst q c _ _ _)
    (TauCeti.Stack.twoFiberProduct.liftCompSnd q c _ _ _) ?_⟩
  rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
  simp [hT, Category.assoc]

/-- Precomposing a twisted endomorphism `lift fst snd (iso ≪≫ γ₁)` of a 2-fibre product with
`p : K ⟶ twoFiberProduct q c` produces the twisted lift of `p` by any `γ₂` agreeing pointwise
with `γ₁` along `p`. -/
theorem twoFiberProduct_precomp_lift_iso
    {Q B H K : SchPseudofunctor.{u}}
    (q : Q ⟶ H) (c : B ⟶ H)
    (p : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q c)
    (γ₁ : TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c ≫ c ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c ≫ c)
    (γ₂ : (p ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c ≅
      (p ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c)
    (hγ : ∀ (V : Scheme.{u}) (w : K.obj ⟨op V⟩),
      (γ₁.hom.as.app ⟨op V⟩).toNatTrans.app ((p.app ⟨op V⟩).toFunctor.obj w) =
        (γ₂.hom.as.app ⟨op V⟩).toNatTrans.app w) :
    Nonempty (p ≫ TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c)
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c ≪≫ γ₁) ≅
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
        (p ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c)
        (p ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c)
        ((α_ p (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c) q) ≪≫
          Bicategory.whiskerLeftIso p (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
          (α_ p (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) c).symm ≪≫ γ₂)) := by
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c
  let Lτ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c fst snd
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c ≪≫ γ₁)
  let Lgp := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c (p ≫ fst) (p ≫ snd)
    ((α_ p fst q) ≪≫ Bicategory.whiskerLeftIso p (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
      (α_ p snd c).symm ≪≫ γ₂)
  let e₁ : (p ≫ Lτ) ≫ fst ≅ Lgp ≫ fst :=
    (α_ p Lτ fst) ≪≫
    Bicategory.whiskerLeftIso p (TauCeti.Stack.twoFiberProduct.liftCompFst q c _ _ _) ≪≫
    (TauCeti.Stack.twoFiberProduct.liftCompFst q c _ _ _).symm
  let e₂ : (p ≫ Lτ) ≫ snd ≅ Lgp ≫ snd :=
    (α_ p Lτ snd) ≪≫
    Bicategory.whiskerLeftIso p (TauCeti.Stack.twoFiberProduct.liftCompSnd q c _ _ _) ≪≫
    (TauCeti.Stack.twoFiberProduct.liftCompSnd q c _ _ _).symm
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk q c e₁ e₂ ?_⟩
  ext V w
  rcases V with ⟨⟨V⟩⟩
  let pw := (p.app ⟨op V⟩).toFunctor.obj w
  change (q.app ⟨op V⟩).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
      𝟙 _ ≫ (𝟙 _ ≫ pw.iso.hom ≫ 𝟙 _ ≫ (γ₂.hom.as.app ⟨op V⟩).toNatTrans.app w) ≫ 𝟙 _ =
    𝟙 _ ≫ (pw.iso.hom ≫ (γ₁.hom.as.app ⟨op V⟩).toNatTrans.app pw) ≫
      𝟙 _ ≫ (c.app ⟨op V⟩).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
  simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
  exact (congrArg (pw.iso.hom ≫ ·) (hγ V w).symm).trans (Category.comp_id _).symm

/-- Abstract composition law for twisted lifts into a 2-fibre product over an arbitrary stack
pseudofunctor `H`: if `M ≫ f` is isomorphic to the `T₁`-twist of `f'`, and `T₂` commutes past
the second projection of the isomorphism into `T₂'` with `T₁ ≪≫ T₂' = T₁₂`, then `M` followed
by the `T₂`-twist of `f` is isomorphic to the `T₁₂`-twist of `f'`. -/
theorem twoFiberProduct_comp_lift_iso
    {Q B H K K' : SchPseudofunctor.{u}}
    (q : Q ⟶ H) (c : B ⟶ H)
    (M : K' ⟶ K)
    (f : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q c)
    (f' : K' ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q c)
    (T₁ : (f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c ≅
      (f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c)
    (T₂ : (f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c ≅
      (f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c)
    (T₂' : (f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c ≅
      (f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c)
    (T₁₂ : (f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c ≅
      (f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c)
    (hcompT : T₁ ≪≫ T₂' = T₁₂)
    (β : M ≫ f ≅
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
        (f' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c)
        (f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c)
        ((α_ f' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c) q) ≪≫
          Bicategory.whiskerLeftIso f' (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
          (α_ f' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) c).symm ≪≫ T₁))
    (hnat : ∀ (V : Scheme.{u}) (k : K'.obj ⟨op V⟩),
      (T₂.hom.as.app ⟨op V⟩).toNatTrans.app ((M.app ⟨op V⟩).toFunctor.obj k) ≫
        (c.app ⟨op V⟩).toFunctor.map ((β.hom.as.app ⟨op V⟩).toNatTrans.app k).snd =
      (c.app ⟨op V⟩).toFunctor.map ((β.hom.as.app ⟨op V⟩).toNatTrans.app k).snd ≫
        (T₂'.hom.as.app ⟨op V⟩).toNatTrans.app k) :
    Nonempty (M ≫ TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
        (f ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c)
        (f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c)
        ((α_ f (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c) q) ≪≫
          Bicategory.whiskerLeftIso f (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
          (α_ f (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) c).symm ≪≫ T₂) ≅
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
        (f' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c)
        (f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c)
        ((α_ f' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c) q) ≪≫
          Bicategory.whiskerLeftIso f' (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
          (α_ f' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) c).symm ≪≫ T₁₂)) := by
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c
  let L₁ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
    (f' ≫ fst) (f' ≫ snd)
    ((α_ f' fst q) ≪≫ Bicategory.whiskerLeftIso f' (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
      (α_ f' snd c).symm ≪≫ T₁)
  let L₂ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
    (f ≫ fst) (f ≫ snd)
    ((α_ f fst q) ≪≫ Bicategory.whiskerLeftIso f (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
      (α_ f snd c).symm ≪≫ T₂)
  let L₁₂ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
    (f' ≫ fst) (f' ≫ snd)
    ((α_ f' fst q) ≪≫ Bicategory.whiskerLeftIso f' (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
      (α_ f' snd c).symm ≪≫ T₁₂)
  let e₁ : (M ≫ L₂) ≫ fst ≅ L₁₂ ≫ fst :=
    (α_ M L₂ fst) ≪≫
    Bicategory.whiskerLeftIso M (TauCeti.Stack.twoFiberProduct.liftCompFst q c _ _ _) ≪≫
    (α_ M f fst).symm ≪≫
    Bicategory.whiskerRightIso β fst ≪≫
    TauCeti.Stack.twoFiberProduct.liftCompFst q c _ _ _ ≪≫
    (TauCeti.Stack.twoFiberProduct.liftCompFst q c _ _ _).symm
  let e₂ : (M ≫ L₂) ≫ snd ≅ L₁₂ ≫ snd :=
    (α_ M L₂ snd) ≪≫
    Bicategory.whiskerLeftIso M (TauCeti.Stack.twoFiberProduct.liftCompSnd q c _ _ _) ≪≫
    (α_ M f snd).symm ≪≫
    Bicategory.whiskerRightIso β snd ≪≫
    TauCeti.Stack.twoFiberProduct.liftCompSnd q c _ _ _ ≪≫
    (TauCeti.Stack.twoFiberProduct.liftCompSnd q c _ _ _).symm
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk q c e₁ e₂ ?_⟩
  ext V k
  rcases V with ⟨⟨V⟩⟩
  let Mk := (M.app ⟨op V⟩).toFunctor.obj k
  let βk : (f.app ⟨op V⟩).toFunctor.obj Mk ⟶ (L₁.app ⟨op V⟩).toFunctor.obj k :=
    (β.hom.as.app ⟨op V⟩).toNatTrans.app k
  let T₁k := (T₁.hom.as.app ⟨op V⟩).toNatTrans.app k
  let T₂Mk := (T₂.hom.as.app ⟨op V⟩).toNatTrans.app Mk
  let T₂'k := (T₂'.hom.as.app ⟨op V⟩).toNatTrans.app k
  let T₁₂k := (T₁₂.hom.as.app ⟨op V⟩).toNatTrans.app k
  have hTcomp : T₁k ≫ T₂'k = T₁₂k :=
    congrArg (fun iso => (iso.hom.as.app ⟨op V⟩).toNatTrans.app k) hcompT
  have hβw : (q.app ⟨op V⟩).toFunctor.map βk.fst ≫
        (𝟙 _ ≫ ((f'.app ⟨op V⟩).toFunctor.obj k).iso.hom ≫ 𝟙 _ ≫ T₁k) =
      ((f.app ⟨op V⟩).toFunctor.obj Mk).iso.hom ≫ (c.app ⟨op V⟩).toFunctor.map βk.snd :=
    βk.w
  simp only [Category.id_comp] at hβw
  have hnatT₂ : T₂Mk ≫ (c.app ⟨op V⟩).toFunctor.map βk.snd =
      (c.app ⟨op V⟩).toFunctor.map βk.snd ≫ T₂'k := hnat V k
  change ((q.app ⟨op V⟩).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ βk.fst ≫ 𝟙 _ ≫ 𝟙 _) ≫
      𝟙 _ ≫ (𝟙 _ ≫ ((f'.app ⟨op V⟩).toFunctor.obj k).iso.hom ≫ 𝟙 _ ≫ T₁₂k) ≫ 𝟙 _) =
    (𝟙 _ ≫ (𝟙 _ ≫ ((f.app ⟨op V⟩).toFunctor.obj Mk).iso.hom ≫ 𝟙 _ ≫ T₂Mk) ≫
      𝟙 _ ≫ (c.app ⟨op V⟩).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ βk.snd ≫ 𝟙 _ ≫ 𝟙 _))
  simp only [Category.id_comp, Category.comp_id]
  calc (q.app ⟨op V⟩).toFunctor.map βk.fst ≫
        ((f'.app ⟨op V⟩).toFunctor.obj k).iso.hom ≫ T₁₂k
      = (q.app ⟨op V⟩).toFunctor.map βk.fst ≫
        ((f'.app ⟨op V⟩).toFunctor.obj k).iso.hom ≫ (T₁k ≫ T₂'k) := by rw [← hTcomp]
    _ = ((q.app ⟨op V⟩).toFunctor.map βk.fst ≫
        ((f'.app ⟨op V⟩).toFunctor.obj k).iso.hom ≫ T₁k) ≫ T₂'k := by simp only [Category.assoc]
    _ = (((f.app ⟨op V⟩).toFunctor.obj Mk).iso.hom ≫
        (c.app ⟨op V⟩).toFunctor.map βk.snd) ≫ T₂'k := by rw [hβw]
    _ = ((f.app ⟨op V⟩).toFunctor.obj Mk).iso.hom ≫
        ((c.app ⟨op V⟩).toFunctor.map βk.snd ≫ T₂'k) := by simp only [Category.assoc]
    _ = ((f.app ⟨op V⟩).toFunctor.obj Mk).iso.hom ≫
        (T₂Mk ≫ (c.app ⟨op V⟩).toFunctor.map βk.snd) := by rw [← hnatT₂]
    _ = (((f.app ⟨op V⟩).toFunctor.obj Mk).iso.hom ≫ T₂Mk) ≫
        (c.app ⟨op V⟩).toFunctor.map βk.snd := by simp only [Category.assoc]

/-- Composing a morphism `M : K' ⟶ K` with a twisted lift of `f : K ⟶ X` (by `s₂`), given an
identification of `M ≫ f` with a twisted lift of `f' : K' ⟶ X` (by `s₁`), yields the twisted
lift of `f'` by the pointwise product `s₁ * (s₂ ∘ M)`. -/
theorem twoFiberProduct_comp_lift_twist_iso {S : Scheme.{u}} (G : Grp (Over S))
    [IsCommMonObj G.X]
    {Q B K K' : SchPseudofunctor.{u}}
    (q : Q ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (c : B ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (M : K' ⟶ K)
    (f : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q c)
    (f' : K' ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q c)
    (s₁ : ∀ (V : Scheme.{u}), K'.obj ⟨op V⟩ → (V ⟶ G.X.left))
    (s₁_hom : ∀ (V : Scheme.{u}) {x y : K'.obj ⟨op V⟩}, (x ⟶ y) → s₁ V x = s₁ V y)
    (s₁_pull : ∀ {V' V : Scheme.{u}} (u : V' ⟶ V) (x : K'.obj ⟨op V⟩),
      s₁ V' ((K'.map u.op.toLoc).toFunctor.obj x) = u ≫ s₁ V x)
    (s₁_over : ∀ (V : Scheme.{u}) (x : K'.obj ⟨op V⟩),
      s₁ V x ≫ G.X.hom = SliceExtension.g
        ((((f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c).app ⟨op V⟩).toFunctor.obj x))
    (s₂ : ∀ (V : Scheme.{u}), K.obj ⟨op V⟩ → (V ⟶ G.X.left))
    (s₂_hom : ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩}, (x ⟶ y) → s₂ V x = s₂ V y)
    (s₂_pull : ∀ {V' V : Scheme.{u}} (u : V' ⟶ V) (x : K.obj ⟨op V⟩),
      s₂ V' ((K.map u.op.toLoc).toFunctor.obj x) = u ≫ s₂ V x)
    (s₂_over : ∀ (V : Scheme.{u}) (x : K.obj ⟨op V⟩),
      s₂ V x ≫ G.X.hom = SliceExtension.g
        ((((f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c).app ⟨op V⟩).toFunctor.obj x))
    (s₁₂ : ∀ (V : Scheme.{u}), K'.obj ⟨op V⟩ → (V ⟶ G.X.left))
    (s₁₂_hom : ∀ (V : Scheme.{u}) {x y : K'.obj ⟨op V⟩}, (x ⟶ y) → s₁₂ V x = s₁₂ V y)
    (s₁₂_pull : ∀ {V' V : Scheme.{u}} (u : V' ⟶ V) (x : K'.obj ⟨op V⟩),
      s₁₂ V' ((K'.map u.op.toLoc).toFunctor.obj x) = u ≫ s₁₂ V x)
    (s₁₂_over : ∀ (V : Scheme.{u}) (x : K'.obj ⟨op V⟩),
      s₁₂ V x ≫ G.X.hom = SliceExtension.g
        ((((f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c).app ⟨op V⟩).toFunctor.obj x))
    (s₂M_over : ∀ (V : Scheme.{u}) (x : K'.obj ⟨op V⟩),
      s₂ V ((M.app ⟨op V⟩).toFunctor.obj x) ≫ G.X.hom = SliceExtension.g
        ((((f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c).app ⟨op V⟩).toFunctor.obj x))
    (hmul : ∀ (V : Scheme.{u}) (x : K'.obj ⟨op V⟩),
      (Over.homMk (s₁ V x) (s₁_over V x) *
        Over.homMk (s₂ V ((M.app ⟨op V⟩).toFunctor.obj x)) (s₂M_over V x) :
        Over.mk (SliceExtension.g
          ((((f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c).app ⟨op V⟩).toFunctor.obj x)) ⟶ G.X).left =
        s₁₂ V x)
    (β : M ≫ f ≅
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
        (f' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c)
        (f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c)
        ((α_ f' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c) q) ≪≫
          Bicategory.whiskerLeftIso f' (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
          (α_ f' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) c).symm ≪≫
          sliceQuotientTranslationIso G
            ((f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c)
            s₁ s₁_hom s₁_pull s₁_over)) :
    Nonempty (M ≫ TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
        (f ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c)
        (f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c)
        ((α_ f (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c) q) ≪≫
          Bicategory.whiskerLeftIso f (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
          (α_ f (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) c).symm ≪≫
          sliceQuotientTranslationIso G
            ((f ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c)
            s₂ s₂_hom s₂_pull s₂_over) ≅
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q c
        (f' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c)
        (f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c)
        ((α_ f' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q c) q) ≪≫
          Bicategory.whiskerLeftIso f' (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q c) ≪≫
          (α_ f' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) c).symm ≪≫
          sliceQuotientTranslationIso G
            ((f' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c) ≫ c)
            s₁₂ s₁₂_hom s₁₂_pull s₁₂_over)) := by
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q c
  let T₁ := sliceQuotientTranslationIso G ((f' ≫ snd) ≫ c) s₁ s₁_hom s₁_pull s₁_over
  let T₂ := sliceQuotientTranslationIso G ((f ≫ snd) ≫ c) s₂ s₂_hom s₂_pull s₂_over
  let T₁₂ := sliceQuotientTranslationIso G ((f' ≫ snd) ≫ c) s₁₂ s₁₂_hom s₁₂_pull s₁₂_over
  let s₂M (V : Scheme.{u}) (x : K'.obj ⟨op V⟩) : V ⟶ G.X.left :=
    s₂ V ((M.app ⟨op V⟩).toFunctor.obj x)
  have s₂M_hom : ∀ (V : Scheme.{u}) {x y : K'.obj ⟨op V⟩}, (x ⟶ y) → s₂M V x = s₂M V y :=
    fun V _ _ u => s₂_hom V ((M.app ⟨op V⟩).toFunctor.map u)
  have s₂M_pull : ∀ {V' V : Scheme.{u}} (u : V' ⟶ V) (x : K'.obj ⟨op V⟩),
      s₂M V' ((K'.map u.op.toLoc).toFunctor.obj x) = u ≫ s₂M V x :=
    fun u x => (s₂_hom _ ((M.naturality u.op.toLoc).hom.toNatTrans.app x)).trans
      (s₂_pull u ((M.app ⟨op _⟩).toFunctor.obj x))
  let T₂' := sliceQuotientTranslationIso G ((f' ≫ snd) ≫ c) s₂M s₂M_hom s₂M_pull s₂M_over
  have hcompT : T₁ ≪≫ T₂' = T₁₂ :=
    sliceQuotientTranslationIso_comp G ((f' ≫ snd) ≫ c) s₁ s₂M s₁₂
      s₁_hom s₁_pull s₁_over s₂M_hom s₂M_pull s₂M_over s₁₂_hom s₁₂_pull s₁₂_over hmul
  refine twoFiberProduct_comp_lift_iso q c M f f' T₁ T₂ T₂' T₁₂ hcompT β (fun V k => ?_)
  apply Functor.Fiber.hom_ext
  let Mk := (M.app ⟨op V⟩).toFunctor.obj k
  let βk := (β.hom.as.app ⟨op V⟩).toNatTrans.app k
  change ((T₂.hom.as.app ⟨op V⟩).toNatTrans.app Mk).1 ≫ ((c.app ⟨op V⟩).toFunctor.map βk.snd).1 =
    ((c.app ⟨op V⟩).toFunctor.map βk.snd).1 ≫ ((T₂'.hom.as.app ⟨op V⟩).toNatTrans.app k).1
  rw [sliceQuotientTranslationIso_app_hom, sliceQuotientTranslationIso_app_hom]
  let a : (totalProj H).Fiber V := (((f ≫ snd) ≫ c).app ⟨op V⟩).toFunctor.obj Mk
  let b : (totalProj H).Fiber V := (((f' ≫ snd) ≫ c).app ⟨op V⟩).toFunctor.obj k
  let m : a ⟶ b := (c.app ⟨op V⟩).toFunctor.map βk.snd
  refine torsorTranslationIso_total_nat G m.1 _ _ ?_
  apply Over.OverMorphism.ext
  have := m.2
  have hfac : m.1.base.left = eqToHom a.2 ≫ 𝟙 V ≫ eqToHom b.2.symm :=
    IsHomLift.fac' (totalProj H) (𝟙 V) m.1
  change m.1.base.left ≫ eqToHom b.2 ≫ s₂M V k = eqToHom a.2 ≫ s₂ V Mk
  rw [hfac]
  simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc]
  rfl

/-- An endomorphism `u` of `G ×_S X` with a two-sided inverse `u_inv` preserving the `G`-coordinate
and inverting the `X`-projection up to 2-isomorphism is a fibrewise equivalence. -/
theorem groupSchemeActionProduct_isFiberwiseEquiv_of_inv {S : Scheme.{u}} (G : Over S)
    (X : StackOver S)
    (u u_inv : (groupSchemeActionProduct G X).X.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor)
    (hfst1 : ∀ (V : Scheme.{u}) (w : (groupSchemeActionProduct G X).X.toSchPseudofunctor.obj ⟨op V⟩),
      ((u_inv.app ⟨op V⟩).toFunctor.obj ((u.app ⟨op V⟩).toFunctor.obj w)).fst.down.as = w.fst.down.as)
    (hfst2 : ∀ (V : Scheme.{u}) (w : (groupSchemeActionProduct G X).X.toSchPseudofunctor.obj ⟨op V⟩),
      ((u.app ⟨op V⟩).toFunctor.obj ((u_inv.app ⟨op V⟩).toFunctor.obj w)).fst.down.as = w.fst.down.as)
    (hsnd1 : (u ≫ u_inv) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeOverStack G).toBase X.toBase ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeOverStack G).toBase X.toBase)
    (hsnd2 : (u_inv ≫ u) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeOverStack G).toBase X.toBase ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeOverStack G).toBase X.toBase) :
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := (groupSchemeActionProduct G X).X)
      (Y := (groupSchemeActionProduct G X).X) u := by
  let W := groupSchemeActionProduct G X
  let fstW := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (schemeOverStack G).toBase X.toBase
  let sndW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeOverStack G).toBase X.toBase
  have hfst1' : (u ≫ u_inv) ≫ fstW = (𝟙 W.X.toSchPseudofunctor) ≫ fstW := by
    apply strongTrans_eq_of_pt
    intro V w
    exact hfst1 V w
  have hfst2' : (u_inv ≫ u) ≫ fstW = (𝟙 W.X.toSchPseudofunctor) ≫ fstW := by
    apply strongTrans_eq_of_pt
    intro V w
    exact hfst2 V w
  let iso1 : u ≫ u_inv ≅ 𝟙 W.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.isoMk (schemeOverStack G).toBase X.toBase
      (eqToIso hfst1') (hsnd1 ≪≫ (Bicategory.leftUnitor sndW).symm)
      (by ext V w; exact Discrete.hom_eq)
  let iso2 : u_inv ≫ u ≅ 𝟙 W.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.isoMk (schemeOverStack G).toBase X.toBase
      (eqToIso hfst2') (hsnd2 ≪≫ (Bicategory.leftUnitor sndW).symm)
      (by ext V w; exact Discrete.hom_eq)
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro V
  let F := (u.app ⟨op V⟩).toFunctor
  let F' := (u_inv.app ⟨op V⟩).toFunctor
  let unitIso : 𝟭 _ ≅ F ⋙ F' :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso1 ⟨op V⟩)).symm
  let counitIso : F' ⋙ F ≅ 𝟭 _ :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso2 ⟨op V⟩)
  exact (CategoryTheory.Equivalence.mk F F' unitIso counitIso).isEquivalence_functor

/-- A morphism `(t, z) ↦ (t · g(z)⁻¹, τ(z))` on `G ×_S X` is a fibrewise equivalence whenever `τ`
is a fibrewise equivalence of `X` and `g` is a `G`-valued function on `X` invariant under fibre
morphisms. -/
theorem groupSchemeActionProduct_twist_isFiberwiseEquiv {S : Scheme.{u}} (G : Grp (Over S))
    (X : StackOver S) (τ : StackOver.Hom X X) (heq : τ.left.IsFiberwiseEquiv)
    (g : ∀ (V : Scheme.{u}), X.X.toSchPseudofunctor.obj ⟨op V⟩ → (V ⟶ G.X.left))
    (g_hom : ∀ (V : Scheme.{u}) {x y : X.X.toSchPseudofunctor.obj ⟨op V⟩}, (x ⟶ y) → g V x = g V y)
    (g_over : ∀ (V : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op V⟩), g V x ≫ G.X.hom = X.str x)
    (α : (groupSchemeActionProduct G.X X).X.toSchPseudofunctor ⟶ (schemeOverStack G.X).X.toSchPseudofunctor)
    (hcomp : α ≫ (schemeOverStack G.X).toBase =
      (groupSchemeActionProjectionPseudofunctor G.X X ≫ τ.left) ≫ X.toBase)
    (hα : ∀ (V : Scheme.{u}) (w : (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨op V⟩)
      (ht : w.fst.down.as ≫ G.X.hom = X.str w.snd),
      ((α.app ⟨op V⟩).toFunctor.obj w).down.as =
        (Over.homMk w.fst.down.as ht *
          (Over.homMk (g V w.snd) (g_over V w.snd) : Over.mk (X.str w.snd) ⟶ G.X)⁻¹).left) :
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := (groupSchemeActionProduct G.X X).X)
      (Y := (groupSchemeActionProduct G.X X).X)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeOverStack G.X).toBase X.toBase α
        (groupSchemeActionProjectionPseudofunctor G.X X ≫ τ.left) (eqToIso hcomp)) := by
  let W := groupSchemeActionProduct G.X X
  let p : StackOver.Hom W X := Over.homMk (groupSchemeActionProjectionPseudofunctor G.X X) rfl
  let eL := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeOverStack G.X).toBase X.toBase α
    (groupSchemeActionProjectionPseudofunctor G.X X ≫ τ.left) (eqToIso hcomp)
  have hG_str : ∀ (V : Scheme.{u}) (x : (schemeOverStack G.X).X.toSchPseudofunctor.obj ⟨op V⟩),
      (schemeOverStack G.X).str x = x.down.as ≫ G.X.hom := by
    intro V x
    change (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map G.X.hom).hom.app
      (op V) x.down.as = _
    rw [TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
    rfl
  have hfst_over : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      w.fst.down.as ≫ G.X.hom = X.str w.snd := fun V w =>
    (hG_str V w.fst).symm.trans (hom_eq (yoneda.obj S) w.iso.hom)
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro V
  have hτV : (τ.left.app ⟨op V⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff τ.left).mp heq V
  let D := (eL.app ⟨op V⟩).toFunctor
  have hD_faith : D.Faithful := ⟨fun {w₁ w₂} {f₁ f₂} h => by
    have hsnd : (τ.left.app ⟨op V⟩).toFunctor.map f₁.snd =
        (τ.left.app ⟨op V⟩).toFunctor.map f₂.snd :=
      congrArg CategoricalPullback.Hom.snd h
    exact CategoricalPullback.hom_ext Discrete.hom_eq
      ((τ.left.app ⟨op V⟩).toFunctor.map_injective hsnd)⟩
  have hD_full : D.Full := ⟨fun {w₁ w₂} k => by
    obtain ⟨m, hm⟩ := (τ.left.app ⟨op V⟩).toFunctor.map_surjective k.snd
    have hstr : X.str w₁.snd = X.str w₂.snd :=
      hom_eq (yoneda.obj S) ((X.toBase.app ⟨op V⟩).toFunctor.map m)
    have hgp : g V w₁.snd = g V w₂.snd := g_hom V m
    have htGp : ((α.app ⟨op V⟩).toFunctor.obj w₁).down.as =
        ((α.app ⟨op V⟩).toFunctor.obj w₂).down.as :=
      Discrete.eq_of_hom k.fst
    rw [hα V w₁ (hfst_over V w₁), hα V w₂ (hfst_over V w₂)] at htGp
    have ht_eq : w₁.fst.down.as = w₂.fst.down.as := by
      have hgen : ∀ {s₁ s₂ : V ⟶ S} (hs : s₁ = s₂)
          (a₁ b₁ : Over.mk s₁ ⟶ G.X) (a₂ b₂ : Over.mk s₂ ⟶ G.X),
          b₁.left = b₂.left → (a₁ * b₁⁻¹).left = (a₂ * b₂⁻¹).left → a₁.left = a₂.left := by
        rintro _ _ rfl a₁ b₁ a₂ b₂ hb hab
        have hbe : b₁ = b₂ := Over.OverMorphism.ext hb
        subst hbe
        have habe : a₁ * b₁⁻¹ = a₂ * b₁⁻¹ := Over.OverMorphism.ext hab
        exact congrArg Over.Hom.left (mul_right_cancel habe)
      exact hgen hstr
        (Over.homMk w₁.fst.down.as (hfst_over V w₁)) (Over.homMk (g V w₁.snd) (g_over V w₁.snd))
        (Over.homMk w₂.fst.down.as (hfst_over V w₂)) (Over.homMk (g V w₂.snd) (g_over V w₂.snd))
        hgp htGp
    have hfst : w₁.fst = w₂.fst := ULift.ext (Discrete.ext ht_eq)
    refine ⟨⟨eqToHom hfst, m, Discrete.hom_eq⟩, ?_⟩
    exact CategoricalPullback.hom_ext Discrete.hom_eq hm⟩
  have hD_ess : D.EssSurj := ⟨fun y => by
    let z := (τ.left.app ⟨op V⟩).toFunctor.objPreimage y.snd
    let αz : (τ.left.app ⟨op V⟩).toFunctor.obj z ≅ y.snd :=
      (τ.left.app ⟨op V⟩).toFunctor.objObjPreimageIso y.snd
    have hstr_z : X.str z = X.str y.snd :=
      (τ.str_app V z).symm.trans (hom_eq (yoneda.obj S) ((X.toBase.app ⟨op V⟩).toFunctor.map αz.hom))
    let yFstOver : Over.mk (X.str z) ⟶ G.X :=
      Over.homMk y.fst.down.as ((hfst_over V y).trans hstr_z.symm)
    let gzOver : Over.mk (X.str z) ⟶ G.X := Over.homMk (g V z) (g_over V z)
    let tzOver : Over.mk (X.str z) ⟶ G.X := yFstOver * gzOver
    have hw_iso : ((schemeOverStack G.X).toBase.app ⟨op V⟩).toFunctor.obj ⟨⟨tzOver.left⟩⟩ =
        (X.toBase.app ⟨op V⟩).toFunctor.obj z := by
      apply ULift.ext
      apply Discrete.ext
      exact (hG_str V ⟨⟨tzOver.left⟩⟩).trans (Over.w tzOver)
    let w : W.X.toSchPseudofunctor.obj ⟨op V⟩ := ⟨⟨⟨tzOver.left⟩⟩, z, eqToIso hw_iso⟩
    have hDw_fst : (D.obj w).fst = y.fst := by
      apply ULift.ext
      apply Discrete.ext
      change ((α.app ⟨op V⟩).toFunctor.obj w).down.as = y.fst.down.as
      rw [hα V w (hfst_over V w)]
      have h1 : (Over.homMk tzOver.left (hfst_over V w) : Over.mk (X.str z) ⟶ G.X) = tzOver :=
        Over.OverMorphism.ext rfl
      rw [h1]
      change (yFstOver * gzOver * gzOver⁻¹).left = y.fst.down.as
      rw [mul_inv_cancel_right]
      rfl
    let f : D.obj w ⟶ y := ⟨eqToHom hDw_fst, αz.hom, Discrete.hom_eq⟩
    have := W.X.isGroupoid V
    exact ⟨w, ⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso f)⟩⟩⟩
  exact (show D.IsEquivalence from {})

/-- General product lift for any fibrewise self-equivalence `τ` of a 2-fibre product `X = Q ×_{BG} B`
over the classifying stack `BG` of a commutative affine group scheme `G` over `S`, preserving the
second projection strictly and the first projection up to isomorphism. -/
theorem twoFiberProduct_twist_product_lift {S : Scheme.{u}} (G : Grp (Over S))
    [IsCommMonObj G.X] [IsAffineHom G.X.hom]
    {Q B : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver G.X (Over.mk (𝟙 S))))
    (c : StackOver.Hom B (quotientStackOver G.X (Over.mk (𝟙 S))))
    (τ : StackOver.Hom (StackOver.twoFibreProduct q c) (StackOver.twoFibreProduct q c))
    (hb : τ.left.vcomp (StackOver.twoFibreProductSnd q c).left =
      (StackOver.twoFibreProductSnd q c).left)
    (hq : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct q c).X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
        (τ.left.vcomp (StackOver.twoFibreProductFst q c).left)
        (StackOver.twoFibreProductFst q c).left))
    (heq : τ.left.IsFiberwiseEquiv) :
    let X := StackOver.twoFibreProduct q c
    let W := groupSchemeActionProduct G.X X
    let p : StackOver.Hom W X := Over.homMk (groupSchemeActionProjectionPseudofunctor G.X X) rfl
    ∃ (A : StackOver.Hom W X) (u e : StackOver.Hom W W),
      u.left.IsFiberwiseEquiv ∧ e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (u.left.vcomp A.left) p.left) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e.left.vcomp p.left) (p.left.vcomp τ.left)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e.left.vcomp A.left) A.left) := by
  intro X W p
  let BG := quotientStackOver G.X (Over.mk (𝟙 S))
  let fst := StackOver.twoFibreProductFst q c
  let snd := StackOver.twoFibreProductSnd q c
  let qL : Q.X.toSchPseudofunctor ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))) := q.left
  let cL : B.X.toSchPseudofunctor ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))) := c.left
  let fstL : TauCeti.Stack.twoFiberProduct.{u + 1, u} qL cL ⟶ Q.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qL cL
  let sndL : TauCeti.Stack.twoFiberProduct.{u + 1, u} qL cL ⟶ B.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qL cL
  let τL : TauCeti.Stack.twoFiberProduct.{u + 1, u} qL cL ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qL cL := τ.left
  let pL : W.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} qL cL := p.left
  have hG_str : ∀ (V : Scheme.{u}) (x : (schemeOverStack G.X).X.toSchPseudofunctor.obj ⟨op V⟩),
      (schemeOverStack G.X).str x = x.down.as ≫ G.X.hom := by
    intro V x
    change (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map G.X.hom).hom.app
      (op V) x.down.as = _
    rw [TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
    rfl
  -- Step 1: express τ as a gluing twist of X by a natural G-valued function g on X
  obtain ⟨iq⟩ := hq
  obtain ⟨γ_aut, ⟨iτ⟩⟩ :=
    iso_twoFiberProduct_twist qL cL τL iq (eqToIso hb)
  obtain ⟨g, g_hom, g_pull, g_over, hγ_eq⟩ :=
    exists_sliceQuotientTranslationIso_of_aut G (sndL ≫ cL) γ_aut
  have hBg_X : ∀ (V : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op V⟩),
      SliceExtension.g (((sndL ≫ cL).app ⟨op V⟩).toFunctor.obj x) = X.str x := by
    intro V x
    have h1 : SliceExtension.g (((sndL ≫ cL).app ⟨op V⟩).toFunctor.obj x) =
        BG.str (((sndL ≫ cL).app ⟨op V⟩).toFunctor.obj x) := rfl
    rw [h1]
    exact (c.str_app V ((snd.left.app ⟨op V⟩).toFunctor.obj x)).trans (snd.str_app V x)
  have hBg_W : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w) = W.str w :=
    fun V w => (hBg_X V ((pL.app ⟨op V⟩).toFunctor.obj w)).trans (p.str_app V w)
  have g_overX : ∀ (V : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op V⟩),
      g V x ≫ G.X.hom = X.str x :=
    fun V x => (g_over V x).trans (hBg_X V x)
  -- Step 2: natural G-valued functions on W: t, t⁻¹, gp = g ∘ p, and t * gp⁻¹
  let t (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩) : V ⟶ G.X.left := w.fst.down.as
  have t_hom : ∀ (V : Scheme.{u}) {w₁ w₂ : W.X.toSchPseudofunctor.obj ⟨op V⟩},
      (w₁ ⟶ w₂) → t V w₁ = t V w₂ :=
    fun _ _ _ h => groupSchemeActionProduct_fst_eq_of_hom h
  have t_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      t V' ((W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) = f ≫ t V w :=
    fun f w => groupSchemeActionProduct_map_fst f.op w
  have t_over : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      t V w ≫ G.X.hom = W.str w := fun V w =>
    ((hG_str V w.fst).symm.trans (hom_eq (yoneda.obj S) w.iso.hom)).trans (p.str_app V w)
  have t_overBg : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      t V w ≫ G.X.hom = SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w) :=
    fun V w => (t_over V w).trans (hBg_W V w).symm
  let tOver (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩) : Over.mk (W.str w) ⟶ G.X :=
    Over.homMk (t V w) (t_over V w)
  let tInv (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩) : V ⟶ G.X.left :=
    (tOver V w)⁻¹.left
  have tInv_over : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      tInv V w ≫ G.X.hom = W.str w := fun V w => Over.w (tOver V w)⁻¹
  have tInv_overBg : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      tInv V w ≫ G.X.hom = SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w) :=
    fun V w => (tInv_over V w).trans (hBg_W V w).symm
  have hW_str_hom : ∀ (V : Scheme.{u}) {w₁ w₂ : W.X.toSchPseudofunctor.obj ⟨op V⟩},
      (w₁ ⟶ w₂) → W.str w₁ = W.str w₂ :=
    fun V _ _ h => hom_eq (yoneda.obj S) ((W.toBase.app ⟨op V⟩).toFunctor.map h)
  have hW_str_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      W.str ((W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) = f ≫ W.str w :=
    fun f w => hom_eq (yoneda.obj S) ((W.toBase.naturality f.op.toLoc).hom.toNatTrans.app w)
  have hInv_eq : ∀ {V : Scheme.{u}} {s₁ s₂ : V ⟶ S} (hs : s₁ = s₂)
      (a₁ : Over.mk s₁ ⟶ G.X) (a₂ : Over.mk s₂ ⟶ G.X), a₁.left = a₂.left → (a₁⁻¹).left = (a₂⁻¹).left := by
    rintro V s₁ s₂ rfl a₁ a₂ h; rw [Over.OverMorphism.ext h]
  have hMul_eq : ∀ {V : Scheme.{u}} {s₁ s₂ : V ⟶ S} (hs : s₁ = s₂)
      (a₁ b₁ : Over.mk s₁ ⟶ G.X) (a₂ b₂ : Over.mk s₂ ⟶ G.X),
      a₁.left = a₂.left → b₁.left = b₂.left → (a₁ * b₁).left = (a₂ * b₂).left := by
    rintro V s₁ s₂ rfl a₁ b₁ a₂ b₂ ha hb; rw [Over.OverMorphism.ext ha, Over.OverMorphism.ext hb]
  have tInv_hom : ∀ (V : Scheme.{u}) {w₁ w₂ : W.X.toSchPseudofunctor.obj ⟨op V⟩},
      (w₁ ⟶ w₂) → tInv V w₁ = tInv V w₂ :=
    fun V _ _ h => hInv_eq (hW_str_hom V h) (tOver V _) (tOver V _) (t_hom V h)
  have tInv_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      tInv V' ((W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) = f ≫ tInv V w := by
    intro V' V f w
    let w' := (W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w
    let φ : Over.mk (W.str w') ⟶ Over.mk (W.str w) := Over.homMk f (hW_str_pull f w).symm
    have hcomp : tOver V' w' = φ ≫ tOver V w := Over.OverMorphism.ext (t_pull f w)
    change (tOver V' w')⁻¹.left = f ≫ (tOver V w)⁻¹.left
    rw [hcomp, ← GrpObj.comp_inv]; rfl
  let gp (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩) : V ⟶ G.X.left :=
    g V ((pL.app ⟨op V⟩).toFunctor.obj w)
  have gp_hom : ∀ (V : Scheme.{u}) {w₁ w₂ : W.X.toSchPseudofunctor.obj ⟨op V⟩},
      (w₁ ⟶ w₂) → gp V w₁ = gp V w₂ :=
    fun V _ _ h => g_hom V ((pL.app ⟨op V⟩).toFunctor.map h)
  have gp_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      gp V' ((W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) = f ≫ gp V w :=
    fun f w => (g_hom _ ((pL.naturality f.op.toLoc).hom.toNatTrans.app w)).trans
      (g_pull f ((pL.app ⟨op _⟩).toFunctor.obj w))
  have gp_overBg : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      gp V w ≫ G.X.hom = SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w) :=
    fun V w => g_over V ((pL.app ⟨op V⟩).toFunctor.obj w)
  have gp_over : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      gp V w ≫ G.X.hom = W.str w := fun V w => (gp_overBg V w).trans (hBg_W V w)
  let gpOver (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩) : Over.mk (W.str w) ⟶ G.X :=
    Over.homMk (gp V w) (gp_over V w)
  let tGpInv (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩) : V ⟶ G.X.left :=
    (tOver V w * (gpOver V w)⁻¹).left
  have tGpInv_over : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      tGpInv V w ≫ G.X.hom = W.str w := fun V w => Over.w (tOver V w * (gpOver V w)⁻¹)
  have tGpInv_hom : ∀ (V : Scheme.{u}) {w₁ w₂ : W.X.toSchPseudofunctor.obj ⟨op V⟩},
      (w₁ ⟶ w₂) → tGpInv V w₁ = tGpInv V w₂ :=
    fun V _ _ h => hMul_eq (hW_str_hom V h) (tOver V _) (gpOver V _)⁻¹ (tOver V _) (gpOver V _)⁻¹
      (t_hom V h) (hInv_eq (hW_str_hom V h) (gpOver V _) (gpOver V _) (gp_hom V h))
  have tGpInv_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      tGpInv V' ((W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) = f ≫ tGpInv V w := by
    intro V' V f w
    let w' := (W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w
    let φ : Over.mk (W.str w') ⟶ Over.mk (W.str w) := Over.homMk f (hW_str_pull f w).symm
    have ht' : tOver V' w' = φ ≫ tOver V w := Over.OverMorphism.ext (t_pull f w)
    have hgp' : gpOver V' w' = φ ≫ gpOver V w := Over.OverMorphism.ext (gp_pull f w)
    change (tOver V' w' * (gpOver V' w')⁻¹).left = f ≫ (tOver V w * (gpOver V w)⁻¹).left
    rw [ht', hgp', ← GrpObj.comp_inv, ← MonObj.comp_mul]; rfl
  -- Step 3: construct A, A_inv : W ⟶ X as twists of p by t and t⁻¹
  let twistL (s : ∀ (V : Scheme.{u}), W.X.toSchPseudofunctor.obj ⟨op V⟩ → (V ⟶ G.X.left))
      (s_hom : ∀ (V : Scheme.{u}) {w₁ w₂ : W.X.toSchPseudofunctor.obj ⟨op V⟩}, (w₁ ⟶ w₂) → s V w₁ = s V w₂)
      (s_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
        s V' ((W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) = f ≫ s V w)
      (s_overBg : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
        s V w ≫ G.X.hom = SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w)) :
      W.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} qL cL :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} qL cL
      (pL ≫ fstL) (pL ≫ sndL)
      ((α_ pL fstL qL) ≪≫
        Bicategory.whiskerLeftIso pL (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qL cL) ≪≫
        (α_ pL sndL cL).symm ≪≫
        sliceQuotientTranslationIso G ((pL ≫ sndL) ≫ cL) s s_hom s_pull s_overBg)
  let mkTwistHom (s s_hom s_pull s_overBg) : StackOver.Hom W X :=
    StackOver.Hom.mk' (twistL s s_hom s_pull s_overBg) (fun V w => by
      have h1 : X.str (((twistL s s_hom s_pull s_overBg).app ⟨op V⟩).toFunctor.obj w) =
          Q.str ((fst.left.app ⟨op V⟩).toFunctor.obj (((twistL s s_hom s_pull s_overBg).app ⟨op V⟩).toFunctor.obj w)) :=
        (fst.str_app V _).symm
      rw [h1]
      exact (fst.str_app V ((pL.app ⟨op V⟩).toFunctor.obj w)).trans (p.str_app V w))
  let A : StackOver.Hom W X := mkTwistHom t t_hom t_pull t_overBg
  let A_inv : StackOver.Hom W X := mkTwistHom tInv tInv_hom tInv_pull tInv_overBg
  -- Step 4: construct u, u_inv, e : W ⟶ W
  let α_t : W.X.toSchPseudofunctor ⟶ (schemeOverStack G.X).X.toSchPseudofunctor :=
    strongTransToOfPresheaf.{u + 1} (P := (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj G.X.left).obj)
      (fun a w => t a.as.unop w) (fun a _ _ f => t_hom a.as.unop f) (fun f w => t_pull f.as.unop w)
  let α_e : W.X.toSchPseudofunctor ⟶ (schemeOverStack G.X).X.toSchPseudofunctor :=
    strongTransToOfPresheaf.{u + 1} (P := (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj G.X.left).obj)
      (fun a w => tGpInv a.as.unop w) (fun a _ _ f => tGpInv_hom a.as.unop f) (fun f w => tGpInv_pull f.as.unop w)
  have hcomp_u : α_t ≫ (schemeOverStack G.X).toBase = A_inv.left ≫ X.toBase := by
    apply strongTrans_eq_of_pt; intro V w
    exact ((hG_str V _).trans (congrArg (· ≫ G.X.hom) (strongTransToOfPresheaf_obj _ _ _ ⟨op V⟩ w))).trans
      ((t_over V w).trans (A_inv.str_app V w).symm)
  have hcomp_uinv : α_t ≫ (schemeOverStack G.X).toBase = A.left ≫ X.toBase := by
    apply strongTrans_eq_of_pt; intro V w
    exact ((hG_str V _).trans (congrArg (· ≫ G.X.hom) (strongTransToOfPresheaf_obj _ _ _ ⟨op V⟩ w))).trans
      ((t_over V w).trans (A.str_app V w).symm)
  let pτL : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    groupSchemeActionProjectionPseudofunctor G.X X ≫ τ.left
  have hpτ_str : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      X.str ((pτL.app ⟨op V⟩).toFunctor.obj w) = W.str w :=
    fun V w => (τ.str_app V ((p.left.app ⟨op V⟩).toFunctor.obj w)).trans (p.str_app V w)
  have hcomp_e : α_e ≫ (schemeOverStack G.X).toBase = pτL ≫ X.toBase := by
    apply strongTrans_eq_of_pt; intro V w
    exact ((hG_str V _).trans (congrArg (· ≫ G.X.hom) (strongTransToOfPresheaf_obj _ _ _ ⟨op V⟩ w))).trans
      ((tGpInv_over V w).trans (hpτ_str V w).symm)
  let uL : W.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeOverStack G.X).toBase X.toBase α_t A_inv.left (eqToIso hcomp_u)
  let uInvL : W.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeOverStack G.X).toBase X.toBase α_t A.left (eqToIso hcomp_uinv)
  let eL : W.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeOverStack G.X).toBase X.toBase α_e pτL (eqToIso hcomp_e)
  let u : StackOver.Hom W W :=
    StackOver.Hom.mk' uL (fun V w => (p.str_app V _).symm.trans (A_inv.str_app V w))
  let u_inv : StackOver.Hom W W :=
    StackOver.Hom.mk' uInvL (fun V w => (p.str_app V _).symm.trans (A.str_app V w))
  let e : StackOver.Hom W W :=
    StackOver.Hom.mk' eL (fun V w => (p.str_app V _).symm.trans (hpτ_str V w))
  have hu_snd : uL ≫ pL = A_inv.left := twoFiberProductLift_snd _ _ _ _ _
  have huinv_snd : uInvL ≫ pL = A.left := twoFiberProductLift_snd _ _ _ _ _
  have he_snd : eL ≫ pL = pτL := twoFiberProductLift_snd _ _ _ _ _
  have hu_fst : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      t V ((uL.app ⟨op V⟩).toFunctor.obj w) = t V w :=
    fun V w => strongTransToOfPresheaf_obj _ _ _ ⟨op V⟩ w
  have huinv_fst : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      t V ((uInvL.app ⟨op V⟩).toFunctor.obj w) = t V w :=
    fun V w => strongTransToOfPresheaf_obj _ _ _ ⟨op V⟩ w
  have he_fst : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      t V ((eL.app ⟨op V⟩).toFunctor.obj w) = tGpInv V w :=
    fun V w => strongTransToOfPresheaf_obj _ _ _ ⟨op V⟩ w
  -- Helper for constant 1 function on W
  let oneW (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩) : V ⟶ G.X.left :=
    (1 : Over.mk (SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w)) ⟶ G.X).left
  have oneW_overBg : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      oneW V w ≫ G.X.hom = SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w) :=
    fun V w => Over.w (1 : Over.mk _ ⟶ G.X)
  have oneW_hom : ∀ (V : Scheme.{u}) {w₁ w₂ : W.X.toSchPseudofunctor.obj ⟨op V⟩},
      (w₁ ⟶ w₂) → oneW V w₁ = oneW V w₂ := by
    intro V w₁ w₂ h
    have hs : SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w₁) =
        SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w₂) :=
      (hBg_W V w₁).trans ((hW_str_hom V h).trans (hBg_W V w₂).symm)
    have hgen : ∀ {s₁ s₂ : V ⟶ S}, s₁ = s₂ →
        (1 : Over.mk s₁ ⟶ G.X).left = (1 : Over.mk s₂ ⟶ G.X).left := by rintro _ _ rfl; rfl
    exact hgen hs
  have oneW_pull : ∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
      oneW V' ((W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) = f ≫ oneW V w := by
    intro V' V f w
    let w' := (W.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w
    have hs : SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V'⟩).toFunctor.obj w') =
        f ≫ SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w) :=
      (hBg_W V' w').trans ((hW_str_pull f w).trans (congrArg (f ≫ ·) (hBg_W V w).symm))
    let φ : Over.mk (SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V'⟩).toFunctor.obj w')) ⟶
        Over.mk (SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w)) :=
      Over.homMk f hs.symm
    change (1 : Over.mk _ ⟶ G.X).left = (φ ≫ (1 : Over.mk _ ⟶ G.X)).left
    rw [MonObj.comp_one]
  -- Step 5: u ≫ A ≅ p and u_inv ≫ A_inv ≅ p
  obtain ⟨ione_p⟩ := twoFiberProduct_lift_twist_one_iso G qL cL pL oneW oneW_hom oneW_pull oneW_overBg
    (fun _ _ => rfl)
  obtain ⟨iuA_one⟩ : Nonempty (uL ≫ A.left ≅ twistL oneW oneW_hom oneW_pull oneW_overBg) := by
    have ht_u_overBg : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
        t V ((uL.app ⟨op V⟩).toFunctor.obj w) ≫ G.X.hom =
          SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w) :=
      fun V w => (congrArg (· ≫ G.X.hom) (hu_fst V w)).trans (t_overBg V w)
    refine twoFiberProduct_comp_lift_twist_iso G qL cL uL pL pL
      tInv tInv_hom tInv_pull tInv_overBg
      t t_hom t_pull t_overBg
      oneW oneW_hom oneW_pull oneW_overBg
      ht_u_overBg (fun V w => ?_) (eqToIso hu_snd)
    have h1 : (Over.homMk (tInv V w) (tInv_overBg V w) *
        Over.homMk (t V ((uL.app ⟨op V⟩).toFunctor.obj w)) (ht_u_overBg V w) :
        Over.mk (SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w)) ⟶ G.X).left =
        ((tOver V w)⁻¹ * tOver V w).left :=
      hMul_eq (hBg_W V w)
        (Over.homMk (tInv V w) (tInv_overBg V w))
        (Over.homMk (t V ((uL.app ⟨op V⟩).toFunctor.obj w)) (ht_u_overBg V w))
        (tOver V w)⁻¹ (tOver V w) rfl (hu_fst V w)
    rw [h1, inv_mul_cancel]
    have hgen : ∀ {s₁ s₂ : V ⟶ S}, s₁ = s₂ →
        (1 : Over.mk s₁ ⟶ G.X).left = (1 : Over.mk s₂ ⟶ G.X).left := by rintro _ _ rfl; rfl
    exact hgen (hBg_W V w).symm
  let iuA : uL ≫ A.left ≅ pL := iuA_one ≪≫ ione_p
  obtain ⟨iuinvAinv_one⟩ : Nonempty (uInvL ≫ A_inv.left ≅ twistL oneW oneW_hom oneW_pull oneW_overBg) := by
    have htInv_uinv : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
        tInv V ((uInvL.app ⟨op V⟩).toFunctor.obj w) = tInv V w :=
      fun V w => hInv_eq (u_inv.str_app V w) (tOver V _) (tOver V w) (huinv_fst V w)
    have htInv_uinv_overBg : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
        tInv V ((uInvL.app ⟨op V⟩).toFunctor.obj w) ≫ G.X.hom =
          SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w) :=
      fun V w => (congrArg (· ≫ G.X.hom) (htInv_uinv V w)).trans (tInv_overBg V w)
    refine twoFiberProduct_comp_lift_twist_iso G qL cL uInvL pL pL
      t t_hom t_pull t_overBg
      tInv tInv_hom tInv_pull tInv_overBg
      oneW oneW_hom oneW_pull oneW_overBg
      htInv_uinv_overBg (fun V w => ?_) (eqToIso huinv_snd)
    have h1 : (Over.homMk (t V w) (t_overBg V w) *
        Over.homMk (tInv V ((uInvL.app ⟨op V⟩).toFunctor.obj w)) (htInv_uinv_overBg V w) :
        Over.mk (SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w)) ⟶ G.X).left =
        (tOver V w * (tOver V w)⁻¹).left :=
      hMul_eq (hBg_W V w)
        (Over.homMk (t V w) (t_overBg V w))
        (Over.homMk (tInv V ((uInvL.app ⟨op V⟩).toFunctor.obj w)) (htInv_uinv_overBg V w))
        (tOver V w) (tOver V w)⁻¹ rfl (htInv_uinv V w)
    rw [h1, mul_inv_cancel]
    have hgen : ∀ {s₁ s₂ : V ⟶ S}, s₁ = s₂ →
        (1 : Over.mk s₁ ⟶ G.X).left = (1 : Over.mk s₂ ⟶ G.X).left := by rintro _ _ rfl; rfl
    exact hgen (hBg_W V w).symm
  let iuinvAinv : uInvL ≫ A_inv.left ≅ pL := iuinvAinv_one ≪≫ ione_p
  -- Step 6: u is a fibrewise equivalence
  have hu_equiv : u.left.IsFiberwiseEquiv :=
    groupSchemeActionProduct_isFiberwiseEquiv_of_inv G.X X uL uInvL
      (fun V w => (huinv_fst V _).trans (hu_fst V w))
      (fun V w => (hu_fst V _).trans (huinv_fst V w))
      ((α_ uL uInvL pL) ≪≫ Bicategory.whiskerLeftIso uL (eqToIso huinv_snd) ≪≫ iuA)
      ((α_ uInvL uL pL) ≪≫ Bicategory.whiskerLeftIso uInvL (eqToIso hu_snd) ≪≫ iuinvAinv)
  -- Step 7: e ≫ p ≅ p ≫ τ and p ≫ τ ≅ twistL gp
  let iep : eL ≫ pL ≅ pL ≫ τL := eqToIso he_snd
  obtain ⟨i_pτ_gp⟩ : Nonempty (pL ≫ τL ≅ twistL gp gp_hom gp_pull gp_overBg) := by
    let T_g := sliceQuotientTranslationIso G (sndL ≫ cL) g g_hom g_pull g_over
    let T_gp := sliceQuotientTranslationIso G ((pL ≫ sndL) ≫ cL) gp gp_hom gp_pull gp_overBg
    obtain ⟨h1⟩ := twoFiberProduct_precomp_lift_iso qL cL pL γ_aut T_gp (fun V w => by
      let pw := (pL.app ⟨op V⟩).toFunctor.obj w
      rw [hγ_eq]
      apply Functor.Fiber.hom_ext
      change ((T_g.hom.as.app ⟨op V⟩).toNatTrans.app pw).1 =
        ((T_gp.hom.as.app ⟨op V⟩).toNatTrans.app w).1
      rw [sliceQuotientTranslationIso_app_hom, sliceQuotientTranslationIso_app_hom]
      rfl)
    exact ⟨Bicategory.whiskerLeftIso pL iτ ≪≫ h1⟩
  -- Step 8: e ≫ A ≅ A
  have heA : Nonempty (eL ≫ A.left ≅ A.left) := by
    have ht_e_overBg : ∀ (V : Scheme.{u}) (w : W.X.toSchPseudofunctor.obj ⟨op V⟩),
        t V ((eL.app ⟨op V⟩).toFunctor.obj w) ≫ G.X.hom =
          SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w) :=
      fun V w => (congrArg (· ≫ G.X.hom) (he_fst V w)).trans ((tGpInv_over V w).trans (hBg_W V w).symm)
    refine twoFiberProduct_comp_lift_twist_iso G qL cL eL pL pL
      gp gp_hom gp_pull gp_overBg
      t t_hom t_pull t_overBg
      t t_hom t_pull t_overBg
      ht_e_overBg (fun V w => ?_) (iep ≪≫ i_pτ_gp)
    have h1 : (Over.homMk (gp V w) (gp_overBg V w) *
        Over.homMk (t V ((eL.app ⟨op V⟩).toFunctor.obj w)) (ht_e_overBg V w) :
        Over.mk (SliceExtension.g ((((pL ≫ sndL) ≫ cL).app ⟨op V⟩).toFunctor.obj w)) ⟶ G.X).left =
        (gpOver V w * (tOver V w * (gpOver V w)⁻¹)).left :=
      hMul_eq (hBg_W V w)
        (Over.homMk (gp V w) (gp_overBg V w))
        (Over.homMk (t V ((eL.app ⟨op V⟩).toFunctor.obj w)) (ht_e_overBg V w))
        (gpOver V w) (tOver V w * (gpOver V w)⁻¹) rfl (he_fst V w)
    rw [h1, mul_comm (tOver V w) (gpOver V w)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
    rfl
  -- Step 9: e is a fibrewise equivalence
  have he_equiv : e.left.IsFiberwiseEquiv :=
    groupSchemeActionProduct_twist_isFiberwiseEquiv G X τ heq g g_hom g_overX α_e hcomp_e
      (fun V w ht => by
        refine (strongTransToOfPresheaf_obj _ _ _ ⟨op V⟩ w).trans ?_
        exact hMul_eq (p.str_app V w).symm (tOver V w) (gpOver V w)⁻¹
          (Over.homMk w.fst.down.as ht) (Over.homMk (g V w.snd) (g_overX V w.snd))⁻¹
          rfl (hInv_eq (p.str_app V w).symm (gpOver V w) (Over.homMk (g V w.snd) (g_overX V w.snd)) rfl))
  exact ⟨A, u, e, hu_equiv, he_equiv, ⟨iuA⟩, ⟨iep⟩, heA⟩

end HodgeAtoms.Stack
