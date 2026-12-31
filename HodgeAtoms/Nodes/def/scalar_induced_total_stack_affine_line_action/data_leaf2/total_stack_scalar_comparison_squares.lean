module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionOnArrow
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionPreservesZero
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionOnArrow_map_inclusion
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionPreservesZero.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

set_option quotPrecheck false

set_option hygiene false in
local notation "D(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "F₀(" c ")" => (F.toStrongTrans.app ⟨op c⟩).toFunctor
local notation "γ(" L ")" => nativeScalarAction L
local notation "z(" L ")" => scalarZeroSection L


variable (K : PicardStackScalarCompatibility LP LQ F)

set_option hygiene false in
local notation "D₂(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X)
    (TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P) ≫ totalStackProj P)

set_option hygiene false in
local notation "point(" P ", " s ", " e ")" =>
  (CategoricalPullback.mk (Discrete.mk (s), (e).base) (e) (Iso.refl _) : (D(P)).obj _)

set_option hygiene false in
local notation "pairPoint(" P ", " s ", " t ", " e ")" =>
  (CategoricalPullback.mk (Discrete.mk (s), (e).base) (point(P, t, e)) (Iso.refl _) : (D₂(P)).obj _)

local notation "at(" f ", " T ")" => ((f).app (T)).toFunctor
local notation "component(" i ", " T ", " a ")" => ((i).hom.as.app (T)).toNatTrans.app (a)
local notation "act(" L ", " T ", " s ", " e ")" => at(γ(L), T).obj (point(_, s, e))


@[blueprint "total_stack_scalar_comparison_vertical_equivariance"]
theorem totalStackScalarComparison_vertical_equivariance :
    ∀ (T : LocallyDiscrete Cᵒᵖ) (a : (D(P)).obj T),
      (component(totalStackEquivariance LP LQ F K, T, a)).base = 𝟙 a.snd.base := by
  intro T a
  rfl

@[blueprint "total_stack_scalar_comparison_vertical_zero"]
theorem totalStackScalarComparison_vertical_zero :
    ∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
      (component((totalStackZeroComparison LP LQ F K).val, T, x)).base = 𝟙 x := by
  intro T x
  rfl

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- For a scalar-compatible morphism of structure-sheaf-linear Picard stacks, applying
the induced total-stack functor to the source scalar-one comparison at `e`, then the
equivariance comparison at `(1, e)`, gives the target scalar-one comparison at `F(e)`. -/
@[blueprint "total_stack_scalar_comparison_one"]
theorem totalStackScalarComparison_one :
    ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
      at(Fₑ, T).map (component(nativeScalarOne LP, T, e)) ≫
          component(totalStackEquivariance LP LQ F K, T, point(P, 1, e)) =
        component(nativeScalarOne LQ, T, at(Fₑ, T).obj e) := by
  intro T e
  obtain ⟨x, p⟩ := e
  let c := (ι X T.as.unop).obj x
  let iP := ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x
  let iQ := ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x
  let α := Pseudofunctor.whiskerLeft
    (Functor.toPseudofunctor (Functor.op (ι X T.as.unop))) F.toStrongTrans
  have hOne : F₀(c).map ((LP.scalarOne c).inv.app p) ≫ (K.scalarIso c 1).hom.app p =
      (LQ.scalarOne c).inv.app (F₀(c).obj p) := by
    apply (cancel_mono ((LQ.scalarOne c).hom.app (F₀(c).obj p))).mp
    rw [Category.assoc, K.one c p, ← Functor.map_comp]
    simp
  have hMap : at(Fₑ, T).map (iP.map ((LP.scalarOne c).inv.app p)) =
      iQ.map (F₀(c).map ((LP.scalarOne c).inv.app p)) :=
    cgMap_ι_map α ((LP.scalarOne c).inv.app p)
  have h := (congrArg (fun k => k ≫ iQ.map ((K.scalarIso c 1).hom.app p)) hMap).trans
    ((iQ.map_comp _ _).symm.trans (congrArg (fun k => iQ.map k) hOne))
  exact h

/-- For a scalar-compatible morphism of structure-sheaf-linear Picard stacks, applying
the induced total-stack functor to the source scalar-zero comparison at `e`, then the
zero-section comparison at the base of `e`, equals applying the equivariance comparison
at `(0, e)`, then the target scalar-zero comparison at `F(e)`. -/
@[blueprint "total_stack_scalar_comparison_zero"]
theorem totalStackScalarComparison_zero :
    ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
      at(Fₑ, T).map (component(nativeScalarZero LP, T, e)) ≫
          component((totalStackZeroComparison LP LQ F K).val, T, e.base) =
        component(totalStackEquivariance LP LQ F K, T, point(P, 0, e)) ≫
          component(nativeScalarZero LQ, T, at(Fₑ, T).obj e) := by
  intro T e
  obtain ⟨x, p⟩ := e
  let c := (ι X T.as.unop).obj x
  let _ := LP.monoidal c
  let _ := LQ.monoidal c
  let _ := LP.symmetric c
  let _ := LQ.symmetric c
  let _ := F.braided ⟨op c⟩
  let iP := ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x
  let iQ := ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x
  let α := Pseudofunctor.whiskerLeft
    (Functor.toPseudofunctor (Functor.op (ι X T.as.unop))) F.toStrongTrans
  have hMap : at(Fₑ, T).map (iP.map ((LP.scalarZero c).hom.app p)) =
      iQ.map (F₀(c).map ((LP.scalarZero c).hom.app p)) :=
    cgMap_ι_map α ((LP.scalarZero c).hom.app p)
  have hZero := congrArg (fun k => iQ.map k) (K.zero c p).symm
  simp only [Functor.map_comp] at hZero
  exact (congrArg (fun k => k ≫ iQ.map (Functor.OplaxMonoidal.η F₀(c))) hMap).trans hZero

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_scalar_comparison_mul"]
theorem totalStackScalarComparison_mul :
    ∀ (T : LocallyDiscrete Cᵒᵖ) (s t : R.obj T.as) (e : (totalStack P).obj T),
      component(totalStackEquivariance LP LQ F K, T, point(P, s * t, e)) ≫
          component(nativeScalarMul LQ, T,
            pairPoint(Q, s, t, at(Fₑ, T).obj e)) =
        at(Fₑ, T).map (component(nativeScalarMul LP, T,
            pairPoint(P, s, t, e))) ≫
          component(totalStackEquivariance LP LQ F K,
            T, point(P, s, act(LP, T, t, e))) ≫
          scalarActionOnArrow LQ T s
            (component(totalStackEquivariance LP LQ F K, T, point(P, t, e))) := by
  intro T s t e
  obtain ⟨x, p⟩ := e
  have h1 : component(totalStackEquivariance LP LQ F K, T,
      point(P, s * t, (⟨x, p⟩ : (totalStack P).obj T))) =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) (s * t)).hom.app p) := rfl
  have h2 : component(nativeScalarMul LQ, T,
      pairPoint(Q, s, t, at(Fₑ, T).obj (⟨x, p⟩ : (totalStack P).obj T))) =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((LQ.scalarMul ((ι X T.as.unop).obj x) s t).hom.app
          (F₀((ι X T.as.unop).obj x).obj p)) := rfl
  have h3 : component(nativeScalarMul LP, T,
      pairPoint(P, s, t, (⟨x, p⟩ : (totalStack P).obj T))) =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map
        ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p) := rfl
  have h4 : component(totalStackEquivariance LP LQ F K, T,
      point(P, s, act(LP, T, t, (⟨x, p⟩ : (totalStack P).obj T)))) =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
          ((LP.scalar ((ι X T.as.unop).obj x) t).obj p)) := rfl
  have h5 : component(totalStackEquivariance LP LQ F K, T,
      point(P, t, (⟨x, p⟩ : (totalStack P).obj T))) =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p) := rfl
  rw [h1, h2, h3, h4, h5]
  have hAgen : ∀ {p q : P.obj ⟨op ((ι X T.as.unop).obj x)⟩} (φ : p ⟶ q),
      at(Fₑ, T).map ((ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map φ) =
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
          (F₀((ι X T.as.unop).obj x).map φ) := by
    intro p q φ
    exact cgMap_ι_map (Pseudofunctor.whiskerLeft
      (Functor.toPseudofunctor (Functor.op (ι X T.as.unop)))
      F.toStrongTrans) φ
  have hA := hAgen ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p)
  have hS := scalarActionOnArrow_map_inclusion LQ T s x
    ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p)
  have hI1 : (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) (s * t)).hom.app p) ≫
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((LQ.scalarMul ((ι X T.as.unop).obj x) s t).hom.app
          (F₀((ι X T.as.unop).obj x).obj p)) =
    (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) (s * t)).hom.app p ≫
          (LQ.scalarMul ((ι X T.as.unop).obj x) s t).hom.app
          (F₀((ι X T.as.unop).obj x).obj p)) :=
    ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map_comp _ _).symm
  have hI2 : (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) (s * t)).hom.app p ≫
          (LQ.scalarMul ((ι X T.as.unop).obj x) s t).hom.app
          (F₀((ι X T.as.unop).obj x).obj p)) =
    (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        (F₀((ι X T.as.unop).obj x).map
          ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p) ≫
          (K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
            ((LP.scalar ((ι X T.as.unop).obj x) t).obj p) ≫
          (LQ.scalar ((ι X T.as.unop).obj x) s).map
            ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p)) :=
    congrArg (fun k => (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map k)
      (K.mul ((ι X T.as.unop).obj x) s t p)
  have hI3 : (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        (F₀((ι X T.as.unop).obj x).map
          ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p) ≫
          (K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
            ((LP.scalar ((ι X T.as.unop).obj x) t).obj p) ≫
          (LQ.scalar ((ι X T.as.unop).obj x) s).map
            ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p)) =
    (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        (F₀((ι X T.as.unop).obj x).map
          ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p)) ≫
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
          ((LP.scalar ((ι X T.as.unop).obj x) t).obj p) ≫
          (LQ.scalar ((ι X T.as.unop).obj x) s).map
            ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p)) :=
    (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map_comp _ _
  have hI4 : (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        (F₀((ι X T.as.unop).obj x).map
          ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p)) ≫
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
          ((LP.scalar ((ι X T.as.unop).obj x) t).obj p) ≫
          (LQ.scalar ((ι X T.as.unop).obj x) s).map
            ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p)) =
    (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        (F₀((ι X T.as.unop).obj x).map
          ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p)) ≫
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
          ((LP.scalar ((ι X T.as.unop).obj x) t).obj p)) ≫
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
          ((LQ.scalar ((ι X T.as.unop).obj x) s).map
            ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p))) :=
    congrArg
      (fun k => (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        (F₀((ι X T.as.unop).obj x).map
          ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p)) ≫ k)
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map_comp _ _)
  have hI5 : (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        (F₀((ι X T.as.unop).obj x).map
          ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p)) ≫
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
          ((LP.scalar ((ι X T.as.unop).obj x) t).obj p)) ≫
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
          ((LQ.scalar ((ι X T.as.unop).obj x) s).map
            ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p))) =
    at(Fₑ, T).map ((ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map
        ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p)) ≫
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
          ((LP.scalar ((ι X T.as.unop).obj x) t).obj p)) ≫
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
          ((LQ.scalar ((ι X T.as.unop).obj x) s).map
            ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p))) :=
    congrArg
      (fun k => k ≫ ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
          ((LP.scalar ((ι X T.as.unop).obj x) t).obj p)) ≫
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
          ((LQ.scalar ((ι X T.as.unop).obj x) s).map
            ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p))))
      hA.symm
  have hI6 : at(Fₑ, T).map ((ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map
        ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p)) ≫
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
          ((LP.scalar ((ι X T.as.unop).obj x) t).obj p)) ≫
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
          ((LQ.scalar ((ι X T.as.unop).obj x) s).map
            ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p))) =
    at(Fₑ, T).map ((ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map
        ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p)) ≫
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        ((K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
          ((LP.scalar ((ι X T.as.unop).obj x) t).obj p)) ≫
        scalarActionOnArrow LQ T s
          ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
            ((K.scalarIso ((ι X T.as.unop).obj x) t).hom.app p))) :=
    congrArg
      (fun k => at(Fₑ, T).map ((ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map
          ((LP.scalarMul ((ι X T.as.unop).obj x) s t).hom.app p)) ≫
        ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
          ((K.scalarIso ((ι X T.as.unop).obj x) s).hom.app
            ((LP.scalar ((ι X T.as.unop).obj x) t).obj p)) ≫ k))
      hS.symm
  exact hI1.trans (hI2.trans (hI3.trans (hI4.trans (hI5.trans hI6))))

@[blueprint "total_stack_scalar_comparison_unit"]
theorem totalStackScalarComparison_unit :
    ∀ (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (x : X.obj T),
      component(totalStackEquivariance LP LQ F K,
          T, point(P, s, at(z(LP), T).obj x)) ≫
        scalarActionOnArrow LQ T s
          (component((totalStackZeroComparison LP LQ F K).val, T, x)) ≫
        (scalarActionPreservesZero LQ T s x).hom =
      at(Fₑ, T).map (scalarActionPreservesZero LP T s x).hom ≫
        component((totalStackZeroComparison LP LQ F K).val, T, x) := by
  intro T s x
  let c := (ι X T.as.unop).obj x
  let _ := LP.monoidal c
  let _ := LQ.monoidal c
  let _ := LP.symmetric c
  let _ := LQ.symmetric c
  let _ := F.braided ⟨op c⟩
  let _ := LP.scalarMonoidal c s
  let _ := LQ.scalarMonoidal c s
  let iP := ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x
  let iQ := ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x
  let α := Pseudofunctor.whiskerLeft
    (Functor.toPseudofunctor (Functor.op (ι X T.as.unop))) F.toStrongTrans
  let ηP := Functor.OplaxMonoidal.η (LP.scalar c s)
  let ηQ := Functor.OplaxMonoidal.η (LQ.scalar c s)
  let ηF := Functor.OplaxMonoidal.η F₀(c)
  let β := (K.scalarIso c s).hom.app (MonoidalCategoryStruct.tensorUnit _)
  have hMap : at(Fₑ, T).map (iP.map ηP) = iQ.map (F₀(c).map ηP) :=
    cgMap_ι_map α ηP
  have hScalar := scalarActionOnArrow_map_inclusion LQ T s x ηF
  have hUnit := congrArg (fun k => iQ.map k) (K.scalarOnUnit c s)
  simp only [Functor.map_comp] at hUnit
  rw [scalarActionPreservesZero_hom LQ, scalarActionPreservesZero_hom LP]
  calc
    iQ.map β ≫ scalarActionOnArrow LQ T s (iQ.map ηF) ≫ iQ.map ηQ =
        iQ.map β ≫ iQ.map ((LQ.scalar c s).map ηF) ≫ iQ.map ηQ :=
      congrArg (fun k => iQ.map β ≫ k ≫ iQ.map ηQ) hScalar
    _ = iQ.map (F₀(c).map ηP) ≫ iQ.map ηF := hUnit
    _ = at(Fₑ, T).map (iP.map ηP) ≫ iQ.map ηF :=
      congrArg (fun k => k ≫ iQ.map ηF) hMap.symm


end HodgeAtoms.Stack
