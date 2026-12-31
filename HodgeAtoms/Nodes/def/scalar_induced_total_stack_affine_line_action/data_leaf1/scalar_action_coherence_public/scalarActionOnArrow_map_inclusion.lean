module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionOnArrow
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionPreservesZero
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionPreservesZero.api

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)
set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P

local notation "point(" T ", " s ", " e ")" =>
  (CategoricalPullback.mk (Discrete.mk s, (e).base) e (Iso.refl _) : (D).obj T)


local notation "act(" T ", " s ", " e ")" =>
  (nativeScalarActionApp L (T).as.unop).obj point(T, s, e)

/- The arrow induced by scalar action has identity scalar component, base
component `k.base`, and total-stack component `k`. -/

local notation "actMap" => scalarActionOnArrow L


-- The native modification components at points with identity base comparisons.
local notation "unitAt(" T ", " e ")" => (nativeScalarOneIsoApp L T e).inv
local notation "zeroAt(" T ", " e ")" => (nativeScalarZeroIsoApp L T e).hom
local notation "M[" T ", " s ", " t ", " e "]" =>
  (nativeScalarMulIsoApp L T
    (CategoricalPullback.mk (Discrete.mk s, (e).base)
      point(T, t, e)
      (Iso.refl _) : (D₂).obj T)).hom

local notation "incl[" T ", " x "]" => ι ((ι X (T).as.unop).op.toPseudofunctor.comp P) x

set_option backward.isDefEq.respectTransparency false in
/-- Acting by a fixed scalar on the image of a fibre arrow agrees with acting in the fibre
before including the resulting arrow in the total category. -/
@[blueprint "scalar_action_on_arrow_map_inclusion"]
theorem scalarActionOnArrow_map_inclusion (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (x : X.obj T)
    {p q : P.obj ⟨op ((ι X T.as.unop).obj x)⟩} (k : p ⟶ q) :
    actMap T s ((ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map k) =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map
        ((L.scalar ((ι X T.as.unop).obj x) s).map k) := by
  let Q := (ι X T.as.unop).op.toPseudofunctor.comp P
  let c := (ι X T.as.unop).obj x
  let S := L.scalar c s
  let f := (ι X T.as.unop).map (𝟙 x)
  let q' := (P.map f.op.toLoc).toFunctor.obj q
  let τ : S.obj q' ⟶ (L.scalar c (R.map ((forget X).map f).op s)).obj q' :=
    eqToHom (congrArg (fun a => (L.scalar c a).obj q')
      (R.map_id_apply T.as s).symm)
  let κ := (L.scalarRestriction f s).inv.app q
  let u := (Q.mapId ⟨op x⟩).inv.toNatTrans.app q
  have h_id : (S.map u ≫ τ) ≫ κ =
      (Q.mapId ⟨op x⟩).inv.toNatTrans.app (S.obj q) := by
    let e := (ι Q x).obj q
    let a := point(T, s, e)
    have hk : scalarPointMap T s (𝟙 e) = 𝟙 a := by
      ext <;> rfl
    let F := nativeScalarActionApp L T.as.unop
    have hm : actMap T s (𝟙 e) = 𝟙 (act(T, s, e)) :=
      (congrArg (fun k => F.map k) hk).trans (F.map_id a)
    have h := Pseudofunctor.CoGrothendieck.Hom.congr hm
    change (S.map u ≫ τ) ≫ κ =
      (Q.mapId ⟨op x⟩).inv.toNatTrans.app (S.obj q) ≫ eqToHom rfl at h
    simpa only [eqToHom_refl, Category.comp_id] using h
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  change (S.map (k ≫ u) ≫ τ) ≫ κ =
    (S.map k ≫ (Q.mapId ⟨op x⟩).inv.toNatTrans.app (S.obj q)) ≫ eqToHom rfl
  rw [eqToHom_refl, Category.comp_id, Functor.map_comp,
    Category.assoc, Category.assoc, ← Category.assoc (S.map u), h_id]


set_option backward.isDefEq.respectTransparency false in
theorem scalarAction_rightUnit
    (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (e : (E).obj T) :
    M[T, s, 1, e] ≫ actMap T s (unitAt(T, e)) =
      eqToHom (congrArg (fun r => act(T, r, e)) (mul_one s)) := by
  obtain ⟨x, p⟩ := e
  let c := (ι X T.as.unop).obj x
  let I := incl[T, x]
  change I.map ((L.scalarMul c s 1).hom.app p) ≫
      actMap T s (I.map ((L.scalarOne c).hom.app p)) =
    eqToHom (congrArg (fun a => I.obj ((L.scalar c a).obj p)) (mul_one s))
  rw [scalarActionOnArrow_map_inclusion L T s x ((L.scalarOne c).hom.app p)]
  simpa only [Functor.map_comp, eqToHom_map] using
    congrArg (fun k => I.map k) (L.mul_one c s p)

local notation "μ" => (nativeScalarMul L).hom.as

local notation "mulAt[" T ", " s ", " t ", " e "]" =>
  ((μ).app T).toNatTrans.app
    (CategoricalPullback.mk (Discrete.mk s, (e).base)
      point(T, t, e) (Iso.refl _) : (D₂).obj T)

set_option backward.isDefEq.respectTransparency false in
theorem scalarAction_associativity
    (T : LocallyDiscrete Cᵒᵖ) (s t r : R.obj T.as) (e : (E).obj T) :
    mulAt[T, s * t, r, e] ≫ mulAt[T, s, t, (act(T, r, e))] =
      eqToHom (congrArg (fun a => act(T, a, e)) (mul_assoc s t r)) ≫
        mulAt[T, s, t * r, e] ≫ actMap T s (mulAt[T, t, r, e]) := by
  change M[T, s * t, r, e] ≫ M[T, s, t, (act(T, r, e))] =
    eqToHom (congrArg (fun a => act(T, a, e)) (mul_assoc s t r)) ≫
      M[T, s, t * r, e] ≫ actMap T s (M[T, t, r, e])
  obtain ⟨x, p⟩ := e
  let c := (ι X T.as.unop).obj x
  let I := incl[T, x]
  let q := (L.scalar c r).obj p
  change M[T, s * t, r, (I.obj p)] ≫ M[T, s, t, (I.obj q)] =
    eqToHom (congrArg (fun a => I.obj ((L.scalar c a).obj p)) (mul_assoc s t r)) ≫
      M[T, s, t * r, (I.obj p)] ≫ actMap T s (M[T, t, r, (I.obj p)])
  simp only
  change I.map ((L.scalarMul c (s * t) r).hom.app p) ≫
      I.map ((L.scalarMul c s t).hom.app q) =
    eqToHom (congrArg (fun a => I.obj ((L.scalar c a).obj p)) (mul_assoc s t r)) ≫
      I.map ((L.scalarMul c s (t * r)).hom.app p) ≫
        actMap T s (I.map ((L.scalarMul c t r).hom.app p))
  rw [scalarActionOnArrow_map_inclusion L T s x ((L.scalarMul c t r).hom.app p)]
  simpa only [Functor.map_comp, eqToHom_map] using
    congrArg (fun k => I.map k) (L.mul_assoc c s t r p)


set_option backward.isDefEq.respectTransparency false in
theorem scalarAction_rightZero
    (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (e : (E).obj T) :
    M[T, s, 0, e] ≫ actMap T s (zeroAt(T, e)) ≫ (scalarActionPreservesZero L T s e.base).hom =
      eqToHom (congrArg (fun r => act(T, r, e)) (mul_zero s)) ≫ zeroAt(T, e) := by
  obtain ⟨x, p⟩ := e
  let c := (ι X T.as.unop).obj x
  let I := incl[T, x]
  let _ := L.monoidal c
  let _ := L.scalarMonoidal c s
  rw [scalarActionPreservesZero_hom]
  change I.map ((L.scalarMul c s 0).hom.app p) ≫
      actMap T s (I.map ((L.scalarZero c).hom.app p)) ≫
      I.map (Functor.OplaxMonoidal.η (L.scalar c s)) =
    eqToHom (congrArg (fun a => I.obj ((L.scalar c a).obj p)) (mul_zero s)) ≫
      I.map ((L.scalarZero c).hom.app p)
  rw [scalarActionOnArrow_map_inclusion L T s x ((L.scalarZero c).hom.app p)]
  simpa only [Functor.map_comp, eqToHom_map] using
    congrArg (fun k => I.map k) (L.mul_zero c s p)



end HodgeAtoms.Stack
