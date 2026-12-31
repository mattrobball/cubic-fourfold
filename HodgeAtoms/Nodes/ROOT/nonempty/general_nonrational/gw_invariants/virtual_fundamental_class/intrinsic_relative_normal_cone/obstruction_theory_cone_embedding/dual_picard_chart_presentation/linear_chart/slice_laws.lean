module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_scalar
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Sl(" O ", " U ", " d ")" => (SheafOfModules.overFunctor (ringCatSheaf O) U).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  (U : C)
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  (d : Arrow (SheafOfModules.{w} (ringCatSheaf O)))
  (L : StructureSheafLinearPicardStack J O Quot(J, O, d))
  (R : StructureSheafLinearPicardStack (J.over U) (O.over U)
    Quot(J.over U, O.over U, Sl(O, U, d)))
  (l : QuotientScalarWitness O d.hom L)
  (r : QuotientScalarWitness (O.over U) (Sl(O, U, d)).hom R)
  (g : ((PicardStackDiagram.ofArrow J Arr(O, d)).reindex (Over.forget U).op).Hom
    (PicardStackDiagram.ofArrow (J.over U) Arr(O.over U, Sl(O, U, d)))
    (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
    (quotientPicardRestriction (J.over U) _))
  (D : SliceTransportData (d := d)
    (Y := Arr(O.over U, Sl(O, U, d)))
    (fun V s => moduleScalar (J := J.over U) (O := (ringCatSheaf O).over U) (Sl(O, U, d)).hom V s)
    (fun V s x W p => moduleScalarGen (J := J.over U) (O := (ringCatSheaf O).over U)
      (Sl(O, U, d)).hom V s x W p) g)

local notation "G(" V ")" => (g.toStrongTrans.app ⟨op V⟩).toFunctor
local notation "Sec(" f ", " W ")" => (f).toIso.hom.hom.hom.app (op W)

local notation "Src(" V ")" =>
  sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom (Over.left V)
local notation "Tgt(" V ")" =>
  sliceQuotientObjects (J.over U) (Arr(O.over U, Sl(O, U, d))).left
    (Arr(O.over U, Sl(O, U, d))).right (Arr(O.over U, Sl(O, U, d))).hom V
local notation "sc(" V ", " s ")" => (sliceTransport_scalarIso O U d L R l r g D V s).choose
local notation "genL(" V ", " s ", " x ", " W ", " p ")" =>
  Sec((l.chi (Over.left V) s).inv.app x, (Over.iteratedSliceForward V).obj W)
    (moduleScalarGen d.hom (Over.left V) s x ((Over.iteratedSliceForward V).obj W) p)
local notation "genR(" V ", " s ", " x ", " W ", " p ")" =>
  Sec((r.chi V s).inv.app x, W) (moduleScalarGen (Sl(O, U, d)).hom V s x W p)

include D in
/-- To compare quotient arrows on the iterated slice it suffices to test
a family of sections indexed by sections of a single original torsor. -/
theorem sliceTransport_ext (V : Over U) (x : Src(V))
    {a b : Tgt(V)} {φ ψ : a ⟶ b}
    (t : ∀ W : Over V, x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)) →
      a.torsor.sheaf.obj.obj (op W))
    (h : ∀ W p, Sec(φ, W) (t W p) = Sec(ψ, W) (t W p)) : φ = ψ := by
  refine sliceQuotient_hom_ext_of_local (J.over U) _ _ _ V
    (fun W => x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) ?_ t h
  intro X
  obtain ⟨S, hS, h⟩ := sliceQuotient_sections_local (J.over U) _ _ _ V (G(V).obj x) X
  exact ⟨S, hS, fun Z k hk => ⟨((D.sections.sec_bijective V x Z).surjective
    (h Z k hk).some).choose⟩⟩

variable (hl : QuotientScalarLaws O d.hom L l)
  (hr : QuotientScalarLaws (O.over U) (Sl(O, U, d)).hom R r)

include hl hr in
/-- The scalar comparison on a slice respects multiplication by one. -/
theorem sliceTransport_scalarOne (V : Over U) (x : Src(V)) :
    sc(V, 1).hom.app x ≫ (R.scalarOne V).hom.app (G(V).obj x) =
      G(V).map ((L.scalarOne V.left).hom.app x) := by
  refine sliceTransport_ext O U d g D V x
    (fun W p => D.sections.sec V _ W (genL(V, 1, x, W, p))) ?_
  intro W p
  have h₁ := quotientScalarCompat_one_gen O (ringCatSheaf O).property d.hom V.left
    (l.comm V.left) (L.scalar V.left) (l.chi V.left) (L.scalarOne V.left)
    (hl.operations V.left).1 x (V.iteratedSliceForward.obj W) p
  have h₂ := quotientScalarCompat_one_gen (O.over U) (ringCatSheaf (O.over U)).property
    (Sl(O, U, d)).hom V (r.comm V) (R.scalar V) (r.chi V) (R.scalarOne V)
    (hr.operations V).1 (G(V).obj x) W (D.sections.sec V x W p)
  exact ((congrArg (Sec((R.scalarOne V).hom.app (G(V).obj x), W))
    ((sliceTransport_scalarIso O U d L R l r g D V 1).choose_spec x W p)).trans h₂).trans
      ((D.sections.sec_map V ((L.scalarOne V.left).hom.app x) W (genL(V, 1, x, W, p))).trans
        (congrArg (D.sections.sec V x W) h₁)).symm

/-- The generator transferred through the chosen scalar comparison is
natural in a morphism of quotient objects. -/
theorem quotientScalar_map_gen (V : C) (s : O.obj.obj (op V))
    {x y : sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom V}
    (f : x ⟶ y) (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)) :
    Sec((L.scalar V s).map f, W)
      (Sec((l.chi V s).inv.app x, W) (moduleScalarGen d.hom V s x W p)) =
    Sec((l.chi V s).inv.app y, W) (moduleScalarGen d.hom V s y W (Sec(f, W) p)) := by
  have h := congrArg (fun k => k.toIso.hom.hom.hom.app (op W) (moduleScalarGen d.hom V s x W p))
    ((l.chi V s).inv.naturality f)
  exact h.symm.trans (congrArg (Sec((l.chi V s).inv.app y, W)) (moduleScalar_map_gen d.hom V s f W p))

include hl hr in
/-- The comparison with restriction is compatible with the product
of two scalars and the two successive scalar actions. -/
theorem sliceTransport_scalarMul (V : Over U) (s t : O.obj.obj (op V.left)) (x : Src(V)) :
    sc(V, s * t).hom.app x ≫ (R.scalarMul V s t).hom.app (G(V).obj x) =
      G(V).map ((L.scalarMul V.left s t).hom.app x) ≫
        sc(V, s).hom.app ((L.scalar V.left t).obj x) ≫
          (R.scalar V s).map (sc(V, t).hom.app x) := by
  refine sliceTransport_ext O U d g D V x
    (fun W p => D.sections.sec V _ W (genL(V, s * t, x, W, p))) ?_
  intro W p
  let y := (L.scalar V.left t).obj x
  let q := genL(V, t, x, W, p)
  let f := (L.scalarMul V.left s t).hom.app x
  let m := sc(V, t).hom.app x
  let n := sc(V, s).hom.app y
  have h₁ := quotientScalarCompat_mul_gen O (ringCatSheaf O).property d.hom V.left
    (l.comm V.left) (L.scalar V.left) (l.chi V.left) (L.scalarMul V.left)
    (hl.operations V.left).2.2.1 s t x (V.iteratedSliceForward.obj W) p
  have h₂ := quotientScalarCompat_mul_gen (O.over U) (ringCatSheaf (O.over U)).property
    (Sl(O, U, d)).hom V (r.comm V) (R.scalar V) (r.chi V) (R.scalarMul V)
    (hr.operations V).2.2.1 s t (G(V).obj x) W (D.sections.sec V x W p)
  have left := (congrArg (Sec((R.scalarMul V s t).hom.app (G(V).obj x), W))
    ((sliceTransport_scalarIso O U d L R l r g D V (s * t)).choose_spec x W p)).trans h₂
  have h₃ := (D.sections.sec_map V f W (genL(V, s * t, x, W, p))).trans
    (congrArg (D.sections.sec V _ W) h₁)
  have h₄ := (congrArg (Sec(n, W)) h₃).trans
    ((sliceTransport_scalarIso O U d L R l r g D V s).choose_spec y W q)
  have h₅ := (congrArg (Sec((R.scalar V s).map m, W)) h₄).trans
    (quotientScalar_map_gen (O.over U) (Sl(O, U, d)) R r V s m W (D.sections.sec V y W q))
  have h₆ := (sliceTransport_scalarIso O U d L R l r g D V t).choose_spec x W p
  exact left.trans (h₅.trans (congrArg (fun z =>
    genR(V, s, (R.scalar V t).obj (G(V).obj x), W, z)) h₆)).symm

end HodgeAtoms.Stack
