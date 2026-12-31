module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_res_gen
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_section
public noncomputable section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CotangentLocal

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  (d : Arrow (SheafOfModules.{w} (ringCatSheaf O)))
  (L : StructureSheafLinearPicardStack J O Quot(J, O, d))
  (l : QuotientScalarWitness O d.hom L)

local notation "Sec(" f ", " W ")" => (f).toIso.hom.hom.hom.app (op W)
local notation "Gen(" V ", " s ", " x ", " W ", " p ")" =>
  Sec((l.chi V s).inv.app x, W) (moduleScalarGen d.hom V s x W p)

local notation "Mark(" V ", " W ")" =>
  transportedQuotientUnitSection (Arr(O, d)).hom V (L.monoidal V) (l.mon V) W

theorem chartZeroUnitMark (hl : QuotientScalarLaws O d.hom L l)
    {U V : C} (f : V ⟶ U) (W : Over V) :
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {a b : LocallyDiscrete Cᵒᵖ} (g : a ⟶ b),
      (Quot(J, O, d).map g).toFunctor.Monoidal)
    Sec(Functor.LaxMonoidal.ε (Quot(J, O, d).map f.op.toLoc).toFunctor, W)
      (Mark(V, W)) = Mark(U, (Over.map f).obj W) := by
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {a b : LocallyDiscrete Cᵒᵖ} (g : a ⟶ b),
    (Quot(J, O, d).map g).toFunctor.Monoidal)
  let x := (L.monoidal U).tensorUnit
  let pb := (Quot(J, O, d).map f.op.toLoc).toFunctor
  let X := (Over.map f).obj W
  let p := Mark(U, X)
  let q := Gen(U, 0, x, X, p)
  let z := (L.scalarZero U).hom.app x
  let z' := (L.scalarZero V).hom.app (pb.obj x)
  let r := (L.scalarRestriction f 0).hom.app x
  let e := eqToHom (congrArg (fun a => (L.scalar V a).obj (pb.obj x))
    (map_zero (O.obj.map f.op).hom))
  have hr : Sec(r, W) q = Gen(V, O.obj.map f.op 0, pb.obj x, W, p) :=
    quotientScalarRestriction_gen O d L l hl f 0 x W p
  have he : ∀ (t : O.obj.obj (op V)) (h : t = 0),
      Sec(eqToHom (congrArg (fun a => (L.scalar V a).obj (pb.obj x)) h), W)
        (Gen(V, t, pb.obj x, W, p)) = Gen(V, 0, pb.obj x, W, p) := by
    rintro _ rfl
    rfl
  have hm : Sec(r ≫ e ≫ z', W) q = Mark(V, W) := by
    change Sec(z', W) (Sec(e, W) (Sec(r, W) q)) = _
    rw [hr, he _ (map_zero (O.obj.map f.op).hom)]
    exact scalarPushforwardInterchange_zero_section O d.hom L l hl V (pb.obj x) W p
  have hh : (r ≫ e ≫ z') ≫ Functor.LaxMonoidal.ε pb = pb.map z := by
    rw [show r ≫ e ≫ z' = pb.map z ≫ Functor.OplaxMonoidal.η pb from L.restriction_zero f x,
        Category.assoc, Functor.Monoidal.η_ε]
    exact Category.comp_id _
  change Sec(Functor.LaxMonoidal.ε pb, W) (Mark(V, W)) = p
  rw [← hm]
  change Sec((r ≫ e ≫ z') ≫ Functor.LaxMonoidal.ε pb, W) q = p
  rw [hh]
  have hp : (pb.map z).toIso.hom.hom =
      (J.overMapPullback (Type w) f).map z.toIso.hom.hom :=
    QuotientObject.pullbackFunctor_map_hom J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom f z
  rw [hp]
  exact scalarPushforwardInterchange_zero_section O d.hom L l hl U x X p

end HodgeAtoms.Stack.CotangentLocal
