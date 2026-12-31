module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_res_gen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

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


local notation "Tr(" U ", " x ")" =>
  trivialQuotientObject J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom U x
local notation "Pt(" U ", " W ")" =>
  abelianSheafToGrpSheafObjEquiv ((Arr(O, d)).left.over U) (op W) (Multiplicative.ofAdd 0)

/-- The scalar identifications of trivial torsors on section charts can be
chosen simultaneously so they preserve the marking and commute with every
change of test object and every choice of equal restricted labels. -/
theorem chartMarkedScalarNaturality (hl : QuotientScalarLaws O d.hom L l) :
    ∃ e : (∀ (U : C) (s : O.obj.obj (op U)) (b c : d.right.val.obj (op U)),
        c = (show (ringCatSheaf O).obj.obj (op U) from s) • b →
        ((L.scalar U s).obj Tr(U, b) ≅ Tr(U, c))),
      (∀ U s b c h (W : Over U),
        Sec((e U s b c h).hom, W) (Gen(U, s, Tr(U, b), W, Pt(U, W))) = Pt(U, W)) ∧
      ∀ {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U))
        (b c : d.right.val.obj (op U)) (b' c' : d.right.val.obj (op V))
        (hb : b' = d.right.val.map f.op b) (hc : c' = d.right.val.map f.op c)
        (h : c = (show (ringCatSheaf O).obj.obj (op U) from s) • b)
        (h' : c' = (show (ringCatSheaf O).obj.obj (op V) from O.obj.map f.op s) • b'),
        let A := (Arr(O, d)).left
        let B := (Arr(O, d)).right
        let m := (Arr(O, d)).hom
        let F := QuotientObject.pullbackFunctor J A B m f
        let i := trivialQuotientObjectPullbackIso J A B m f b b' hb
        let j := trivialQuotientObjectPullbackIso J A B m f c c' hc
        (L.scalar V (O.obj.map f.op s)).map i.hom ≫
            (L.scalarRestriction f s).inv.app Tr(U, b) ≫ F.map (e U s b c h).hom =
          (e V (O.obj.map f.op s) b' c' h').hom ≫ j.hom := by
  choose e he using quotientScalar_markedIso O d L l
  refine ⟨e, he, ?_⟩
  intro U V f s b c b' c' hb hc h h' A B m F i j
  let t := O.obj.map f.op s
  let x := Tr(U, b)
  let y := Tr(V, b')
  refine sliceQuotient_hom_ext_of_local J A B m V (fun _ => Unit)
    (fun X => ⟨⊤, (J.over V).top_mem X, fun _ _ _ => ⟨()⟩⟩)
    (fun W _ => Gen(V, t, y, W, Pt(V, W))) ?_
  intro W _
  let W' := (Over.map f).obj W
  let q := Gen(U, s, x, W', Pt(U, W'))
  let r := Gen(V, t, y, W, Pt(V, W))
  have hi := quotientScalar_map_gen O d L l V t i.hom W Pt(V, W)
  have hi' : Sec(i.hom, W) Pt(V, W) = Pt(U, W') :=
    trivialQuotientObjectPullbackIso_hom_app J A B m f b b' hb W 0
  have hj : Sec(j.hom, W) Pt(V, W) = Pt(U, W') :=
    trivialQuotientObjectPullbackIso_hom_app J A B m f c c' hc W 0
  have hr : Sec((L.scalar V t).map i.hom, W) r =
      Sec((L.scalarRestriction f s).hom.app x, W) q := by
    rw [quotientScalarRestriction_gen O d L l hl f s x W Pt(U, W')]
    exact hi.trans (congrArg (fun p => Gen(V, t, F.obj x, W, p)) hi')
  have hr' : Sec((L.scalarRestriction f s).inv.app x, W)
      (Sec((L.scalar V t).map i.hom, W) r) = q := by
    rw [hr]
    change Sec((L.scalarRestriction f s).hom.app x ≫ (L.scalarRestriction f s).inv.app x, W) q = q
    rw [Iso.hom_inv_id_app]
    rfl
  have hp : Sec(F.map (e U s b c h).hom, W) q = Pt(U, W') := by
    have H := QuotientObject.pullbackFunctor_map_hom J A B m f (e U s b c h).hom
    unfold F
    rw [H]
    exact he U s b c h W'
  exact ((congrArg (Sec(F.map (e U s b c h).hom, W)) hr').trans hp).trans
    ((congrArg (Sec(j.hom, W)) (he V t b' c' h' W)).trans hj).symm

end HodgeAtoms.Stack
