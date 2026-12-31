module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_scalar
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_laws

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
variable (hl : QuotientScalarLaws O d.hom L l)
  (hr : QuotientScalarLaws (O.over U) (Sl(O, U, d)).hom R r)

include hl hr in
/-- The scalar comparison commutes with restriction along an arrow of the slice site. -/
theorem sliceTransport_scalarRes {V W : Over U} (f : W ⟶ V) (s : O.obj.obj (op V.left)) (x : Src(V)) :
    let P := Quot(J, O, d)
    let Q := Quot(J.over U, O.over U, Sl(O, U, d))
    let a := O.obj.map f.left.op s
    let n := (g.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans
    G(W).map ((L.scalarRestriction f.left s).hom.app x) ≫
        sc(W, a).hom.app ((P.map f.left.op.toLoc).toFunctor.obj x) ≫
        (R.scalar W a).map (n.app x) =
      n.app ((L.scalar V.left s).obj x) ≫
        (Q.map f.op.toLoc).toFunctor.map (sc(V, s).hom.app x) ≫
        (R.scalarRestriction f s).hom.app (G(V).obj x) := by
  intro P Q a n
  classical
  obtain ⟨ed, hed_gen, hed_rest⟩ := hl.restrictionLaw f.left s
  obtain ⟨ee, hee_gen, hee_rest⟩ := hr.restrictionLaw f s
  let pb : Src(V) ⥤ Src(W) :=
    QuotientObject.pullbackFunctor J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom f.left
  let qb : Tgt(V) ⥤ Tgt(W) :=
    QuotientObject.pullbackFunctor (J.over U) (Arr(O.over U, Sl(O, U, d))).left
      (Arr(O.over U, Sl(O, U, d))).right (Arr(O.over U, Sl(O, U, d))).hom f
  let yV := (L.scalar V.left s).obj x
  let u := pb.obj x
  let x0 := pb.obj yV
  let w0 := (L.scalar W.left a).obj u
  let eNat := g.toStrongTrans.naturality f.op.toLoc
  let T : G(W).obj u ⟶ qb.obj (G(V).obj x) := n.app x
  let Ty : G(W).obj x0 ⟶ qb.obj (G(V).obj yV) := n.app yV
  let Tinv := eNat.inv.toNatTrans
  have hLres : (L.scalarRestriction f.left s).hom.app x =
      pb.map ((l.chi V.left s).hom.app x) ≫ ed.hom.app x ≫ (l.chi W.left a).inv.app u := by
    have h := hed_rest x
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
      Functor.leftUnitor_inv_app, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.map_id] at h
    have h' : (L.scalarRestriction f.left s).hom.app x ≫
        (l.chi W.left a).hom.app (pb.obj x) =
        pb.map ((l.chi V.left s).hom.app x) ≫ ed.hom.app x := h
    calc (L.scalarRestriction f.left s).hom.app x
        = (L.scalarRestriction f.left s).hom.app x ≫
            ((l.chi W.left a).hom.app (pb.obj x) ≫
              (l.chi W.left a).inv.app (pb.obj x)) := by
          rw [Iso.hom_inv_id_app (l.chi W.left a) (pb.obj x)]
          exact (Category.comp_id _).symm
      _ = ((L.scalarRestriction f.left s).hom.app x ≫
            (l.chi W.left a).hom.app (pb.obj x)) ≫
            (l.chi W.left a).inv.app (pb.obj x) := by rw [Category.assoc]
      _ = (pb.map ((l.chi V.left s).hom.app x) ≫ ed.hom.app x) ≫
            (l.chi W.left a).inv.app (pb.obj x) := by rw [h']
      _ = pb.map ((l.chi V.left s).hom.app x) ≫ ed.hom.app x ≫
            (l.chi W.left a).inv.app (pb.obj x) := by rw [Category.assoc]
  have hRres : (R.scalarRestriction f s).hom.app (G(V).obj x) =
      qb.map ((r.chi V s).hom.app (G(V).obj x)) ≫ ee.hom.app (G(V).obj x) ≫
        (r.chi W a).inv.app (qb.obj (G(V).obj x)) := by
    have h := hee_rest (G(V).obj x)
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
      Functor.leftUnitor_inv_app, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.mapArrow_obj,
      CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
      CategoryTheory.Arrow.mk_hom] at h
    have h' : (R.scalarRestriction f s).hom.app (G(V).obj x) ≫
        (r.chi W a).hom.app (qb.obj (G(V).obj x)) =
        qb.map ((r.chi V s).hom.app (G(V).obj x)) ≫ ee.hom.app (G(V).obj x) := h
    calc (R.scalarRestriction f s).hom.app (G(V).obj x)
        = (R.scalarRestriction f s).hom.app (G(V).obj x) ≫
            ((r.chi W a).hom.app (qb.obj (G(V).obj x)) ≫
              (r.chi W a).inv.app (qb.obj (G(V).obj x))) := by
          rw [Iso.hom_inv_id_app (r.chi W a) (qb.obj (G(V).obj x))]
          exact (Category.comp_id _).symm
      _ = ((R.scalarRestriction f s).hom.app (G(V).obj x) ≫
            (r.chi W a).hom.app (qb.obj (G(V).obj x))) ≫
            (r.chi W a).inv.app (qb.obj (G(V).obj x)) := by rw [Category.assoc]
      _ = (qb.map ((r.chi V s).hom.app (G(V).obj x)) ≫
            ee.hom.app (G(V).obj x)) ≫
            (r.chi W a).inv.app (qb.obj (G(V).obj x)) := by rw [h']
      _ = qb.map ((r.chi V s).hom.app (G(V).obj x)) ≫ ee.hom.app (G(V).obj x) ≫
            (r.chi W a).inv.app (qb.obj (G(V).obj x)) := by rw [Category.assoc]
  have hpb_sec : ∀ {p q : Src(V)} (h : p ⟶ q) (Z0 : Over W.left)
      (z : (pb.obj p).torsor.sheaf.obj.obj (op Z0)),
      Sec(pb.map h, Z0) z = Sec(h, (Over.map f.left).obj Z0) z := by
    intro p q h Z0 z
    have h1 : ((pb.map h).toIso.hom.hom) =
        (J.overMapPullback (Type w) f.left).map h.toIso.hom.hom :=
      QuotientObject.pullbackFunctor_map_hom J (Arr(O, d)).left (Arr(O, d)).right
        (Arr(O, d)).hom f.left h
    change (((pb.map h).toIso.hom.hom).hom.app (op Z0)) z =
      h.toIso.hom.hom.hom.app (op ((Over.map f.left).obj Z0)) z
    rw [h1]
    simp only [CategoryTheory.Functor.sheafPushforwardContinuous_map_hom_app]
    rfl
  have hqb_sec : ∀ {p q : Tgt(V)} (h : p ⟶ q) (Z : Over W)
      (z : (qb.obj p).torsor.sheaf.obj.obj (op Z)),
      Sec(qb.map h, Z) z = Sec(h, (Over.map f).obj Z) z := by
    intro p q h Z z
    have h1 : ((qb.map h).toIso.hom.hom) =
        ((J.over U).overMapPullback (Type w) f).map h.toIso.hom.hom :=
      QuotientObject.pullbackFunctor_map_hom (J.over U) (Arr(O.over U, Sl(O, U, d))).left
        (Arr(O.over U, Sl(O, U, d))).right (Arr(O.over U, Sl(O, U, d))).hom f h
    change (((qb.map h).toIso.hom.hom).hom.app (op Z)) z =
      h.toIso.hom.hom.hom.app (op ((Over.map f).obj Z)) z
    rw [h1]
    simp only [CategoryTheory.Functor.sheafPushforwardContinuous_map_hom_app]
    rfl
  refine sliceTransport_ext O U d g D W u ?_ ?_
  · intro Z p
    exact D.sections.sec W x0 Z
      (Sec((l.chi V.left s).inv.app x, (Over.iteratedSliceForward V).obj ((Over.map f).obj Z))
        (moduleScalarGen d.hom V.left s x
          ((Over.iteratedSliceForward V).obj ((Over.map f).obj Z)) p))
  · intro Z p
    let T0 : Over W.left := (Over.iteratedSliceForward W).obj Z
    let T1 : Over V.left := (Over.iteratedSliceForward V).obj ((Over.map f).obj Z)
    let k : (G(V).obj x).torsor.sheaf.obj.obj (op ((Over.map f).obj Z)) :=
      D.sections.sec V x ((Over.map f).obj Z) p
    let kW : (G(W).obj u).torsor.sheaf.obj.obj (op Z) :=
      D.sections.sec W u Z p
    let q0 : yV.torsor.sheaf.obj.obj (op T1) :=
      Sec((l.chi V.left s).inv.app x, T1)
        (moduleScalarGen d.hom V.left s x T1 p)
    let genLW : w0.torsor.sheaf.obj.obj (op T0) :=
      Sec((l.chi W.left a).inv.app u, T0)
        (moduleScalarGen d.hom W.left a u T0 p)
    let tZp : (G(W).obj x0).torsor.sheaf.obj.obj (op Z) :=
      D.sections.sec W x0 Z q0
    have hL1 : Sec(G(W).map ((L.scalarRestriction f.left s).hom.app x), Z) tZp =
        D.sections.sec W w0 Z
          (Sec((L.scalarRestriction f.left s).hom.app x, T0) q0) := by
      exact D.sections.sec_map W ((L.scalarRestriction f.left s).hom.app x) Z q0
    have hLchi : Sec(pb.map ((l.chi V.left s).hom.app x), T0) q0 =
        moduleScalarGen d.hom V.left s x T1 p := by
      rw [hpb_sec ((l.chi V.left s).hom.app x) T0 q0]
      change Sec((l.chi V.left s).inv.app x ≫ (l.chi V.left s).hom.app x, T1)
        (moduleScalarGen d.hom V.left s x T1 p) = _
      rw [Iso.inv_hom_id_app (l.chi V.left s) x]
      rfl
    have hLed : Sec(ed.hom.app x, T0) (moduleScalarGen d.hom V.left s x T1 p) =
        moduleScalarGen d.hom W.left a u T0 p := by
      have hgen := hed_gen x T0 p
      have hgen' : Sec(ed.inv.app x, T0)
          (moduleScalarGen d.hom W.left a u T0 p) =
          moduleScalarGen d.hom V.left s x T1 p := hgen
      calc Sec(ed.hom.app x, T0) (moduleScalarGen d.hom V.left s x T1 p)
          = Sec(ed.hom.app x, T0) (Sec(ed.inv.app x, T0)
              (moduleScalarGen d.hom W.left a u T0 p)) := by rw [hgen']
        _ = moduleScalarGen d.hom W.left a u T0 p := by
            change Sec(ed.inv.app x ≫ ed.hom.app x, T0)
              (moduleScalarGen d.hom W.left a u T0 p) = _
            rw [Iso.inv_hom_id_app ed x]
            rfl
    have hLres_apply : Sec((L.scalarRestriction f.left s).hom.app x, T0) q0 = genLW := by
      rw [hLres]
      change Sec((l.chi W.left a).inv.app u, T0)
        (Sec(ed.hom.app x, T0)
          (Sec(pb.map ((l.chi V.left s).hom.app x), T0) q0)) = genLW
      rw [hLchi, hLed]
    have hLsc : Sec(sc(W, a).hom.app u, Z) (D.sections.sec W w0 Z genLW) =
        Sec((r.chi W a).inv.app (G(W).obj u), Z)
          (moduleScalarGen (Sl(O, U, d)).hom W a (G(W).obj u) Z kW) := by
      exact (sliceTransport_scalarIso O U d L R l r g D W a).choose_spec u Z p
    have hL3 : Sec((R.scalar W a).map T, Z)
        (Sec((r.chi W a).inv.app (G(W).obj u), Z)
          (moduleScalarGen (Sl(O, U, d)).hom W a (G(W).obj u) Z kW)) =
        Sec((r.chi W a).inv.app (qb.obj (G(V).obj x)), Z)
          (moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z (Sec(T, Z) kW)) := by
      calc Sec((R.scalar W a).map T, Z)
            (Sec((r.chi W a).inv.app (G(W).obj u), Z)
              (moduleScalarGen (Sl(O, U, d)).hom W a (G(W).obj u) Z kW))
          = Sec((r.chi W a).inv.app (G(W).obj u) ≫ (R.scalar W a).map T, Z)
              (moduleScalarGen (Sl(O, U, d)).hom W a (G(W).obj u) Z kW) := rfl
        _ = Sec((moduleScalar (J := J.over U) (O := (ringCatSheaf O).over U)
                (Sl(O, U, d)).hom W a).map T ≫
                (r.chi W a).inv.app (qb.obj (G(V).obj x)), Z)
              (moduleScalarGen (Sl(O, U, d)).hom W a (G(W).obj u) Z kW) := by
            have hnat' : (moduleScalar (J := J.over U) (O := (ringCatSheaf O).over U)
                  (Sl(O, U, d)).hom W a).map T ≫
                  (r.chi W a).inv.app (qb.obj (G(V).obj x)) =
                (r.chi W a).inv.app (G(W).obj u) ≫ (R.scalar W a).map T := by
              simpa only [moduleScalar, Functor.id_obj, Functor.id_map,
                Functor.comp_obj, Functor.comp_map] using (r.chi W a).inv.naturality T
            rw [hnat']
            rfl
        _ = Sec((r.chi W a).inv.app (qb.obj (G(V).obj x)), Z)
              (Sec((moduleScalar (J := J.over U) (O := (ringCatSheaf O).over U)
                (Sl(O, U, d)).hom W a).map T, Z)
                (moduleScalarGen (Sl(O, U, d)).hom W a (G(W).obj u) Z kW)) := rfl
        _ = _ := by
            congr 1
            exact moduleScalar_map_gen (Sl(O, U, d)).hom W a T Z kW
    have hTkW : Sec(T, Z) kW = k := by
      have hnat := D.sections.sec_naturality f x Z p
      have hnat' : Sec(Tinv.app x, Z) k = kW := hnat
      calc Sec(T, Z) kW
          = Sec(T, Z) (Sec(Tinv.app x, Z) k) := by rw [hnat']
        _ = k := by
            change Sec(Tinv.app x ≫ T, Z) k = k
            rw [CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app eNat x]
            rfl
    have hLfinal :
        Sec(G(W).map ((L.scalarRestriction f.left s).hom.app x) ≫
          sc(W, a).hom.app u ≫ (R.scalar W a).map T, Z) tZp =
        Sec((r.chi W a).inv.app (qb.obj (G(V).obj x)), Z)
          (moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z k) := by
      calc Sec(G(W).map ((L.scalarRestriction f.left s).hom.app x) ≫
            sc(W, a).hom.app u ≫ (R.scalar W a).map T, Z) tZp
          = Sec((R.scalar W a).map T, Z) (Sec(sc(W, a).hom.app u, Z)
              (Sec(G(W).map ((L.scalarRestriction f.left s).hom.app x), Z) tZp)) := rfl
        _ = Sec((R.scalar W a).map T, Z) (Sec(sc(W, a).hom.app u, Z)
              (D.sections.sec W w0 Z
                (Sec((L.scalarRestriction f.left s).hom.app x, T0) q0))) := by
            rw [hL1]
        _ = Sec((R.scalar W a).map T, Z) (Sec(sc(W, a).hom.app u, Z)
              (D.sections.sec W w0 Z genLW)) := by
            rw [hLres_apply]
        _ = Sec((R.scalar W a).map T, Z)
              (Sec((r.chi W a).inv.app (G(W).obj u), Z)
                (moduleScalarGen (Sl(O, U, d)).hom W a (G(W).obj u) Z kW)) := by
            rw [hLsc]
        _ = Sec((r.chi W a).inv.app (qb.obj (G(V).obj x)), Z)
              (moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z (Sec(T, Z) kW)) := hL3
        _ = Sec((r.chi W a).inv.app (qb.obj (G(V).obj x)), Z)
              (moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z k) := by
            rw [hTkW]
    have hR1 : Sec(Ty, Z) tZp =
        D.sections.sec V yV ((Over.map f).obj Z) q0 := by
      have hnat := D.sections.sec_naturality f yV Z q0
      have hnat' : Sec(Tinv.app yV, Z)
          (D.sections.sec V yV ((Over.map f).obj Z) q0) = tZp := hnat
      calc Sec(Ty, Z) tZp
          = Sec(Ty, Z) (Sec(Tinv.app yV, Z)
              (D.sections.sec V yV ((Over.map f).obj Z) q0)) := by rw [hnat']
        _ = D.sections.sec V yV ((Over.map f).obj Z) q0 := by
            change Sec(Tinv.app yV ≫ Ty, Z)
              (D.sections.sec V yV ((Over.map f).obj Z) q0) = _
            rw [CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app eNat yV]
            rfl
    have hR2 : Sec(qb.map (sc(V, s).hom.app x), Z)
        (D.sections.sec V yV ((Over.map f).obj Z) q0) =
        Sec((r.chi V s).inv.app (G(V).obj x), (Over.map f).obj Z)
          (moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x) ((Over.map f).obj Z) k) := by
      rw [hqb_sec (sc(V, s).hom.app x) Z (D.sections.sec V yV ((Over.map f).obj Z) q0)]
      exact (sliceTransport_scalarIso O U d L R l r g D V s).choose_spec x
        ((Over.map f).obj Z) p
    have hR3 : Sec(qb.map ((r.chi V s).hom.app (G(V).obj x)), Z)
        (Sec((r.chi V s).inv.app (G(V).obj x), (Over.map f).obj Z)
          (moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x)
            ((Over.map f).obj Z) k)) =
        moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x) ((Over.map f).obj Z) k := by
      rw [hqb_sec ((r.chi V s).hom.app (G(V).obj x)) Z
        (Sec((r.chi V s).inv.app (G(V).obj x), (Over.map f).obj Z)
          (moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x)
            ((Over.map f).obj Z) k))]
      change Sec((r.chi V s).inv.app (G(V).obj x) ≫ (r.chi V s).hom.app (G(V).obj x),
        (Over.map f).obj Z)
        (moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x) ((Over.map f).obj Z) k) = _
      rw [Iso.inv_hom_id_app (r.chi V s) (G(V).obj x)]
      rfl
    have hR4 : Sec(ee.hom.app (G(V).obj x), Z)
        (moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x) ((Over.map f).obj Z) k) =
        moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z k := by
      have hgen := hee_gen (G(V).obj x) Z k
      have hgen' : Sec(ee.inv.app (G(V).obj x), Z)
          (moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z k) =
          moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x) ((Over.map f).obj Z) k := hgen
      calc Sec(ee.hom.app (G(V).obj x), Z)
            (moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x) ((Over.map f).obj Z) k)
          = Sec(ee.hom.app (G(V).obj x), Z)
              (Sec(ee.inv.app (G(V).obj x), Z)
                (moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z k)) := by
            rw [← hgen']
        _ = moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z k := by
            change Sec(ee.inv.app (G(V).obj x) ≫ ee.hom.app (G(V).obj x), Z)
              (moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z k) = _
            rw [Iso.inv_hom_id_app ee (G(V).obj x)]
            rfl
    have hRfinal : Sec(Ty ≫ qb.map (sc(V, s).hom.app x) ≫
        (R.scalarRestriction f s).hom.app (G(V).obj x), Z) tZp =
        Sec((r.chi W a).inv.app (qb.obj (G(V).obj x)), Z)
          (moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z k) := by
      calc Sec(Ty ≫ qb.map (sc(V, s).hom.app x) ≫
            (R.scalarRestriction f s).hom.app (G(V).obj x), Z) tZp
          = Sec((R.scalarRestriction f s).hom.app (G(V).obj x), Z)
              (Sec(qb.map (sc(V, s).hom.app x), Z) (Sec(Ty, Z) tZp)) := rfl
        _ = Sec((R.scalarRestriction f s).hom.app (G(V).obj x), Z)
              (Sec(qb.map (sc(V, s).hom.app x), Z)
                (D.sections.sec V yV ((Over.map f).obj Z) q0)) := by
            rw [hR1]
        _ = Sec((R.scalarRestriction f s).hom.app (G(V).obj x), Z)
              (Sec((r.chi V s).inv.app (G(V).obj x), (Over.map f).obj Z)
                (moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x)
                  ((Over.map f).obj Z) k)) := by
            rw [hR2]
        _ = Sec((r.chi W a).inv.app (qb.obj (G(V).obj x)), Z)
              (Sec(ee.hom.app (G(V).obj x), Z)
                (Sec(qb.map ((r.chi V s).hom.app (G(V).obj x)), Z)
                  (Sec((r.chi V s).inv.app (G(V).obj x), (Over.map f).obj Z)
                    (moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x)
                      ((Over.map f).obj Z) k)))) := by
            rw [hRres]
            rfl
        _ = Sec((r.chi W a).inv.app (qb.obj (G(V).obj x)), Z)
              (Sec(ee.hom.app (G(V).obj x), Z)
                (moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x)
                  ((Over.map f).obj Z) k)) := by
            rw [hR3]
        _ = Sec((r.chi W a).inv.app (qb.obj (G(V).obj x)), Z)
              (moduleScalarGen (Sl(O, U, d)).hom W a (qb.obj (G(V).obj x)) Z k) := by
            rw [hR4]
    exact hLfinal.trans hRfinal.symm

end HodgeAtoms.Stack
