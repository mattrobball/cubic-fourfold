module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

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

/-- Restriction of a scalar multiple carries the transferred generator
to the transferred generator for the restricted scalar and section. -/
theorem quotientScalarRestriction_gen (hl : QuotientScalarLaws O d.hom L l)
    {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U))
    (x : sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom U)
    (W : Over V) (p : x.torsor.sheaf.obj.obj (op ((Over.map f).obj W))) :
    let F := QuotientObject.pullbackFunctor J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom f
    Sec((L.scalarRestriction f s).hom.app x, W) (Gen(U, s, x, (Over.map f).obj W, p)) =
      Gen(V, O.obj.map f.op s, F.obj x, W, p) := by
  intro F
  classical
  obtain ⟨ed, hed_gen, hed_rest⟩ := hl.restrictionLaw f s
  let pb : sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom U ⥤
      sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom V :=
    QuotientObject.pullbackFunctor J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom f
  have hLres : (L.scalarRestriction f s).hom.app x =
      pb.map ((l.chi U s).hom.app x) ≫ ed.hom.app x ≫
        (l.chi V (O.obj.map f.op s)).inv.app (pb.obj x) := by
    have h := hed_rest x
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
      Functor.leftUnitor_inv_app, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.map_id] at h
    have h' : (L.scalarRestriction f s).hom.app x ≫
        (l.chi V (O.obj.map f.op s)).hom.app (pb.obj x) =
        pb.map ((l.chi U s).hom.app x) ≫ ed.hom.app x := h
    calc (L.scalarRestriction f s).hom.app x
        = (L.scalarRestriction f s).hom.app x ≫
            ((l.chi V (O.obj.map f.op s)).hom.app (pb.obj x) ≫
              (l.chi V (O.obj.map f.op s)).inv.app (pb.obj x)) := by
          rw [Iso.hom_inv_id_app (l.chi V (O.obj.map f.op s)) (pb.obj x)]
          exact (Category.comp_id _).symm
      _ = ((L.scalarRestriction f s).hom.app x ≫
            (l.chi V (O.obj.map f.op s)).hom.app (pb.obj x)) ≫
            (l.chi V (O.obj.map f.op s)).inv.app (pb.obj x) := by rw [Category.assoc]
      _ = (pb.map ((l.chi U s).hom.app x) ≫ ed.hom.app x) ≫
            (l.chi V (O.obj.map f.op s)).inv.app (pb.obj x) := by rw [h']
      _ = pb.map ((l.chi U s).hom.app x) ≫ ed.hom.app x ≫
            (l.chi V (O.obj.map f.op s)).inv.app (pb.obj x) := by rw [Category.assoc]
  have hpb_sec : ∀ {a b : sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right
        (Arr(O, d)).hom U} (h : a ⟶ b) (Z0 : Over V)
      (z : (pb.obj a).torsor.sheaf.obj.obj (op Z0)),
      Sec(pb.map h, Z0) z = Sec(h, (Over.map f).obj Z0) z := by
    intro a b h Z0 z
    have h1 : ((pb.map h).toIso.hom.hom) =
        (J.overMapPullback (Type w) f).map h.toIso.hom.hom :=
      QuotientObject.pullbackFunctor_map_hom J (Arr(O, d)).left (Arr(O, d)).right
        (Arr(O, d)).hom f h
    change (((pb.map h).toIso.hom.hom).hom.app (op Z0)) z =
      h.toIso.hom.hom.hom.app (op ((Over.map f).obj Z0)) z
    rw [h1]
    simp only [CategoryTheory.Functor.sheafPushforwardContinuous_map_hom_app]
    rfl
  have hLchi : Sec(pb.map ((l.chi U s).hom.app x), W)
        (Gen(U, s, x, (Over.map f).obj W, p)) =
      moduleScalarGen d.hom U s x ((Over.map f).obj W) p := by
    rw [hpb_sec ((l.chi U s).hom.app x) W (Gen(U, s, x, (Over.map f).obj W, p))]
    change Sec((l.chi U s).inv.app x ≫ (l.chi U s).hom.app x, (Over.map f).obj W)
      (moduleScalarGen d.hom U s x ((Over.map f).obj W) p) = _
    rw [Iso.inv_hom_id_app (l.chi U s) x]
    rfl
  have hLed : Sec(ed.hom.app x, W)
        (moduleScalarGen d.hom U s x ((Over.map f).obj W) p) =
      moduleScalarGen d.hom V (O.obj.map f.op s) (pb.obj x) W p := by
    have hgen := hed_gen x W p
    have hgen' : Sec(ed.inv.app x, W)
        (moduleScalarGen d.hom V (O.obj.map f.op s) (pb.obj x) W p) =
        moduleScalarGen d.hom U s x ((Over.map f).obj W) p := hgen
    calc Sec(ed.hom.app x, W) (moduleScalarGen d.hom U s x ((Over.map f).obj W) p)
        = Sec(ed.hom.app x, W) (Sec(ed.inv.app x, W)
            (moduleScalarGen d.hom V (O.obj.map f.op s) (pb.obj x) W p)) := by
          rw [hgen']
      _ = moduleScalarGen d.hom V (O.obj.map f.op s) (pb.obj x) W p := by
          change Sec(ed.inv.app x ≫ ed.hom.app x, W)
            (moduleScalarGen d.hom V (O.obj.map f.op s) (pb.obj x) W p) = _
          rw [Iso.inv_hom_id_app ed x]
          rfl
  have hLres_apply : Sec((L.scalarRestriction f s).hom.app x, W)
        (Gen(U, s, x, (Over.map f).obj W, p)) =
      Gen(V, O.obj.map f.op s, pb.obj x, W, p) := by
    rw [hLres]
    change Sec((l.chi V (O.obj.map f.op s)).inv.app (pb.obj x), W)
      (Sec(ed.hom.app x, W) (Sec(pb.map ((l.chi U s).hom.app x), W)
        (Gen(U, s, x, (Over.map f).obj W, p)))) =
      Gen(V, O.obj.map f.op s, pb.obj x, W, p)
    rw [hLchi, hLed]
  exact hLres_apply

end HodgeAtoms.Stack
