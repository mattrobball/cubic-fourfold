module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_glue_full
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_family
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

set_option quotPrecheck false
local notation "obj(" X "," T ")" => (StackOver.X X).toSchPseudofunctor.obj ⟨op T⟩
local notation "app(" f "," T ")" => (Pseudofunctor.StrongTrans.app (Over.Hom.left f) ⟨op T⟩).toFunctor
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
set_option quotPrecheck false in
local notation "inc(" X "," T ")" => Pseudofunctor.CoGrothendieck.ι (StackOver.X X).toSchPseudofunctor T

/-- Postcomposition along a closed embedding of targets is fully faithful on every fibre of the stable-map stack. -/
theorem qrrPostcompFull {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left]
    {n : ℕ} {β : H₂(F)} {d : H₂(A)} {p : StackOver.Hom M(F,n,β) M(A,n,d)}
    (hp : QrrFlowGRRPostcomp j p) (T : Scheme.{0}) :
    app(p,T).Full ∧ app(p,T).Faithful := by
  obtain ⟨c, b, hbB, htoB, hmark, hmap, hnat⟩ := (qrrFlowGRRPostcomp_iff j p).mp hp
  haveI : Mono j.left :=
    (Iff.mp (AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono j.left) inferInstance).2
  haveI : (stableMapFamily F n β).Full := (qrrStableMapFamilyFullyFaithful F n β).1
  haveI : (stableMapFamily F n β).Faithful := (qrrStableMapFamilyFullyFaithful F n β).2
  constructor
  · constructor
    intro x y h
    obtain ⟨f, hf, he⟩ := (qrrVerticalHom A p T x y).2.2.2 h
    obtain ⟨hcartPB, hcartMark, hcartMap⟩ := markedMapCurveMap_cartesian f.hom
    have hbw_inv_hom : (b (inc(M(F,n,β),T).obj y)).inv.left ≫
        (b (inc(M(F,n,β),T).obj y)).hom.left = 𝟙 _ :=
      congrArg (·.left) (b (inc(M(F,n,β),T).obj y)).inv_hom_id
    have hbw_hom_inv : (b (inc(M(F,n,β),T).obj y)).hom.left ≫
        (b (inc(M(F,n,β),T).obj y)).inv.left = 𝟙 _ :=
      congrArg (·.left) (b (inc(M(F,n,β),T).obj y)).hom_inv_id
    have sq3w : (c (inc(M(F,n,β),T).obj y)).inv ≫
        ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.toBase =
        (fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.toBase ≫
        (b (inc(M(F,n,β),T).obj y)).inv.left := by
      apply (cancel_epi (c (inc(M(F,n,β),T).obj y)).hom).mp
      calc (c (inc(M(F,n,β),T).obj y)).hom ≫ ((c (inc(M(F,n,β),T).obj y)).inv ≫
            ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.toBase)
          = ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.toBase := by
            rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        _ = (c (inc(M(F,n,β),T).obj y)).hom ≫
            ((fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.toBase ≫
            (b (inc(M(F,n,β),T).obj y)).inv.left) := by
            rw [← Category.assoc, htoB (inc(M(F,n,β),T).obj y), Category.assoc, hbw_hom_inv,
              Category.comp_id]
    haveI : IsIso (b (inc(M(F,n,β),T).obj y)).inv.left :=
      ⟨⟨(b (inc(M(F,n,β),T).obj y)).hom.left, hbw_inv_hom, hbw_hom_inv⟩⟩
    haveI : IsIso (b (inc(M(F,n,β),T).obj y)).hom.left :=
      ⟨⟨(b (inc(M(F,n,β),T).obj y)).inv.left, hbw_hom_inv, hbw_inv_hom⟩⟩
    haveI : IsIso (b (inc(M(F,n,β),T).obj x)).hom.left :=
      ⟨⟨(b (inc(M(F,n,β),T).obj x)).inv.left,
        congrArg (·.left) (b (inc(M(F,n,β),T).obj x)).hom_inv_id,
        congrArg (·.left) (b (inc(M(F,n,β),T).obj x)).inv_hom_id⟩⟩
    have sq1 := IsPullback.of_horiz_isIso
      ⟨htoB (inc(M(F,n,β),T).obj x)⟩
    have sq3 := IsPullback.of_horiz_isIso ⟨sq3w⟩
    have hbPB : IsPullback
        ((c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
          (c (inc(M(F,n,β),T).obj y)).inv)
        ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj x)).fiber.of.obj.curve.toBase
        ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.toBase
        ((b (inc(M(F,n,β),T).obj x)).hom ≫ f.hom.base ≫
          (b (inc(M(F,n,β),T).obj y)).inv).left := by
      have h0 := (sq1.paste_horiz hcartPB).paste_horiz sq3
      simp only [Category.assoc] at h0
      exact h0
    have key : ∀ i, (fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.marking i ≫
        (c (inc(M(F,n,β),T).obj y)).inv =
        (b (inc(M(F,n,β),T).obj y)).inv.left ≫
        ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.marking i := by
      intro i
      apply (cancel_mono (c (inc(M(F,n,β),T).obj y)).hom).mp
      calc ((fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.marking i ≫
            (c (inc(M(F,n,β),T).obj y)).inv) ≫ (c (inc(M(F,n,β),T).obj y)).hom
          = (fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.marking i := by
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = ((b (inc(M(F,n,β),T).obj y)).inv.left ≫
            (b (inc(M(F,n,β),T).obj y)).hom.left) ≫
            (fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.marking i := by
            rw [hbw_inv_hom, Category.id_comp]
        _ = ((b (inc(M(F,n,β),T).obj y)).inv.left ≫
            ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.marking i) ≫
            (c (inc(M(F,n,β),T).obj y)).hom := by
            rw [Category.assoc, Category.assoc, ← hmark (inc(M(F,n,β),T).obj y) i]
    have hm : ∀ i, ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj
        x)).fiber.of.obj.curve.marking i ≫
        ((c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
          (c (inc(M(F,n,β),T).obj y)).inv) =
        ((b (inc(M(F,n,β),T).obj x)).hom ≫ f.hom.base ≫
          (b (inc(M(F,n,β),T).obj y)).inv).left ≫
        ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.marking i := by
      intro i
      calc ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj
            x)).fiber.of.obj.curve.marking i ≫
            ((c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
              (c (inc(M(F,n,β),T).obj y)).inv)
          = (((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj
              x)).fiber.of.obj.curve.marking i ≫ (c (inc(M(F,n,β),T).obj x)).hom) ≫
            markedMapCurveMap f.hom ≫ (c (inc(M(F,n,β),T).obj y)).inv := by
            simp only [Category.assoc]
        _ = (((b (inc(M(F,n,β),T).obj x)).hom.left ≫
              (fam(p,A,n,d).obj (inc(M(F,n,β),T).obj x)).fiber.of.obj.curve.marking i) ≫
            markedMapCurveMap f.hom) ≫ (c (inc(M(F,n,β),T).obj y)).inv := by
            rw [hmark (inc(M(F,n,β),T).obj x) i]
            simp only [Category.assoc]
        _ = ((b (inc(M(F,n,β),T).obj x)).hom.left ≫
              (f.hom.base.left ≫
              (fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.marking i)) ≫
            (c (inc(M(F,n,β),T).obj y)).inv := by
            rw [Category.assoc ((b (inc(M(F,n,β),T).obj x)).hom.left ≫
                  (fam(p,A,n,d).obj (inc(M(F,n,β),T).obj
                    x)).fiber.of.obj.curve.marking i) (markedMapCurveMap f.hom)
                (c (inc(M(F,n,β),T).obj y)).inv,
              Category.assoc (b (inc(M(F,n,β),T).obj x)).hom.left
                ((fam(p,A,n,d).obj (inc(M(F,n,β),T).obj x)).fiber.of.obj.curve.marking i)
                (markedMapCurveMap f.hom ≫ (c (inc(M(F,n,β),T).obj y)).inv),
              ← Category.assoc
                ((fam(p,A,n,d).obj (inc(M(F,n,β),T).obj x)).fiber.of.obj.curve.marking i)
                (markedMapCurveMap f.hom) (c (inc(M(F,n,β),T).obj y)).inv,
              hcartMark i]
            simp only [Category.assoc]
        _ = (b (inc(M(F,n,β),T).obj x)).hom.left ≫ f.hom.base.left ≫
            ((fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.marking i ≫
              (c (inc(M(F,n,β),T).obj y)).inv) := by simp only [Category.assoc]
        _ = (b (inc(M(F,n,β),T).obj x)).hom.left ≫ f.hom.base.left ≫
            ((b (inc(M(F,n,β),T).obj y)).inv.left ≫
              ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj
                y)).fiber.of.obj.curve.marking i) := by rw [key i]
        _ = ((b (inc(M(F,n,β),T).obj x)).hom ≫ f.hom.base ≫
              (b (inc(M(F,n,β),T).obj y)).inv).left ≫
            ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.curve.marking i := by
            show (b (inc(M(F,n,β),T).obj x)).hom.left ≫ f.hom.base.left ≫
                ((b (inc(M(F,n,β),T).obj y)).inv.left ≫
                  ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj
                    y)).fiber.of.obj.curve.marking i) =
              ((b (inc(M(F,n,β),T).obj x)).hom.left ≫
                (f.hom.base.left ≫ (b (inc(M(F,n,β),T).obj y)).inv.left)) ≫
                ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj
                  y)).fiber.of.obj.curve.marking i
            simp only [Category.assoc]
    have hfmap : ((c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
        (c (inc(M(F,n,β),T).obj y)).inv) ≫
        ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.map ≫
        pullback.fst F.structureMap
          ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).base.hom =
        ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj x)).fiber.of.obj.map ≫
        pullback.fst F.structureMap
          ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj x)).base.hom := by
      apply (cancel_mono j.left).mp
      calc (((c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
              (c (inc(M(F,n,β),T).obj y)).inv) ≫
            ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.map ≫
            pullback.fst F.structureMap
              ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).base.hom) ≫ j.left
          = (c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
            (c (inc(M(F,n,β),T).obj y)).inv ≫
            ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.map ≫
            pullback.fst F.structureMap
              ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj y)).base.hom ≫ j.left := by
            simp only [Category.assoc]
        _ = (c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
            (c (inc(M(F,n,β),T).obj y)).inv ≫
            ((c (inc(M(F,n,β),T).obj y)).hom ≫
              (fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.map ≫
              pullback.fst A.structureMap
                ((fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).base.hom)) := by
            rw [← hmap (inc(M(F,n,β),T).obj y)]
        _ = (c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
            ((c (inc(M(F,n,β),T).obj y)).inv ≫ (c (inc(M(F,n,β),T).obj y)).hom) ≫
            (fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.map ≫
            pullback.fst A.structureMap
              ((fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).base.hom) := by
            simp only [Category.assoc]
        _ = (c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
            (fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).fiber.of.obj.map ≫
            pullback.fst A.structureMap
              ((fam(p,A,n,d).obj (inc(M(F,n,β),T).obj y)).base.hom) := by
            rw [Iso.inv_hom_id, Category.id_comp]
        _ = (c (inc(M(F,n,β),T).obj x)).hom ≫
            ((fam(p,A,n,d).obj (inc(M(F,n,β),T).obj x)).fiber.of.obj.map ≫
              pullback.fst A.structureMap
                ((fam(p,A,n,d).obj (inc(M(F,n,β),T).obj x)).base.hom)) := by
            rw [hcartMap]
        _ = (((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj x)).fiber.of.obj.map ≫
            pullback.fst F.structureMap
              ((stableMapFamily F n β).obj (inc(M(F,n,β),T).obj x)).base.hom) ≫ j.left := by
            rw [Category.assoc, hmap (inc(M(F,n,β),T).obj x)]
    obtain ⟨g, hg_base, hg_curve⟩ := markedMapCurveMap_exists
      ((b (inc(M(F,n,β),T).obj x)).hom ≫ f.hom.base ≫ (b (inc(M(F,n,β),T).obj y)).inv)
      ((c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
        (c (inc(M(F,n,β),T).obj y)).inv) hbPB hm hfmap
    have hgvert : ∃ e, g.base.left = eqToHom e := by
      obtain ⟨e, he⟩ := qrrVerticalBase (b (inc(M(F,n,β),T).obj x))
        (b (inc(M(F,n,β),T).obj y)) f.hom.base (hbB (inc(M(F,n,β),T).obj x))
        (hbB (inc(M(F,n,β),T).obj y)) hf
      exact ⟨e, by rw [hg_base]; exact he⟩
    obtain ⟨t, ht⟩ := (qrrFamilyVertical F n β T x y).2.2 g hgvert
    have ht' : (stableMapFamily F n β).map (inc(M(F,n,β),T).map t) = g := ht
    refine ⟨t, ?_⟩
    apply he t
    apply markedMapCurveMap_ext
    · apply Over.OverMorphism.ext
      exact ((qrrVerticalHom A p T x y).1 t).choose_spec.trans hf.choose_spec.symm
    · apply (cancel_epi (c (inc(M(F,n,β),T).obj x)).hom).mp
      calc (c (inc(M(F,n,β),T).obj x)).hom ≫
            markedMapCurveMap (fam(p,A,n,d).map (inc(M(F,n,β),T).map t))
          = markedMapCurveMap
              ((stableMapFamily F n β).map (inc(M(F,n,β),T).map t)) ≫
            (c (inc(M(F,n,β),T).obj y)).hom :=
            hnat (inc(M(F,n,β),T).obj x) (inc(M(F,n,β),T).obj y)
              (inc(M(F,n,β),T).map t)
        _ = markedMapCurveMap g ≫ (c (inc(M(F,n,β),T).obj y)).hom := by rw [ht']
        _ = ((c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom ≫
            (c (inc(M(F,n,β),T).obj y)).inv) ≫ (c (inc(M(F,n,β),T).obj y)).hom := by
            rw [hg_curve]
        _ = (c (inc(M(F,n,β),T).obj x)).hom ≫ markedMapCurveMap f.hom := by
            rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · constructor
    intro x y s t hst
    have hm := ((qrrVerticalHom A p T x y).2.1 s t).mpr hst
    dsimp only at hm
    have hcurve : markedMapCurveMap
        ((inc(M(F,n,β),T) ⋙ stableMapFamily F n β).map s) =
        markedMapCurveMap
        ((inc(M(F,n,β),T) ⋙ stableMapFamily F n β).map t) := by
      apply (cancel_mono (c (inc(M(F,n,β),T).obj y)).hom).mp
      calc markedMapCurveMap
            ((stableMapFamily F n β).map (inc(M(F,n,β),T).map s)) ≫
            (c (inc(M(F,n,β),T).obj y)).hom
          = (c (inc(M(F,n,β),T).obj x)).hom ≫
            markedMapCurveMap (fam(p,A,n,d).map (inc(M(F,n,β),T).map s)) :=
            (hnat (inc(M(F,n,β),T).obj x) (inc(M(F,n,β),T).obj y)
              (inc(M(F,n,β),T).map s)).symm
        _ = (c (inc(M(F,n,β),T).obj x)).hom ≫
            markedMapCurveMap (fam(p,A,n,d).map (inc(M(F,n,β),T).map t)) := by rw [hm]
        _ = markedMapCurveMap
              ((stableMapFamily F n β).map (inc(M(F,n,β),T).map t)) ≫
            (c (inc(M(F,n,β),T).obj y)).hom :=
            hnat (inc(M(F,n,β),T).obj x) (inc(M(F,n,β),T).obj y)
              (inc(M(F,n,β),T).map t)
    have hbase : ((inc(M(F,n,β),T) ⋙ stableMapFamily F n β).map s).base =
        ((inc(M(F,n,β),T) ⋙ stableMapFamily F n β).map t).base := by
      apply Over.OverMorphism.ext
      exact ((qrrFamilyVertical F n β T x y).2.1 s).choose_spec.trans
        ((qrrFamilyVertical F n β T x y).2.1 t).choose_spec.symm
    exact (qrrFamilyVertical F n β T x y).1 (markedMapCurveMap_ext hbase hcurve)

end HodgeAtoms
