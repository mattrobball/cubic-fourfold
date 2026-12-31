module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.lift_families

/-! # The universal curve presents marked families with a point -/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

open MarkedCurveSections

variable (S : Scheme.{0}) (n : ℕ)

set_option quotPrecheck false in
local notation "Fam" => (Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)

set_option quotPrecheck false in
local notation "Univ" => (((universalPrestableCurve.{0} n).over S).comp catULift.{1})

variable {S n}

/-- The section of a family with an extra section. -/
def universalSection (v : (Univ).CoGrothendieck) :
    yoneda.obj v.base.left ⟶ (familyOf (n := n) (T := v.base.left) v.fiber.obj).space.left.obj :=
  v.fiber.val.section_.hom

/-- An arrow of marked families respecting the extra sections, in the form used for the
elements of the functor of sections. -/
theorem universal_section_iff {T T' : Scheme.{0}} (f : T ⟶ T') (x : Curve n T) (y : Curve n T')
    (t : x.obj ⟶ (((markedCurveStack.{0} n).map f.op.toLoc).toFunctor).obj y.obj) :
    (sections n T).map t x.val = ((restrictCurve f.op n).obj y).val ↔
      x.val.section_.hom ≫ (familyHom t).left.hom ≫
          pullback.fst (familyOf y.obj).space.hom.hom (AlgSpace.ofScheme.map f).hom =
        yoneda.map f ≫ y.val.section_.hom := by
  let σ : SplitEpi (familyOf y.obj).space.hom.hom :=
    ⟨y.val.section_.hom, congrArg (·.hom) y.val.id⟩
  constructor
  · intro h
    have h1 : x.val.section_.hom ≫ (familyHom t).left.hom =
        (σ.pullback (AlgSpace.ofScheme.map f).hom).section_ :=
      congrArg (fun s => s.section_.hom) h
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
    exact σ.pullback_section_fst _
  · intro h
    apply SplitEpi.ext
    apply InducedCategory.hom_ext
    refine σ.eq_pullback_section _ (x.val.section_.hom ≫ (familyHom t).left.hom)
      ((Category.assoc _ _ _).trans h) ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (congrArg (·.hom) (Over.w (familyHom t)))).trans
      (congrArg (·.hom) x.val.id)

/-- The isomorphism of marked families under an arrow of families with an extra section. -/
def universalArrow {v v' : (Univ).CoGrothendieck} (a : v ⟶ v') :
    (v.fiber.obj : Family n v.base.left) ⟶
      (((markedCurveStack.{0} n).map a.base.left.op.toLoc).toFunctor).obj v'.fiber.obj :=
  a.fiber.down.hom

/-- The isomorphism of marked families under an arrow respects the extra sections. -/
theorem universalArrow_section {v v' : (Univ).CoGrothendieck} (a : v ⟶ v') :
    universalSection v ≫ (familyHom (universalArrow a)).left.hom ≫
        pullback.fst (familyOf v'.fiber.obj).space.hom.hom
          (AlgSpace.ofScheme.map a.base.left).hom =
      yoneda.map a.base.left ≫ universalSection v' :=
  (universal_section_iff a.base.left v.fiber v'.fiber (universalArrow a)).1 a.fiber.down.map_val

/-- An isomorphism of families is represented by an arrow with small morphism sets. -/
theorem exists_smallArrow {T : Scheme.{0}} {X Y : Family n T}
    (f : (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op T⟩)).obj X ⟶
      (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op T⟩)).obj Y) :
    ∃ r : X ⟶ Y, (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op T⟩)).map r = f :=
  Functor.map_surjective _ f

/-- The arrow with small morphism sets representing an isomorphism of families is unique. -/
theorem smallArrow_injective {T : Scheme.{0}} {X Y : Family n T} {r r' : X ⟶ Y}
    (h : (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op T⟩)).map r =
      (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op T⟩)).map r') : r = r' :=
  (equivShrink _).symm.injective h

/-- The arrow of families under an arrow of families with an extra section. -/
theorem universalProjection_map_fiber {v v' : (Univ).CoGrothendieck} (a : v ⟶ v') :
    ((Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n)).map a).fiber =
      (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op v.base.left⟩)).map
        (universalArrow a) :=
  (map_liftToFamilies_fiber ((universalPrestableCurve.{0} n).projectionOver S) a).trans
    (congrArg (fun t => (ShrinkHoms.inverse
      ((markedCurveFamilies.{0} n).obj ⟨op v.base.left⟩)).map t) (Category.comp_id _))

/-- The map of total spaces under an arrow of the underlying families. -/
theorem sliceFamiliesTotal_map_of_fiber {v v' : (Univ).CoGrothendieck}
    (t : (Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n)).obj v ⟶
      (Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n)).obj v')
    (r : v.fiber.obj ⟶ (((markedCurveStack.{0} n).map t.base.left.op.toLoc).toFunctor).obj
      v'.fiber.obj)
    (hr : t.fiber =
      (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op v.base.left⟩)).map r) :
    (sliceFamiliesTotal S n).map t = (familyHom r).left.hom ≫
      pullback.fst (familyOf v'.fiber.obj).space.hom.hom
        (AlgSpace.ofScheme.map t.base.left).hom :=
  congrArg (fun s => s.hom.iso.hom.1.left.hom ≫
    pullback.fst _ (AlgSpace.ofScheme.map t.base.left).hom) hr

/-- Arrows of families with an extra section respect the sections. -/
theorem universalSection_nat {v v' : (Univ).CoGrothendieck} (a : v ⟶ v') :
    universalSection v ≫ (sliceFamiliesTotal S n).map
        ((Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n)).map a) =
      yoneda.map a.base.left ≫ universalSection v' := by
  have h := sliceFamiliesTotal_map_of_fiber
    ((Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n)).map a) (universalArrow a)
    (universalProjection_map_fiber a)
  exact (congrArg (universalSection v ≫ ·) h).trans (universalArrow_section a)

/-- An arrow of families respecting the sections comes from exactly one arrow of families with
an extra section. -/
theorem universalSection_lift {v v' : (Univ).CoGrothendieck}
    (t : (Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n)).obj v ⟶
      (Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n)).obj v')
    (h : universalSection v ≫ (sliceFamiliesTotal S n).map t =
      yoneda.map t.base.left ≫ universalSection v') :
    ∃! a : v ⟶ v', (Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n)).map a = t := by
  obtain ⟨r, hr⟩ := exists_smallArrow (n := n) (T := v.base.left) (X := v.fiber.obj)
    (Y := (((markedCurveStack.{0} n).map t.base.left.op.toLoc).toFunctor).obj v'.fiber.obj) t.fiber
  have hv : (sections n v.base.left).map r v.fiber.val =
      ((restrictCurve t.base.left.op n).obj v'.fiber).val := by
    refine (universal_section_iff t.base.left v.fiber v'.fiber r).2 (Eq.trans ?_ h)
    exact congrArg (universalSection v ≫ ·) (sliceFamiliesTotal_map_of_fiber t r hr.symm).symm
  let a : v ⟶ v' := ⟨t.base, ULift.up ⟨r, hv⟩⟩
  refine ⟨a, ?_, ?_⟩
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine (universalProjection_map_fiber a).trans (hr.trans ?_)
    exact (Category.comp_id _).symm
  · intro b hb
    subst hb
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine ULift.down_injective (Functor.Elements.hom_ext ?_)
    refine smallArrow_injective (n := n) (T := v.base.left) ?_
    exact (universalProjection_map_fiber b).symm.trans hr.symm

/-- Every section of a restriction of a family arises from a family with an extra section. -/
theorem universalSection_exist (z : (Fam).CoGrothendieck) {T : Scheme.{0}}
    (q : yoneda.obj T ⟶ (sliceFamiliesTotal S n).obj z) :
    ∃ (v : (Univ).CoGrothendieck) (e : T ≅ v.base.left)
      (c : (Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n)).obj v ⟶ z),
      yoneda.map e.hom ≫ universalSection v ≫ (sliceFamiliesTotal S n).map c = q := by
  obtain ⟨p, hp⟩ := yoneda.map_surjective (q ≫ z.fiber.obj.of.space.hom.hom)
  let y : Family n T := (((markedCurveStack.{0} n).map p.op.toLoc).toFunctor).obj z.fiber
  let s : yoneda.obj T ⟶ (familyOf y).space.left.obj :=
    pullback.lift q (𝟙 _) (hp.symm.trans (Category.id_comp _).symm)
  let x : Curve n T := Functor.elementsMk _ y
    { section_ := InducedCategory.Hom.mk s
      id := InducedCategory.hom_ext (pullback.lift_snd _ _ _) }
  let v : (Univ).CoGrothendieck := ⟨Over.mk (p ≫ z.base.hom), x⟩
  let c : (Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n)).obj v ⟶ z :=
    ⟨Over.homMk p rfl, 𝟙 _⟩
  refine ⟨v, Iso.refl _, c, ?_⟩
  refine ((congrArg (· ≫ _) (yoneda.map_id _)).trans (Category.id_comp _)).trans ?_
  change s ≫ 𝟙 _ ≫ pullback.fst _ (AlgSpace.ofScheme.map p).hom = q
  exact (congrArg (s ≫ ·) (Category.id_comp _)).trans (pullback.lift_fst _ _ _)

variable (S n)

/-- The universal prestable curve presents the marked families with a section of their total
space. -/
theorem exists_universalCurve_sectionFamily :
    ∃ F : SectionFamily (Pseudofunctor.CoGrothendieck.map (sliceUniversalProjection S n))
        (sliceFamiliesBase S n) (sliceFamiliesTotal S n) (sliceFamiliesTotalBase S n),
      ∀ v, F.sec v = v.fiber.val.section_.hom := by
  refine ⟨{
    sec v := universalSection v
    over v := (congrArg (_ ≫ ·) (familiesTotalBase_app n _)).trans
      (congrArg (·.hom) v.fiber.val.id)
    nat a := universalSection_nat a
    lift t h := universalSection_lift t h
    exist z _ q := universalSection_exist z q }, fun v => ?_⟩
  rfl

end HodgeAtoms.Stack
