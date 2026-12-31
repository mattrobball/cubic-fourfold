module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_chart_label
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_factor
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget stableMapEquivariantChowStack

/-- Every locally finite type test of the contracted ordinary component
is covered fppf locally by the mixed stacks of the corresponding classes. -/
theorem verticalMixedCoverage (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)] (hT : IsSplitTorusOver T)
    {s : ℕ} {r l : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 r l)
    {Y : Over a.pair.quotient.left}
    {cover : a.pair.torsorObject.E ⊗ W.over ⟶ (Over.map a.pair.quotient.hom).obj Y}
    {actU : (T).X ⊗ a.pair.torsorObject.E ⟶ a.pair.torsorObject.E}
    {actX : (T).X ⊗ W.over ⟶ W.over}
    (ha : IsAlgebraicAssociatedBundle actU actX a.pair.torsorObject.π Y cover)
    {coordinates : ComplexPoint a.pair.torsorObject.E ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint a.pair.quotient ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map a.pair.quotient.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint W.over) s}
    (h : BorelAssociatedBundleChart s a.pair.torsorObject.E W.over a.pair.quotient Y
      a.pair.torsorObject.π cover coordinates eB eY)
    [IsIntegral Y.left] [IsProjective (Y.hom ≫ a.pair.quotient.hom)]
    [Smooth (Y.hom ≫ a.pair.quotient.hom)] (v : ComplexPoint a.pair.torsorObject.E)
    [IsIntegral a.pair.quotient.left] [IsProjective a.pair.quotient.hom] [Smooth a.pair.quotient.hom]
    (n : ℕ) (i : Fin n) :
    let B := a.pair.quotient
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left, structureMap := Y.hom ≫ B.hom, smooth := inferInstance }
    letI : IsProper V.over.hom := inferInstanceAs (IsProper V.structureMap)
    let t : W.over ⟶ a.pair.torsorObject.E := Over.homMk (W.over.hom ≫ v.left)
      (by rw [Category.assoc,v.w]; exact Category.comp_id _)
    let f : W.over ⟶ V.over := lift t (𝟙 W.over) ≫ cover
    ∀ [IsClosedImmersion f.left]
      (inc : effectiveNumericalCurveClasses W.structureMap →+
        effectiveNumericalCurveClasses V.structureMap), Function.Injective inc →
      (∀ d : effectiveNumericalCurveClasses W.structureMap,
        properNumericalCurvePushforward f.left f.w d.val = (inc d).val) →
      ∀ (d : effectiveNumericalCurveClasses W.structureMap)
        (c : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)),
        c ∈ representedStableMapHomologyClasses V.over (inc d) →
        let p : V.over ⟶ B := Over.homMk Y.hom rfl
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map p) c = 0 →
        let D := degreeStableMapProperty V n c
        letI : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
        let Q := stableMapObjectProperty V.structureMap n
        let R := sliceExtension (stableMapSlicePseudofunctor Y.hom n)
        let I := {b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over) //
          b ∈ representedStableMapHomologyClasses W.over d ∧
          c = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) b}
          ∀ α : R ⟶ sliceExtension Q.fullsubcategory,
          (∀ (A : Scheme.{0}) (z : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).obj ⟨op A⟩),
            let w := (α.app ⟨op A⟩).toFunctor.obj z
            ∃ (g : w.val.base ≅ (Over.map B.hom).obj z.val.base)
              (e : w.val.fiber.obj.of.obj.curve.total ≅ z.val.fiber.obj.of.obj.curve.total),
              g.hom.left ≫ eqToHom z.property = eqToHom w.property ∧
              e.hom ≫ z.val.fiber.obj.of.obj.curve.toBase =
                w.val.fiber.obj.of.obj.curve.toBase ≫ g.hom.left ∧
              w.val.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap w.val.base.hom =
                e.hom ≫ z.val.fiber.obj.of.obj.map ≫ pullback.fst Y.hom z.val.base.hom) →
      (∀ (A : Scheme.{0}) (z : (sliceExtension Q.fullsubcategory).obj ⟨op A⟩),
        let ξ := z.val.fiber.obj.of.obj
        ∀ y : z.val.base.left ⟶ B.left, y ≫ B.hom = z.val.base.hom →
          ξ.map ≫ pullback.fst V.structureMap z.val.base.hom ≫ Y.hom = ξ.curve.toBase ≫ y →
          (α.app ⟨op A⟩).toFunctor.essImage z) →
          let j := sliceExtensionMap D.ι
          let m := α ≫ sliceExtensionMap Q.ι
          ∀ (A : Scheme.{0}) (x : (sliceExtension D.fullsubcategory).obj ⟨op A⟩),
            LocallyOfFiniteType (SliceExtension.g x) → ∀ t : A,
            ∃ (L : Scheme.{0}) (g : L ⟶ A) (v : L) (b : I) (z : R.obj ⟨op L⟩),
              g v = t ∧ Flat g ∧ LocallyOfFinitePresentation g ∧
              (let M := stableMapEquivariantChowStack W T hT n b.val (𝟙 T)
               let q := stackActionQuotientForget T M.stack M.action
               ∀ (_ : IsSeparatedDMFiniteType (a.mixed q))
                 (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ R),
                 IsNaturalMixedStableMap W T hT (𝟙 T) n b.val a Y cover Φ →
                 (Φ.app ⟨op L⟩).toFunctor.essImage z) ∧
              Nonempty ((m.app ⟨op L⟩).toFunctor.obj z ≅ (j.app ⟨op L⟩).toFunctor.obj
                (((sliceExtension D.fullsubcategory).map g.op.toLoc).toFunctor.obj x)) := by
  intro B V t f hcl inc hi he d c hc p hp D Q R I α hα him j m A x hx t₀
  let hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
  let B' : SmoothProjectiveComplexVariety :=
    { scheme := B.left, structureMap := B.hom, smooth := inferInstance }
  have hs (L : Scheme.{0}) (z : R.obj ⟨op L⟩) :
      SliceExtension.g ((α.app ⟨op L⟩).toFunctor.obj z) = SliceExtension.g z ≫ B.hom := by
    let w := (α.app ⟨op L⟩).toFunctor.obj z
    obtain ⟨g,_,hg,_,_⟩ := hα L z
    apply (cancel_epi (eqToHom w.property)).mp
    rw [eqToHom_comp_sliceExtension_g,← hg,Category.assoc,← Category.assoc (eqToHom z.property),
      eqToHom_comp_sliceExtension_g]
    exact g.hom.w.symm
  have := a.pair.torsorObject.isTorsor.isFlat
  have := a.pair.torsorObject.isTorsor.isSurjective
  have := a.pair.torsorObject.isTorsor.locallyOfFinitePresentation
  obtain ⟨L,g,v',z,u,hv,fl,fp,hL,hu,⟨pt⟩,⟨l⟩⟩ :=
    verticalContractedPreimage B' Y a.pair.torsorObject.π n α hs him c hp A x hx t₀
  obtain ⟨k,e,_,hk,hm⟩ := hα L z
  obtain ⟨b,hb,eq,pre⟩ := verticalChartLabel W hT a ha h v n i inc hi he d c hc L z u hu pt
    ((α.app ⟨op L⟩).toFunctor.obj z) (((sliceExtension D.fullsubcategory).map g.op.toLoc).toFunctor.obj x)
    l k e hk hm
  let β : I := ⟨b,hb,eq⟩
  exact ⟨L,g,v',β,z,hv,fl,fp,pre,⟨l⟩⟩

end HodgeAtoms
