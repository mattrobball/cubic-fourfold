module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_connected_preimage
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_contracted_preimage
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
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
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget

/-- The underlying marked-map comparison on a connected principal chart
determines a represented degree and gives a mixed preimage at that degree. -/
theorem verticalChartLabel (W : SmoothProjectiveComplexVariety)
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
        ∀ (A : Scheme.{0}) [ConnectedSpace A]
          (z : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).obj ⟨op A⟩),
          let R := (Over.map B.hom).obj z.val.base
          ∀ (u : R ⟶ a.pair.torsorObject.E),
            z.val.base.hom = u.left ≫ a.pair.torsorObject.π.left →
            ComplexPoint R →
            let Q := stableMapObjectProperty V.structureMap n
            let D := degreeStableMapProperty V n c
            letI : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
            ∀ (w : (sliceExtension Q.fullsubcategory).obj ⟨op A⟩)
              (x : (sliceExtension D.fullsubcategory).obj ⟨op A⟩),
              (((sliceExtensionMap Q.ι).app ⟨op A⟩).toFunctor.obj w ≅
                ((sliceExtensionMap D.ι).app ⟨op A⟩).toFunctor.obj x) →
              ∀ (g : w.val.base ≅ R)
                (e : w.val.fiber.obj.of.obj.curve.total ≅ z.val.fiber.obj.of.obj.curve.total),
                e.hom ≫ z.val.fiber.obj.of.obj.curve.toBase =
                  w.val.fiber.obj.of.obj.curve.toBase ≫ g.hom.left →
                w.val.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap w.val.base.hom =
                  e.hom ≫ z.val.fiber.obj.of.obj.map ≫ pullback.fst Y.hom z.val.base.hom →
                ∃ b ∈ representedStableMapHomologyClasses W.over d,
                  c = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) b ∧
                  let M := stableMapEquivariantChowStack W T hT n b (𝟙 T)
                  let q := stackActionQuotientForget T M.stack M.action
                  ∀ (_ : IsSeparatedDMFiniteType (a.mixed q))
                    (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)),
                    IsNaturalMixedStableMap W T hT (𝟙 T) n b a Y cover Φ →
                    (Φ.app ⟨op A⟩).toFunctor.essImage z := by
  intro B V t f hcl inc hi he d c hc A hA z R u hu pt Q D w x l g e hg hm
  let hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
  have hw : D.prop ⟨op w.val.base⟩ w.val.fiber.obj := by
    have hmem : ((sliceExtensionMap D.ι).app ⟨op A⟩).toFunctor.essImage
        (((sliceExtensionMap Q.ι).app ⟨op A⟩).toFunctor.obj w) := ⟨x,⟨l.symm⟩⟩
    suffices ∀ y : (totalProj Q.fullsubcategory).Fiber A,
        ((sliceExtensionMap D.ι).app ⟨op A⟩).toFunctor.essImage
          (((sliceExtensionMap Q.ι).app ⟨op A⟩).toFunctor.obj y) →
        D.prop ⟨op y.val.base⟩ y.val.fiber.obj from this w hmem
    rintro ⟨⟨⟨L,⟨⟨⟩⟩,s⟩,ξ⟩,hL⟩ hξ
    change L = A at hL
    subst L
    change ((sliceExtensionMap D.ι).app ⟨op A⟩).toFunctor.essImage
      (((sliceExtensionMap Q.ι).app ⟨op A⟩).toFunctor.obj
        ((inclFibre (F := Q.fullsubcategory) A s).obj ξ)) at hξ
    rw [sliceMap_obj_inclFibre_eq,sliceExtensionMap_essImage] at hξ
    obtain ⟨b,⟨k⟩⟩ := hξ
    exact (degreeStableMapProperty_closedUnderIso V n c ⟨op (Over.mk s)⟩).of_iso k b.property
  exact verticalConnectedPreimage W hT a ha h v n i inc hi he d c hc A z u hu w.val.base g
    (pt ≫ g.inv) w.val.fiber.obj hw e hg hm

end HodgeAtoms
