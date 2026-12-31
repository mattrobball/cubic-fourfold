module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_chart_degree
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_connected_chart
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.preimage.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.def.stack_layer.stable_map_object_property.api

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

/-- Over a connected principal test a vertical ordinary stable family of
numerical class inc d comes from a mixed family with numerical class d. -/
theorem verticalConnectedPreimage (W : SmoothProjectiveComplexVariety)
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
            ∀ (R' : Over S) (w : R' ≅ R) (_ : ComplexPoint R')
              (ζ : MarkedMapObject V.structureMap R'.hom n),
              (degreeStableMapProperty V n c).prop ⟨op R'⟩ ζ →
              ∀ e : ζ.of.obj.curve.total ≅ z.val.fiber.obj.of.obj.curve.total,
                e.hom ≫ z.val.fiber.obj.of.obj.curve.toBase = ζ.of.obj.curve.toBase ≫ w.hom.left →
                ζ.of.obj.map ≫ pullback.fst V.structureMap R'.hom =
                  e.hom ≫ z.val.fiber.obj.of.obj.map ≫ pullback.fst Y.hom z.val.base.hom →
                ∃ b ∈ representedStableMapHomologyClasses W.over d,
                  c = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) b ∧
                  let M := stableMapEquivariantChowStack W T hT n b (𝟙 T)
                  let q := stackActionQuotientForget T M.stack M.action
                  ∀ (_ : IsSeparatedDMFiniteType (a.mixed q))
                    (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)),
                    IsNaturalMixedStableMap W T hT (𝟙 T) n b a Y cover Φ →
                    (Φ.app ⟨op A⟩).toFunctor.essImage z := by
  intro B V t f hcl inc hi he d c hc A hA z
  obtain ⟨Z,hZ⟩ := z
  change Z.base.left = A at hZ
  subst A
  intro R u hu R' w p ζ hz e hbase hmap
  have hst := stableMapObjectProperty_prop_iff.mp Z.fiber.property
  have : ConnectedSpace R.left := hA
  obtain ⟨b,x,hx,k,hk,hm,j,ju,jx,jy⟩ := verticalConnectedChart W ha u hu Z.fiber.obj hst
  have hb : c = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) b := by
    refine verticalChartDegree W h v w p u n x ζ (e ≪≫ k) ?_ j ju jx ?_ b c hx hz
    · rw [Iso.trans_hom,Category.assoc,hk,hbase]
    · rw [hmap,jy,Iso.trans_hom,Category.assoc]
  refine ⟨b,representedClass_of_inclusion W V f inc hi he d (p ≫ w.hom) x hx (hb ▸ hc),hb,?_⟩
  intro M q hM Φ hΦ
  have hsq := ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp ha).1.map (Over.forget S)
  obtain ⟨y,_,hy⟩ := naturalMixedStableMap_preimage W T n b hT (𝟙 T) (Or.inl rfl) a Y cover hsq hM Φ hΦ
    R u ⟨x,hx⟩ ⟨Z,rfl⟩ k (hk.trans (Category.comp_id _).symm)
    (fun l => (hm l).trans (Category.id_comp _).symm) j ju jx jy
  exact ⟨y,hy⟩

end HodgeAtoms
