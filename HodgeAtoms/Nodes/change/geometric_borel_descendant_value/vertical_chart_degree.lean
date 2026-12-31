module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fibre_pull
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_recover_degree

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Specializing a principal chart to a complex point computes the ordinary
integral class using any one fixed fibre of the Borel stage. -/
theorem verticalChartDegree (W : SmoothProjectiveComplexVariety) {s : ℕ} {U B : Over S} [MulAction ℂˣ (ComplexPoint W.over)]
    {Y : Over B.left} {π : U ⟶ B} {cover : U ⊗ W.over ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint W.over) s}
    (h : BorelAssociatedBundleChart s U W.over B Y π cover coordinates eB eY)
    [IsIntegral Y.left] [IsProjective (Y.hom ≫ B.hom)] [Smooth (Y.hom ≫ B.hom)]
    (v : ComplexPoint U) {R R' : Over S} (w : R' ≅ R)
    (q : ComplexPoint R')
    (u : R ⟶ U) (n : ℕ) (ξ : MarkedMapObject W.structureMap R.hom n)
    (ζ : MarkedMapObject (Y.hom ≫ B.hom) R'.hom n)
    (e : ζ.of.obj.curve.total ≅ ξ.of.obj.curve.total)
    (he : e.hom ≫ ξ.of.obj.curve.toBase = ζ.of.obj.curve.toBase ≫ w.hom.left)
    (j : ξ.of.obj.curve.total ⟶ (U ⊗ W.over).left)
    (hj₁ : j ≫ (fst U W.over).left = ξ.of.obj.curve.toBase ≫ u.left)
    (hj₂ : j ≫ (snd U W.over).left = ξ.of.obj.map ≫ pullback.fst _ _)
    (hj : ζ.of.obj.map ≫ pullback.fst _ _ = e.hom ≫ j ≫ cover.left) :
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left, structureMap := Y.hom ≫ B.hom, smooth := inferInstance }
    let t : W.over ⟶ U := Over.homMk (W.over.hom ≫ v.left) (by rw [Category.assoc,v.w]; exact Category.comp_id _)
    let i := lift t (𝟙 W.over) ≫ cover
    ∀ (d : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over))
      (c : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)),
      (degreeStableMapProperty W n d).prop ⟨Opposite.op R⟩ ξ →
      (degreeStableMapProperty V n c).prop ⟨Opposite.op R'⟩ ζ →
      c = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) d := by
  intro V t i d c hx hz
  have : IsIso w.hom.left := (Over.forget S).map_isIso w.hom
  refine (degreeStableMapProperty_fibreDegree V q ζ hz).symm.trans ?_
  refine (markedMapPull_borelFibre h v w.hom.left (q ≫ w.hom) q rfl u n ξ ζ e he j hj₁ hj₂ hj).trans ?_
  exact congrArg (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i))
    (degreeStableMapProperty_fibreDegree W (q ≫ w.hom) ξ hx)

end HodgeAtoms
