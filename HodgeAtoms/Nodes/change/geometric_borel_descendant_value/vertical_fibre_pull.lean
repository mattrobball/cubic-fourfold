module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_degree
import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.is_prestack

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Specializing a principal chart to a complex point computes the ordinary
integral class using any one fixed fibre of the Borel stage. -/
theorem markedMapPull_borelFibre {s : ℕ} {U X B : Over S} [MulAction ℂˣ (ComplexPoint X)]
    {Y : Over B.left} {π : U ⟶ B} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY)
    (v : ComplexPoint U) {R R' : Over S} (w : R'.left ⟶ R.left) [IsIso w]
    (p : ComplexPoint R) (q : ComplexPoint R') (hp : q.left ≫ w = p.left)
    (u : R ⟶ U) (n : ℕ) (ξ : MarkedMapObject X.hom R.hom n)
    (ζ : MarkedMapObject (Y.hom ≫ B.hom) R'.hom n)
    (e : ζ.of.obj.curve.total ≅ ξ.of.obj.curve.total)
    (he : e.hom ≫ ξ.of.obj.curve.toBase = ζ.of.obj.curve.toBase ≫ w)
    (j : ξ.of.obj.curve.total ⟶ (U ⊗ X).left)
    (hj₁ : j ≫ (fst U X).left = ξ.of.obj.curve.toBase ≫ u.left)
    (hj₂ : j ≫ (snd U X).left = ξ.of.obj.map ≫ pullback.fst _ _)
    (hj : ζ.of.obj.map ≫ pullback.fst _ _ = e.hom ≫ j ≫ cover.left) :
    let t : X ⟶ U := Over.homMk (X.hom ≫ v.left) (by rw [Category.assoc,v.w]; exact Category.comp_id _)
    let i := lift t (𝟙 X) ≫ cover
    markedMapFibreDegree Y.left (Y.hom ≫ B.hom) n
      ((markedMapPull (Y.hom ≫ B.hom) n q).obj ζ) =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i)
        (markedMapFibreDegree X.left X.hom n ((markedMapPull X.hom n p).obj ξ)) := by
  intro t i
  let m := pullback.map ζ.of.obj.curve.toBase q.left ξ.of.obj.curve.toBase p.left
    e.hom (𝟙 _) w he.symm (hp.trans (Category.id_comp _).symm)
  have hm : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e.hom := pullback.lift_fst _ _ _
  have hn : m ≫ pullback.snd _ _ = pullback.snd _ _ := by
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have : IsIso m := pullback.map_isIso ζ.of.obj.curve.toBase q.left ξ.of.obj.curve.toBase p.left
    e.hom (𝟙 _) w he.symm (hp.trans (Category.id_comp _).symm)
  let a := asIso m
  refine markedMapFibreDegree_borelFibre h (p ≫ u) v n
    ((markedMapPull X.hom n p).obj ξ) ((markedMapPull (Y.hom ≫ B.hom) n q).obj ζ)
    a hn (pullback.fst ξ.of.obj.curve.toBase p.left ≫ j) ?_
    ?_ ?_
  · change (_ ≫ j) ≫ _ = pullback.snd ξ.of.obj.curve.toBase p.left ≫ p.left ≫ u.left
    rw [Category.assoc, hj₁, pullback.condition_assoc]
  · exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) hj₂).trans
      (MarkedMapPrestack.pull_map_fst p ξ).symm)
  · refine (MarkedMapPrestack.pull_map_fst q ζ).trans ?_
    change pullback.fst _ _ ≫ ζ.of.obj.map ≫ _ = m ≫ (_ ≫ j) ≫ cover.left
    rw [hj, Category.assoc (pullback.fst _ _) j, ← Category.assoc m, hm, Category.assoc]

end HodgeAtoms
