module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_vertical_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
import HodgeAtoms.Nodes.def.concept.gw.marked_map_fibre_degree_eq_of_source_curve_iso
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.point_homotopy

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The principal-cover formula for a mixed map determines its ordinary
integral class using any one fixed fibre of the Borel stage. -/
theorem markedMapFibreDegree_borelFibre {s : ℕ} {U X B : Over S} [MulAction ℂˣ (ComplexPoint X)]
    {Y : Over B.left} {π : U ⟶ B} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY)
    (u v : ComplexPoint U) (n : ℕ)
    (ξ : MarkedMapObject X.hom (𝟙 S) n)
    (ζ : MarkedMapObject (Y.hom ≫ B.hom) (𝟙 S) n)
    (e : ζ.of.obj.curve.total ≅ ξ.of.obj.curve.total)
    (he : e.hom ≫ ξ.of.obj.curve.toBase = ζ.of.obj.curve.toBase)
    (j : ξ.of.obj.curve.total ⟶ (U ⊗ X).left)
    (hj₁ : j ≫ (fst U X).left = ξ.of.obj.curve.toBase ≫ u.left)
    (hj₂ : j ≫ (snd U X).left = ξ.of.obj.map ≫ pullback.fst _ _)
    (hj : ζ.of.obj.map ≫ pullback.fst _ _ = e.hom ≫ j ≫ cover.left) :
    let p := fun w : ComplexPoint U => (Over.homMk (X.hom ≫ w.left) (by
      rw [Category.assoc, w.w]; exact Category.comp_id _) : X ⟶ U)
    let i := fun w => lift (p w) (𝟙 X) ≫ cover
    markedMapFibreDegree Y.left (Y.hom ≫ B.hom) n ζ =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i v))
        (markedMapFibreDegree X.left X.hom n ξ) := by
  intro p i
  have ht := integralHomologyMap_eq_of_homotopic 2 (complexAnalytification.map (i u))
    (complexAnalytification.map (i v)) (borelFibre_homotopic h u v)
  rw [← ht]
  let b := Y.hom ≫ B.hom
  have hw : (i u).left ≫ b = X.hom := (i u).w
  let θ : pullback X.hom (𝟙 S) ⟶ pullback b (𝟙 S) :=
    pullback.lift (pullback.fst _ _ ≫ (i u).left) (pullback.snd _ _)
      (by rw [Category.assoc, hw, pullback.condition])
  have hs : θ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hf : θ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (i u).left := pullback.lift_fst _ _ _
  let η : MarkedMapObject b (𝟙 S) n :=
    ⟨⟨(PrestableMap.postcompFunctor (n := n) θ hs).obj ξ.of.obj, ξ.of.property⟩⟩
  refine Eq.trans ?_ (markedMapFibreDegree_postcomp_hom X.hom b (i u).left hw θ hs hf n ξ)
  refine markedMapFibreDegree_eq_of_source_curve_iso Y.left b n n (η := ζ) (η' := η)
    (Over.isoMk e he) ?_
  apply Over.OverMorphism.ext
  change e.hom ≫ (ξ.of.obj.map ≫ θ) ≫ pullback.fst b (𝟙 S) = ζ.of.obj.map ≫ pullback.fst _ _
  rw [Category.assoc, hf, hj]
  have hr : IsPullback (snd U X).left (fst U X).left X.hom U.hom :=
    (IsPullback.of_hasPullback U.hom X.hom).flip
  have hk : ξ.of.obj.map ≫ pullback.fst _ _ ≫ (lift (p u) (𝟙 X)).left = j := by
    apply hr.hom_ext
    · rw [Category.assoc, Category.assoc, hj₂,
        show (lift (p u) (𝟙 X)).left ≫ (snd U X).left = 𝟙 X.left from
          congrArg (fun k : X ⟶ X => k.left) (lift_snd (p u) (𝟙 X)), Category.comp_id]
    · rw [Category.assoc, Category.assoc, hj₁,
        show (lift (p u) (𝟙 X)).left ≫ (fst U X).left = X.hom ≫ u.left from
          congrArg (fun k : X ⟶ U => k.left) (lift_fst (p u) (𝟙 X)),
        ← Category.assoc (pullback.fst _ _), pullback.condition, Category.comp_id,
        ← Category.assoc, ξ.of.obj.w]
  rw [← hk]
  simp only [Category.assoc]
  rfl

end HodgeAtoms
