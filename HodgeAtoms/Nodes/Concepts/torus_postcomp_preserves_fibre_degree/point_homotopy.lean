module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Topology.Homotopy.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility.api
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- Homotopic continuous maps induce the same map on integral singular homology. -/
theorem integralHomologyMap_eq_of_homotopic {X Y : TopCat.{0}} (n : ℕ) (f g : X ⟶ Y)
    (h : f.hom.Homotopic g.hom) :
    IntegralKronecker.integralHomologyMap n f = IntegralKronecker.integralHomologyMap n g := by
  obtain ⟨H⟩ := h
  rw [IntegralKronecker.integralHomologyMap_def, IntegralKronecker.integralHomologyMap_def]
  exact congrArg AddCommGrpCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := f) (g := g) H (AddCommGrpCat.of ℤ) n)

/-- If the complex points of a group scheme `G` over `Spec ℂ` form a path connected space, then for
every complex point `t` of `G` and every `f : X ⟶ Y` into a scheme with an action of `G`, the maps
`t • f` and `f` are homotopic on complex points. -/
@[blueprint "complex_point_translate_homotopic"]
theorem complexAnalytification_map_smul_homotopic
    {G X Y : Over (Spec (CommRingCat.of ℂ))} [GrpObj G] [ModObj G Y]
    [PathConnectedSpace (complexAnalytification.obj G)]
    (t : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ G) (f : X ⟶ Y) :
    (complexAnalytification.map
        (((Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) ≫ t) • f)).hom.Homotopic
      (complexAnalytification.map f).hom := by
  let p : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) := Over.homMk X.hom
  let o : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ G := 1
  have hG : PathConnectedSpace (ComplexPoint G) :=
    inferInstanceAs (PathConnectedSpace (complexAnalytification.obj G))
  let t' : ComplexPoint G := t
  let o' : ComplexPoint G := o
  let γ' : Path t' o' := PathConnectedSpace.somePath t' o'
  let F : C(unitInterval × ComplexPoint X, ComplexPoint Y) :=
    ⟨fun z => Point.map (γ[G, Y])
        ((analyticProductCompatibility G Y).symm (γ' z.1, Point.map f z.2)),
      (Point.continuous_map (γ[G, Y])).comp ((analyticProductCompatibility G Y).symm.continuous.comp
        ((γ'.continuous.comp continuous_fst).prodMk
          ((Point.continuous_map f).comp continuous_snd)))⟩
  have hF : ∀ (s : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ G) (x : ComplexPoint X),
      Point.map (γ[G, Y]) ((analyticProductCompatibility G Y).symm
        ((show ComplexPoint G from s), Point.map f x)) = Point.map ((p ≫ s) • f) x := by
    intro s x
    have h1 : (analyticProductCompatibility G Y).symm
        ((show ComplexPoint G from s), Point.map f x) =
        Point.map (lift (p ≫ s) f) x := by
      rw [Homeomorph.symm_apply_eq, analyticProductCompatibility_apply]
      refine Prod.ext ?_ ?_
      · change s = (x ≫ lift (p ≫ s) f) ≫ fst G Y
        rw [Category.assoc, lift_fst, ← Category.assoc]
        have : x ≫ p = 𝟙 _ := by
          apply Over.OverMorphism.ext
          exact Over.w x
        rw [this, Category.id_comp]
      · change x ≫ f = (x ≫ lift (p ≫ s) f) ≫ snd G Y
        rw [Category.assoc, lift_snd]
    rw [h1]
    change (x ≫ lift (p ≫ s) f) ≫ γ[G, Y] = x ≫ ((p ≫ s) • f)
    rw [Category.assoc, Hom.smul_def]
  refine ⟨⟨F, fun x => ?_, fun x => ?_⟩⟩
  · change Point.map (γ[G, Y]) ((analyticProductCompatibility G Y).symm
      (γ' 0, Point.map f x)) = Point.map ((p ≫ t) • f) x
    rw [γ'.source]
    exact hF t x
  · change Point.map (γ[G, Y]) ((analyticProductCompatibility G Y).symm
      (γ' 1, Point.map f x)) = Point.map f x
    rw [γ'.target]
    refine (hF o x).trans ?_
    have : p ≫ o = 1 := by simp [o, Hom.one_def]
    rw [this, one_smul]

end HodgeAtoms
