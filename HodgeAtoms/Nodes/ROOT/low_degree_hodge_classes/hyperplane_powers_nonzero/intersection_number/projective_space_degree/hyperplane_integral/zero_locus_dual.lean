module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization
import HodgeAtoms.Nodes.change.euler_zero_locus_cap_pushforward_rank_two

public section

open AlgebraicTopology Bundle CategoryTheory MonoidalCategory TauCeti

namespace HodgeAtoms

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)
local notation "Z" => ModuleCat.of ℤ (ULift ℤ : Type)

/-- The complex-oriented Euler class of the analytic twist `O(1)` capped with the
fundamental class is the pushforward of the complex-oriented coordinate hyperplane,
the zero locus of the last homogeneous coordinate section. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual"]
theorem projectiveHyperplaneEulerCapFundamentalClass (n : ℕ) :
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := n + 1) 1
    let e := complexEulerClass ℂ V.Fiber (r := 0) (by simp)
    let cap := (TopCat.of (CP (n + 1))).singularCap ℤ (ρ_ Z).inv (ρ_ Z).hom
      2 (2 * n) (2 * (n + 1)) (by omega)
    let f := Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2))
    let hf : Function.Injective f := by
      intro v w h
      funext i
      have hi := congrFun h i.castSucc
      change Function.extend Fin.castSucc v 0 i.castSucc =
        Function.extend Fin.castSucc w 0 i.castSucc at hi
      rwa [Function.Injective.extend_apply (Fin.castSucc_injective _),
        Function.Injective.extend_apply (Fin.castSucc_injective _)] at hi
    let j : C(CP n, CP (n + 1)) :=
      ⟨Projectivization.map f hf, (Projectivization.contMDiff_map f hf 0).continuous⟩
    (cap e).hom (projectiveComplexFundamentalClass (n + 1)) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n)).obj Z).map
        (TopCat.ofHom j)).hom (projectiveComplexFundamentalClass n) := by
  intro V e cap f hf j
  let _ : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
  have : ∀ x, FiniteDimensional ℝ (V.Fiber x) := fun _ =>
    inferInstanceAs (FiniteDimensional ℝ ℂ)
  obtain ⟨cM, mM, bM, oSmoothM, s, hreg, Y, hY, cY, mY, cptY, iEmb, hi, hKer, oSmoothY,
    hNormalFirst, oY, hYPos, hYZero, hfundM, hfundY⟩ := projectiveHyperplaneRealRealization n
  have key := eulerZeroLocusCapPushforward_rankTwo (n := 2 * (n + 1)) (by omega) oSmoothM
    (VectorBundleOrientation.reindex (finCongr (by simp))
      (VectorBundleOrientation.complex ℂ V.Fiber))
    Complex.finrank_real_complex s hreg Y hY iEmb hi hKer oSmoothY hNormalFirst oY hYPos hYZero
  refine Eq.trans ?_ hfundY
  rw [← hfundM]
  have hcap : (cap e).hom = ConcreteCategory.hom
      ((TopCat.of (CP (n + 1))).singularCap ℤ (ρ_ Z).inv (ρ_ Z).hom (1 + 1)
        (2 * (n + 1) - (1 + 1)) (2 * (n + 1)) (by omega)
        ((VectorBundleOrientation.reindex (finCongr (by simp))
          (VectorBundleOrientation.complex ℂ V.Fiber)).eulerClass
            Complex.finrank_real_complex)) := by
    have he : e = (VectorBundleOrientation.reindex (finCongr (by simp))
        (VectorBundleOrientation.complex ℂ V.Fiber)).eulerClass
          Complex.finrank_real_complex :=
      complexEulerClass_def ℂ V.Fiber _
    rw [he]
    rfl
  rw [hcap]
  exact key

end HodgeAtoms
