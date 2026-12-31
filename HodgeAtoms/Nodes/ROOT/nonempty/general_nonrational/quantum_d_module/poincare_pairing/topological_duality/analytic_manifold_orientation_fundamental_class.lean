module

public meta import HodgeAtoms.Blueprint.Attr
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.generator_infinite_cyclic.standard_local_class_integral_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.neighborhood_excision_bijective
import Mathlib.Analysis.CStarAlgebra.Classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Complex points of a smooth projective variety: orientation and fundamental class

Let `Y` be a smooth connected projective variety over `ℂ` of complex dimension `N`, that is (as in
the rest of the project) an integral scheme, smooth of relative dimension `N` and projective over
`ℂ`, and let `X = Y(ℂ)` with its analytic topology (HodgeConjecture's `ComplexPoint`). The main
theorem says four things. First, `X` is a compact connected Hausdorff second countable complex
manifold of dimension `N`. Second, every change between holomorphic charts has positive real
Jacobian determinant (the squared absolute value of its complex determinant), so the ordered real
coordinates `x_1, y_1, ..., x_N, y_N` orient `X`. Third, for every holomorphic chart `φ` at `y`,
`n ↦ n • o_{φ,y}` is a bijection from `ℤ` onto `H_{2N}(X, X ∖ {y}; ℤ)`, where `o_{φ,y}` is the
chart class `chartLocalClass` of the sibling node `integral_complex_fundamental_class`: the
orientation identifies the local group with `ℤ`. Fourth, there is a unique class in `H_{2N}(X; ℤ)`
restricting to `o_{φ,y}` at every point and for every holomorphic chart; this is the sibling
theorem.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms


/-- Freeness of the chart local class: for a chart `φ : U ≅ V ⊆ ℂ^N` at a point `x ∈ U` of a `T₁`
space `M`, the local homology group `H_{2N}(M, M ∖ {x}; ℤ)` is infinite cyclic and the class
`o_{φ,x}` of `chartLocalClass` generates it. Excision identifies it with `H_{2N}(ℂ^N, ℂ^N ∖ {0}; ℤ)`
and the normalized class `standardComplexLocalClass ℤ N` generates that group. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.chart_local_class_free"]
theorem chartLocalClass_zsmul_bijective (N : ℕ) {M : Type} [TopologicalSpace M] [T1Space M]
    (φ : OpenPartialHomeomorph M (Fin N → ℂ)) (x : M) (hx : x ∈ φ.source) :
    Function.Bijective (fun n : ℤ => n • chartLocalClass N φ x hx) := by
  -- `chartLocalClass` transports `standardComplexLocalClass` by translation, target
  -- excision, the chart homeomorphism, and source excision. Each step is an
  -- isomorphism of relative homology, so it preserves the generator property.
  let τ : puncturedPair ℂ N ⟶ pointComplementPair (φ x) :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => w + φ x, by fun_prop⟩)
      (fun w hw h => hw (by simpa using h))
  let Φ : neighborhoodPointComplementPair φ.target (φ x) ⟶
      neighborhoodPointComplementPair φ.source x :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => (⟨φ.symm w.1, φ.map_target w.2⟩ : φ.source),
        (φ.continuousOn_symm.comp_continuous continuous_subtype_val
          (fun w => w.2)).subtype_mk _⟩)
      (fun w hw h => hw (φ.symm.injOn w.2 (φ.map_source hx)
        (h.trans (φ.left_inv hx).symm)))
  let c0 : RelativeHomology ℤ (puncturedPair ℂ N) (2 * N) := standardComplexLocalClass ℤ N
  let inclTarget := neighborhoodPointComplementPairMap φ.target (φ x)
  let inclSource := neighborhoodPointComplementPairMap φ.source x
  let c1 : RelativeHomology ℤ (pointComplementPair (φ x)) (2 * N) :=
    relativeHomologyMap ℤ (2 * N) τ c0
  let c2 : RelativeHomology ℤ (neighborhoodPointComplementPair φ.target (φ x)) (2 * N) :=
    Function.invFun (relativeHomologyMap ℤ (2 * N) inclTarget) c1
  let c3 : RelativeHomology ℤ (neighborhoodPointComplementPair φ.source x) (2 * N) :=
    relativeHomologyMap ℤ (2 * N) Φ c2
  let c4 : RelativeHomology ℤ (pointComplementPair x) (2 * N) :=
    relativeHomologyMap ℤ (2 * N) inclSource c3
  have hchart : chartLocalClass N φ x hx = c4 := by
    simp only [c4, c3, c2, c1, c0, inclSource, inclTarget]
    unfold chartLocalClass
    have hΦ : Φ ≫ neighborhoodPointComplementPairMap φ.source x =
        chartTargetInverseAtSourcePairMap N φ x := by
      ext t <;> rfl
    rw [← hΦ, relativeHomologyMap_comp]
    rfl
  have h0 : Function.Bijective (fun n : ℤ => n • c0) := by
    -- The real model class generates. The complex-real coordinate homeomorphism and the
    -- degree identification `N * 2 = 2 * N` carry that generator to `standardComplexLocalClass`.
    have hstd : Function.Bijective (fun k : ℤ => k • standardLocalClass ℤ (N * 2)) := by
      by_cases hN : N = 0
      · subst hN
        -- `ℝ⁰` is a point and `ℝ⁰ ∖ {0}` is empty, so relative `H₀` is ordinary `H₀`.
        -- Any singular 0-simplex augments to `1`, and that augmentation is an isomorphism.
        let X : TopCat := TopCat.of (Fin 0 → ℝ)
        let P : TopPair := puncturedPair ℝ 0
        let K := (relativeChainFunctor ℤ).obj P
        let A := SingularChainComplex ℤ X
        have hempty (k : ℕ) :
            IsEmpty ((TopCat.toSSet.obj P.snd).obj (Opposite.op (SimplexCategory.mk k))) := by
          constructor
          intro τ
          let y := (P.snd.toSSetObjEquiv (Opposite.op (SimplexCategory.mk k)) τ)
            Convexity.StdSimplex.barycenter
          apply y.2
          ext j
          exact Fin.elim0 j
        have hzero : ((chainPairFunctor ℤ).obj P).hom = 0 := by
          apply HomologicalComplex.hom_ext
          intro k
          apply SSet.chainComplex_hom_ext
          intro τ
          exact False.elim ((hempty k).false τ)
        have hiso : IsIso (relativeChainProjection ℤ P) :=
          Limits.cokernel.π_of_zero hzero
        let q := relativeChainProjection ℤ P
        let c := standardLocalCycle ℤ 0
        let a : ModuleCat.of ℤ ℤ ⟶ A.cycles 0 :=
          A.liftCycles (standardAmbientSimplexChain ℤ 0) 0 (by simp) (by simp)
        have hlift : a ≫ A.iCycles 0 = standardAmbientSimplexChain ℤ 0 :=
          HomologicalComplex.liftCycles_i _ _ _ _ _
        have hchain : standardAmbientSimplexChain ℤ 0 ≫ q.f 0 = standardLocalChain ℤ 0 := by
          dsimp [q, P, standardLocalChain, standardLocalProjection]
        have ha : a ≫ HomologicalComplex.cyclesMap q 0 = c := by
          apply (cancel_mono (K.iCycles 0)).mp
          rw [Category.assoc, HomologicalComplex.cyclesMap_i]
          erw [← Category.assoc, hlift]
          rw [hchain]
          simpa [K, P, c, standardLocalRelativeChainComplex] using
            (standardLocalCycle_inclusion ℤ 0).symm
        have hε : a ≫ A.homologyπ 0 ≫
            (TopCat.toSSet.obj X).homology₀ε (ModuleCat.of ℤ ℤ) = 𝟙 _ :=
          SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε (TopCat.toSSet.obj X)
            (ModuleCat.of ℤ ℤ) (standardSingularSimplex 0)
        let _ : CategoryTheory.Limits.HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
          ⟨fun I => ModuleCat.hasColimitsOfShape ℤ (CategoryTheory.Discrete I)⟩
        have : PathConnectedSpace X := inferInstanceAs (PathConnectedSpace (Fin 0 → ℝ))
        have : IsIso ((TopCat.toSSet.obj X).homology₀ε (ModuleCat.of ℤ ℤ)) :=
          inferInstanceAs (IsIso (X.singularHomology₀ε (ModuleCat.of ℤ ℤ)))
        have hπ : a ≫ A.homologyπ 0 =
            CategoryTheory.inv ((TopCat.toSSet.obj X).homology₀ε (ModuleCat.of ℤ ℤ)) := by
          rw [← cancel_mono ((TopCat.toSSet.obj X).homology₀ε (ModuleCat.of ℤ ℤ)),
            Category.assoc, hε, IsIso.inv_hom_id]
        have h1 : Function.Bijective (a ≫ A.homologyπ 0).hom := by
          have hbij := ConcreteCategory.bijective_of_isIso
            (CategoryTheory.inv ((TopCat.toSSet.obj X).homology₀ε (ModuleCat.of ℤ ℤ)))
          rwa [← hπ] at hbij
        have hc' : c ≫ K.homologyπ 0 =
            (a ≫ A.homologyπ 0) ≫ HomologicalComplex.homologyMap q 0 := by
          rw [← ha, Category.assoc, Category.assoc]
          exact congrArg (a ≫ ·) (HomologicalComplex.homologyπ_naturality q 0).symm
        have hbij : Function.Bijective (c ≫ K.homologyπ 0).hom := by
          rw [hc', ModuleCat.hom_comp]
          exact (ConcreteCategory.bijective_of_isIso
            (HomologicalComplex.homologyMap q 0)).comp h1
        have hfun : (fun k : ℤ => k • standardLocalClass ℤ 0) =
            (c ≫ K.homologyπ 0).hom := by
          funext k
          have hk : (c ≫ K.homologyπ 0).hom (k • (1 : ℤ)) =
              k • (c ≫ K.homologyπ 0).hom (1 : ℤ) :=
            map_zsmul (c ≫ K.homologyπ 0).hom k (1 : ℤ)
          simpa [standardLocalClass, c, zsmul_one] using hk.symm
        rw [hfun]
        exact hbij
      · exact standard_local_class_integral_generator (N * 2)
          (Nat.succ_le_of_lt (Nat.mul_pos (Nat.pos_of_ne_zero hN) (Nat.succ_pos 1)))
    let isoC := standardComplexRealRelativeHomologyIso ℤ N
    have hpre : Function.Bijective
        (fun k : ℤ => k • isoC.inv.hom (standardLocalClass ℤ (N * 2))) := by
      have hcomp : (fun k : ℤ => k • isoC.inv.hom (standardLocalClass ℤ (N * 2))) =
          (⇑isoC.symm.toLinearEquiv) ∘ (fun k : ℤ => k • standardLocalClass ℤ (N * 2)) := by
        funext k
        exact (map_zsmul isoC.symm.toLinearEquiv k _).symm
      rw [hcomp]
      exact isoC.symm.toLinearEquiv.bijective.comp hstd
    have transfer {a b : ℕ} (h : a = b)
        (y : RelativeHomology ℤ (puncturedPair ℂ N) a)
        (hy : Function.Bijective (fun k : ℤ => k • y)) :
        Function.Bijective (fun k : ℤ =>
          k • (h ▸ y : RelativeHomology ℤ (puncturedPair ℂ N) b)) := by
      subst h
      simpa using hy
    have hcast := transfer (Nat.mul_comm N 2)
      (isoC.inv.hom (standardLocalClass ℤ (N * 2))) hpre
    simpa [c0, standardComplexLocalClass] using hcast
  let eTrans : (Fin N → ℂ) ≃ₜ (Fin N → ℂ) := Homeomorph.addLeft (φ x)
  have heTrans : ∀ w : Fin N → ℂ,
      eTrans w ∈ ({φ x}ᶜ : Set (Fin N → ℂ)) ↔ w ∈ ({0}ᶜ : Set (Fin N → ℂ)) := by
    intro w
    simp only [eTrans, Homeomorph.coe_addLeft, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine not_congr ?_
    constructor
    · intro heq
      exact add_left_cancel (show φ x + w = φ x + 0 by simpa using heq)
    · intro hw
      rw [hw, add_zero]
  let isoTrans := TopPair.isoOfSubset (X := TopCat.of (Fin N → ℂ)) (Y := TopCat.of (Fin N → ℂ))
    eTrans heTrans
  have hτeq : τ = isoTrans.hom := by
    apply TopPair.hom_ext_of_fst
    refine TopCat.ext ?_
    intro w
    change (show Fin N → ℂ from w) + φ x = φ x + (show Fin N → ℂ from w)
    rw [add_comm]
  have hτ : Function.Bijective (relativeHomologyMap ℤ (2 * N) τ) := by
    rw [hτeq]
    exact (ConcreteCategory.isIso_iff_bijective _).mp
      ((relativeHomologyFunctor ℤ (2 * N)).mapIso isoTrans).isIso_hom
  have h1 : Function.Bijective (fun n : ℤ => n • c1) := by
    have hcomp : (fun n : ℤ => n • c1) =
        (relativeHomologyMap ℤ (2 * N) τ) ∘ (fun n : ℤ => n • c0) := by
      funext n
      simp only [Function.comp_apply, c1, map_zsmul]
    rw [hcomp]
    exact hτ.comp h0
  have hexcT : Function.Bijective (relativeHomologyMap ℤ (2 * N) inclTarget) :=
    neighborhood_excision_bijective φ.target (φ x) φ.open_target (φ.map_source hx) (2 * N)
  have h2 : Function.Bijective (fun n : ℤ => n • c2) := by
    let f := relativeHomologyMap ℤ (2 * N) inclTarget
    let e := LinearEquiv.ofBijective f hexcT
    have hc2 : c2 = e.symm c1 := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      exact Function.rightInverse_invFun hexcT.surjective c1
    have hcomp : (fun n : ℤ => n • c2) = (⇑e.symm) ∘ (fun n : ℤ => n • c1) := by
      funext n
      rw [hc2]
      exact (map_zsmul e.symm n c1).symm
    rw [hcomp]
    exact e.symm.bijective.comp h1
  let eChart : φ.target ≃ₜ φ.source := φ.toHomeomorphSourceTarget.symm
  have heChart : ∀ w : φ.target,
      eChart w ∈ ({u : φ.source | u.1 ≠ x} : Set φ.source) ↔
        w ∈ ({u : φ.target | u.1 ≠ φ x} : Set φ.target) := by
    intro w
    have hcoe : (eChart w).1 = φ.symm w.1 := by
      simp [eChart, OpenPartialHomeomorph.toHomeomorphSourceTarget_symm_apply_coe]
    constructor
    · intro hw hwx
      apply hw
      simp [hcoe, hwx, φ.left_inv hx]
    · intro hw hwrong
      apply hw
      have hsm : φ.symm w.1 = x := by simpa [hcoe] using hwrong
      calc
        w.1 = φ (φ.symm w.1) := (φ.right_inv w.2).symm
        _ = φ x := by rw [hsm]
  let isoChart := TopPair.isoOfSubset (X := TopCat.of φ.target) (Y := TopCat.of φ.source)
    eChart heChart
  have hΦeq : Φ = isoChart.hom := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro w
    change (⟨φ.symm w.1, φ.map_target w.2⟩ : φ.source) = eChart w
    apply Subtype.ext
    simpa [eChart] using
      (OpenPartialHomeomorph.toHomeomorphSourceTarget_symm_apply_coe φ w).symm
  have hΦ : Function.Bijective (relativeHomologyMap ℤ (2 * N) Φ) := by
    rw [hΦeq]
    exact (ConcreteCategory.isIso_iff_bijective _).mp
      ((relativeHomologyFunctor ℤ (2 * N)).mapIso isoChart).isIso_hom
  have h3 : Function.Bijective (fun n : ℤ => n • c3) := by
    have hcomp : (fun n : ℤ => n • c3) =
        (relativeHomologyMap ℤ (2 * N) Φ) ∘ (fun n : ℤ => n • c2) := by
      funext n
      simp only [Function.comp_apply, c3, map_zsmul]
    rw [hcomp]
    exact hΦ.comp h2
  have hexcS : Function.Bijective (relativeHomologyMap ℤ (2 * N) inclSource) :=
    neighborhood_excision_bijective φ.source x φ.open_source hx (2 * N)
  have h4 : Function.Bijective (fun n : ℤ => n • c4) := by
    have hcomp : (fun n : ℤ => n • c4) =
        (relativeHomologyMap ℤ (2 * N) inclSource) ∘ (fun n : ℤ => n • c3) := by
      funext n
      simp only [Function.comp_apply, c4, map_zsmul]
    rw [hcomp]
    exact hexcS.comp h3
  exact hchart.symm ▸ h4


end HodgeAtoms
