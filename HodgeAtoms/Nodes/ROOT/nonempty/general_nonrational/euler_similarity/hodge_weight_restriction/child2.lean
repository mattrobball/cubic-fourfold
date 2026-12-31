module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat

@[expose] public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry
open scoped ContDiff DirectSum Manifold TensorProduct

/-- Rational Hodge classes are fixed pointwise by the Hodge group, so their complex span `A_Y`
is fixed pointwise and preserved, every dual coordinate functional `b.coord i` of a basis of a
pointwise-fixed subspace (in particular `A_Y`) is fixed, and restricting a `(σ₀, M, G)`-equivariant
formal-parameter map `Ψ₀ : B ⊗[K] V →ₗ[B] B ⊗[K] W` along a `K`-algebra homomorphism
`ρ : B →ₐ[K] B'` that absorbs `σ₀` (i.e. `ρ ∘ σ₀ = ρ`, modeling the trivial induced action on
`Λ_A`) yields a `B'`-linear map `P : B' ⊗[K] V →ₗ[B'] B' ⊗[K] W` intertwining `M` and `G`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.child2"]
theorem hodgeWeightRestrictionChild2 (Y : SmoothProjectiveComplexVariety) :
    let T := TopCat.of Y.analyticPoint
    let H : Type := ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let HQ : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
    letI : ∀ n : ℕ, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
    letI : FiniteDimensional ℚ H :=
      (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
      let rawToTauCeti :=
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (bettiHcCochainIso ℚ T).symm
      rawToTauCeti.toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
    let e : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (liftRational.baseChange ℚ ℂ _ _).trans
        (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
    let d := TopologicalSpace.dim Y.scheme
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    let j : ∀ n : ℕ, HQ n →ₗ[ℚ] HC n := fun n =>
      (complexCoefficients Y.analyticPoint n).1.1
    let pure : ∀ p : ℕ, HodgeStructure.Pure (HQ (2 * p)) (2 * p) := fun p =>
      (pureHodgeStructureDegree Y p)
    let Hdg : ∀ p : ℕ, Submodule ℚ (HQ (2 * p)) := fun p =>
      HodgeStructure.Pure.hodgeClasses p (pure p)
    let diagonal : ∀ p : ℕ, Submodule ℂ (HC (2 * p)) := fun p =>
      (two_mul p).symm ▸ hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p p
    let A : Submodule ℂ (DirectSum ℕ HC) :=
      complexifiedRationalHodgeClassSpace Y.analyticPoint diagonal
    (A = (hodgeClassSpaces Y).1.1) ∧
    (∀ φ ∈ Set.range (hodgeGroupComplexPointActionHom H D),
      ∀ (p : ℕ) (x : HQ (2 * p)), x ∈ Hdg p →
        e (φ (e.symm (DirectSum.lof ℂ ℕ HC (2 * p) (j (2 * p) x)))) =
          DirectSum.lof ℂ ℕ HC (2 * p) (j (2 * p) x)) ∧
    (∀ φ ∈ Set.range (hodgeGroupComplexPointActionHom H D),
      ∀ x : DirectSum ℕ HC, x ∈ A → e (φ (e.symm x)) = x) ∧
    (∀ φ ∈ Set.range (hodgeGroupComplexPointActionHom H D),
      A.map (e.symm.trans (φ.trans e)).toLinearMap ≤ A) ∧
    ((∀ (I V : Type) [AddCommGroup V] [Module ℂ V]
        (A' : Submodule ℂ V) (b : Module.Basis I ℂ A')
        (g : V →ₗ[ℂ] V),
        (∀ i : I, g (b i : V) = (b i : V)) →
        (∀ x : A', g x = x) ∧
        ∀ (hmap : ∀ x ∈ A', g x ∈ A') (i : I),
          (b.coord i).comp (g.restrict hmap) = b.coord i) ∧
      (∀ (K B B' V W ι κ : Type) [Field K] [Ring B] [Ring B']
        [Algebra K B] [Algebra K B']
        [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
        (bV : Module.Basis ι K V) (bW : Module.Basis κ K W)
        (σ₀ : B →ₐ[K] B) (ρ : B →ₐ[K] B'),
        (∀ f : B, ρ (σ₀ f) = ρ f) →
        ∀ (M : V →ₗ[K] V) (G : W →ₗ[K] W)
          (Ψ₀ : B ⊗[K] V →ₗ[B] B ⊗[K] W)
          (P : B' ⊗[K] V →ₗ[B'] B' ⊗[K] W),
          (∀ i j,
            (bW.baseChange B').repr (P (bV.baseChange B' j)) i =
              ρ ((bW.baseChange B).repr (Ψ₀ (bV.baseChange B j)) i)) →
          (∀ y : B ⊗[K] V,
            (TensorProduct.map σ₀.toLinearMap LinearMap.id)
                (Ψ₀ ((TensorProduct.map LinearMap.id M) y)) =
              (TensorProduct.map LinearMap.id G)
                (Ψ₀ ((TensorProduct.map σ₀.toLinearMap LinearMap.id) y))) →
          ∀ y : B' ⊗[K] V,
            P ((TensorProduct.map LinearMap.id M) y) =
              (TensorProduct.map LinearMap.id G) (P y))) := by
  intro T H HC HQ D liftRational e d j pure Hdg diagonal A
  let : ∀ n : ℕ, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  let : FiniteDimensional ℚ H :=
    (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  let : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
  have hHdg : ∀ p : ℕ, Hdg p = ((diagonal p).restrictScalars ℚ).comap (j (2 * p)) := fun p => by
    apply pureHodgeClass_eq_inverseImage
    exact (pureHodgeStructureDegree_piece Y p)
  have hFixGen : ∀ φ ∈ Set.range (hodgeGroupComplexPointActionHom H D),
      ∀ (p : ℕ) (x : HQ (2 * p)), x ∈ Hdg p →
        e (φ (e.symm (DirectSum.lof ℂ ℕ HC (2 * p) (j (2 * p) x)))) =
          DirectSum.lof ℂ ℕ HC (2 * p) (j (2 * p) x) := by
    rintro _ ⟨g, rfl⟩ p x hx
    let xH : H := liftRational.symm (DirectSum.lof ℚ ℕ HQ (2 * p) x)
    have he_xH : e ((1 : ℂ) ⊗ₜ[ℚ] xH) = DirectSum.lof ℂ ℕ HC (2 * p) (j (2 * p) x) := by
      dsimp only [e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
      rw [show liftRational xH = DirectSum.lof ℚ ℕ HQ (2 * p) x from liftRational.apply_symm_apply _]
      rw [(smoothProjectiveTotalBettiCoefficientComparison Y.over).2 1 _]
      rw [one_smul]
      exact DirectSum.lmap_lof j (2 * p) x
    have hdiag : j (2 * p) x ∈ diagonal p := by
      rw [hHdg p] at hx
      exact hx
    have hmem_piece : e ((1 : ℂ) ⊗ₜ[ℚ] xH) ∈
        (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p p).map
          (DirectSum.lof ℂ ℕ HC (p + p)) := by
      rw [he_xH]
      have hgen : ∀ (n : ℕ) (hn : p + p = n) (z : HC n),
          z ∈ hn ▸ hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p p →
          DirectSum.lof ℂ ℕ HC n z ∈
            (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p p).map
              (DirectSum.lof ℂ ℕ HC (p + p)) := by
        rintro _ rfl z hz
        exact Submodule.mem_map_of_mem hz
      exact hgen (2 * p) (two_mul p).symm (j (2 * p) x) hdiag
    have hpiece_eq :
        (D.piece ((p : ℤ), (p : ℤ))).map e.toLinearMap =
          (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p p).map
            (DirectSum.lof ℂ ℕ HC (p + p)) := by
      have hp := hodgeWeightSpaces_pieces Y (p : ℤ) (p : ℤ)
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨Int.natCast_nonneg p, Int.natCast_nonneg p⟩ h)] at hp
      simp only [Int.toNat_natCast] at hp
      have he_eq_equiv :
          ((DirectSum.congrLinearEquiv fun k : ℕ =>
            (cochainModelComparison ℚ (TopCat.of Y.analyticPoint) k).toLinearEquiv.trans
              (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv).baseChange ℚ ℂ _ _).trans
            (smoothProjectiveTotalBettiCoefficientComparison Y.over).1 = e := rfl
      have he_eq :
          (((DirectSum.congrLinearEquiv fun k : ℕ =>
            (cochainModelComparison ℚ (TopCat.of Y.analyticPoint) k).toLinearEquiv.trans
              (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv).baseChange ℚ ℂ _ _).trans
            (smoothProjectiveTotalBettiCoefficientComparison Y.over).1).toLinearMap = e.toLinearMap :=
        congrArg LinearEquiv.toLinearMap he_eq_equiv
      rw [he_eq] at hp
      exact hp
    have hmem_iSup : e ((1 : ℂ) ⊗ₜ[ℚ] xH) ∈
        ⨆ q : ℤ, (D.piece (q, q)).map e.toLinearMap := by
      refine Submodule.mem_iSup_of_mem (p : ℤ) ?_
      rw [hpiece_eq]
      exact hmem_piece
    have hratFix : (1 : ℂ) ⊗ₜ[ℚ] xH ∈ Offline.hodgeGroupComplexFixedSubspace H D :=
      ((hodgeGroup_fixedSubspace Y.over).1 xH).2 hmem_iSup
    have hfix : hodgeGroupComplexPointActionHom H D g ((1 : ℂ) ⊗ₜ[ℚ] xH) = (1 : ℂ) ⊗ₜ[ℚ] xH :=
      (Offline.mem_hodgeGroupComplexFixedSubspace_iff H D _).1 hratFix g
    rw [← he_xH, e.symm_apply_apply, hfix]
  have hFixA : ∀ φ ∈ Set.range (hodgeGroupComplexPointActionHom H D),
      ∀ x : DirectSum ℕ HC, x ∈ A → e (φ (e.symm x)) = x := by
    intro φ hφ x hx
    have hGen : ∀ z ∈ {z : DirectSum ℕ HC | ∃ (p : ℕ) (y : HQ (2 * p)),
        y ∈ ((diagonal p).restrictScalars ℚ).comap (j (2 * p)) ∧
          z = DirectSum.lof ℂ ℕ HC (2 * p) (j (2 * p) y)},
        e (φ (e.symm z)) = z := by
      rintro _ ⟨p, y, hy, rfl⟩
      exact hFixGen φ hφ p y ((hHdg p).symm ▸ hy)
    refine Submodule.span_induction (s := {z : DirectSum ℕ HC | ∃ (p : ℕ) (y : HQ (2 * p)),
        y ∈ ((diagonal p).restrictScalars ℚ).comap (j (2 * p)) ∧
          z = DirectSum.lof ℂ ℕ HC (2 * p) (j (2 * p) y)})
      (p := fun z _ => e (φ (e.symm z)) = z) ?_ ?_ ?_ ?_ hx
    · exact hGen
    · simp
    · intro a b _ _ ha hb
      simp [map_add, ha, hb]
    · intro c a _ ha
      simp [map_smul, ha]
  have hPresA : ∀ φ ∈ Set.range (hodgeGroupComplexPointActionHom H D),
      A.map (e.symm.trans (φ.trans e)).toLinearMap ≤ A := by
    intro φ hφ
    rintro _ ⟨x, hx, rfl⟩
    change e (φ (e.symm x)) ∈ A
    rw [hFixA φ hφ x hx]
    exact hx
  refine ⟨rfl, hFixGen, hFixA, hPresA, ?_, ?_⟩
  · intro I V _ _ A' b g hbfix
    have hfixA' : ∀ x : A', g x = x := by
      intro x
      classical
      have hx : x = ∑ i ∈ (b.repr x).support, (b.repr x i) • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr x).symm
      have hxV : (x : V) = ∑ i ∈ (b.repr x).support, (b.repr x i) • (b i : V) := by
        have := congrArg A'.subtype hx
        simpa [map_sum, map_smul] using this
      rw [hxV, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hbfix i]
    refine ⟨hfixA', ?_⟩
    intro hmap i
    ext x
    change b.coord i ⟨g x, hmap x.1 x.2⟩ = b.coord i x
    congr 1
    exact Subtype.ext (hfixA' x)
  · intro K B B' V W ι κ _ _ _ _ _ _ _ _ _ bV bW σ₀ ρ hρ M G Ψ₀ P hP hΨ₀
    let ρV : B ⊗[K] V →ₗ[K] B' ⊗[K] V := TensorProduct.map ρ.toLinearMap LinearMap.id
    let ρW : B ⊗[K] W →ₗ[K] B' ⊗[K] W := TensorProduct.map ρ.toLinearMap LinearMap.id
    have hρW_smul : ∀ (b : B) (z : B ⊗[K] W), ρW (b • z) = ρ b • ρW z := by
      intro b z
      induction z using TensorProduct.inductionOn with
      | tmul b' w => simp [ρW, TensorProduct.smul_tmul', map_mul]
      | add x y hx hy => simp [smul_add, map_add, hx, hy]
    have hρV_smul : ∀ (b : B) (z : B ⊗[K] V), ρV (b • z) = ρ b • ρV z := by
      intro b z
      induction z using TensorProduct.inductionOn with
      | tmul b' v => simp [ρV, TensorProduct.smul_tmul', map_mul]
      | add x y hx hy => simp [smul_add, map_add, hx, hy]
    have hid_smul : ∀ (b : B') (z : B' ⊗[K] W),
        (TensorProduct.map LinearMap.id G) (b • z) =
          b • (TensorProduct.map LinearMap.id G) z := by
      intro b z
      induction z using TensorProduct.inductionOn with
      | tmul b' w => simp [TensorProduct.smul_tmul']
      | add x y hx hy => simp [smul_add, map_add, hx, hy]
    have hrepr : ∀ (z : B ⊗[K] W) (i : κ),
        (bW.baseChange B').repr (ρW z) i = ρ ((bW.baseChange B).repr z i) := by
      intro z i
      classical
      have hz : z = ∑ k ∈ ((bW.baseChange B).repr z).support,
          ((bW.baseChange B).repr z k) • bW.baseChange B k := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          ((bW.baseChange B).linearCombination_repr z).symm
      conv_lhs => rw [hz]
      rw [map_sum]
      have hterm : ∀ k : κ,
          ρW (((bW.baseChange B).repr z k) • bW.baseChange B k) =
            ρ ((bW.baseChange B).repr z k) • bW.baseChange B' k := by
        intro k
        rw [hρW_smul]
        simp [ρW, Module.Basis.baseChange_apply]
      simp_rw [hterm, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases hi : i ∈ ((bW.baseChange B).repr z).support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [hki]
        · intro hni
          exact (hni hi).elim
      · rw [Finset.sum_eq_zero]
        · have h0 : (bW.baseChange B).repr z i = 0 := by
            simpa [Finsupp.mem_support_iff] using hi
          simp [h0]
        · intro k hk
          have hki : k ≠ i := fun h => hi (h ▸ hk)
          simp [hki]
    have hρΨ : ∀ x : B ⊗[K] V, ρW (Ψ₀ x) = P (ρV x) := by
      intro x
      classical
      have hx : x = ∑ j ∈ ((bV.baseChange B).repr x).support,
          ((bV.baseChange B).repr x j) • bV.baseChange B j := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          ((bV.baseChange B).linearCombination_repr x).symm
      rw [hx, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hρW_smul, hρV_smul, map_smul]
      congr 1
      apply (bW.baseChange B').repr.injective
      ext i
      rw [hrepr, ← hP i j]
      simp [ρV, Module.Basis.baseChange_apply]
    have hρW_σ : ∀ z : B ⊗[K] W,
        ρW ((TensorProduct.map σ₀.toLinearMap LinearMap.id) z) = ρW z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul b w => simp [ρW, hρ]
      | add x y hx hy => simp [map_add, hx, hy]
    have hρV_σ : ∀ z : B ⊗[K] V,
        ρV ((TensorProduct.map σ₀.toLinearMap LinearMap.id) z) = ρV z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul b v => simp [ρV, hρ]
      | add x y hx hy => simp [map_add, hx, hy]
    have hρW_G : ∀ z : B ⊗[K] W,
        ρW ((TensorProduct.map LinearMap.id G) z) =
          (TensorProduct.map LinearMap.id G) (ρW z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul b w => simp [ρW]
      | add x y hx hy => simp [map_add, hx, hy]
    have h1 : ∀ v : V,
        P ((TensorProduct.map LinearMap.id M) ((1 : B') ⊗ₜ[K] v)) =
          (TensorProduct.map LinearMap.id G) (P ((1 : B') ⊗ₜ[K] v)) := by
      intro v
      have h := congrArg ρW (hΨ₀ ((1 : B) ⊗ₜ[K] v))
      rw [hρW_σ, hρW_G, hρΨ, hρΨ, hρV_σ] at h
      simpa [ρV] using h
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul b v =>
      have hL : (TensorProduct.map LinearMap.id M) (b ⊗ₜ[K] v) =
          b • (TensorProduct.map LinearMap.id M) ((1 : B') ⊗ₜ[K] v) := by
        simp [TensorProduct.smul_tmul']
      have hR : (b ⊗ₜ[K] v) = b • ((1 : B') ⊗ₜ[K] v) := by
        simp [TensorProduct.smul_tmul']
      rw [hL, map_smul, hR, map_smul, hid_smul, h1 v]
    | add x y hx hy =>
      simp [map_add, hx, hy]

end HodgeAtoms
