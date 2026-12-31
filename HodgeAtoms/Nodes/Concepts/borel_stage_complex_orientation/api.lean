module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation
import all HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.gysin_orientation
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual.api
import HodgeAtoms.Nodes.«def».concept.poincare_dual.cap_bijective
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.api
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance
import TauCeti.Topology.Category.TopPair

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "Hβ(" K ":" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

/-- Unfolding characterization of `BorelStageComplexOrientation`. -/
theorem borelStageComplexOrientation_iff (s : ℕ)
    [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s)]
    (o : TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ) (2 * s)) :
    BorelStageComplexOrientation s o ↔
      ∀ (y : TauCeti.ComplexProjectiveSpace s)
        (φ : OpenPartialHomeomorph (TauCeti.ComplexProjectiveSpace s) (Fin s → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin s → ℂ) ω (TauCeti.ComplexProjectiveSpace s) →
        ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * s)).hom
            (homologyMap ℤ (2 * s) (TopCat.ofHom (finiteModelProjectiveProjection PUnit s))
              ((TauCeti.uliftIntHomologyIso (borelApproximation PUnit s) (2 * s)).hom
                (o.fundamentalClass (Module.finrank_fin_fun ℝ)))) =
          chartLocalClass s φ y hy := by
  rfl

/-- Unfolding of `BorelStageComplexOrientation`: the pushforward of the integral
fundamental class to complex projective space projects at every point to the
complex chart local class. -/
theorem borelStageComplexOrientation_apply (s : ℕ)
    [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s)]
    (o : TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ) (2 * s))
    (ho : BorelStageComplexOrientation s o)
    (y : TauCeti.ComplexProjectiveSpace s)
    (φ : OpenPartialHomeomorph (TauCeti.ComplexProjectiveSpace s) (Fin s → ℂ))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin s → ℂ) ω (TauCeti.ComplexProjectiveSpace s))
    (hy : y ∈ φ.source) :
    (relativeHomologyProjection ℤ (pointComplementPair y) (2 * s)).hom
        (homologyMap ℤ (2 * s) (TopCat.ofHom (finiteModelProjectiveProjection PUnit s))
          ((TauCeti.uliftIntHomologyIso (borelApproximation PUnit s) (2 * s)).hom
            (o.fundamentalClass (Module.finrank_fin_fun ℝ)))) =
      chartLocalClass s φ y hy :=
  ho y φ hφ hy

/-- Any two homological orientations of the finite Borel stage of a point satisfying
`BorelStageComplexOrientation`, possibly with respect to different real chart structures,
have the same integral fundamental class. -/
theorem borelStageComplexOrientation_fundamentalClass_eq (s : ℕ)
    [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    (chart₁ chart₂ : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s))
    (o₁ : @TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₁ (2 * s))
    (o₂ : @TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₂ (2 * s))
    (h₁ : @BorelStageComplexOrientation s _ _ chart₁ o₁)
    (h₂ : @BorelStageComplexOrientation s _ _ chart₂ o₂) :
    @TauCeti.HomologicalOrientation.fundamentalClass (borelApproximation PUnit s)
        (Fin (2 * s) → ℝ) _ _ _ _ _ chart₁ (2 * s) o₁ (Module.finrank_fin_fun ℝ) _ =
      @TauCeti.HomologicalOrientation.fundamentalClass (borelApproximation PUnit s)
        (Fin (2 * s) → ℝ) _ _ _ _ _ chart₂ (2 * s) o₂ (Module.finrank_fin_fun ℝ) _ := by
  let e : ↥(borelApproximation PUnit s) ≃ₜ TauCeti.ComplexProjectiveSpace s :=
    (finiteModelProjectiveProjection_point_isHomeomorph s).homeomorph _
  let p : TopCat.of (borelApproximation PUnit s) ⟶ TopCat.of (TauCeti.ComplexProjectiveSpace s) :=
    TopCat.ofHom (finiteModelProjectiveProjection PUnit s)
  refine @eq_fundamentalClass_of_relativeHomologyProjection (2 * s)
    (borelApproximation PUnit s) _ _ _ chart₂ o₂ _ fun x => ?_
  let fPair : pointComplementPair x ⟶ pointComplementPair (e x) :=
    TopPair.ofSubsetHom p (fun w hw hew => hw (e.injective (by simpa [e, p] using hew)))
  let gPair : pointComplementPair (e x) ⟶ pointComplementPair x :=
    TopPair.ofSubsetHom (TopCat.ofHom e.symm.toContinuousMap)
      (fun w hw hew => hw (by
        have h : e (e.symm w) = e x := congrArg e hew
        rw [e.apply_symm_apply] at h
        exact h))
  have hfg : fPair ≫ gPair = 𝟙 (pointComplementPair x) := by
    apply TopPair.hom_ext_of_fst
    ext w
    exact e.symm_apply_apply w
  have hnat (z : Homology ℤ (TopCat.of (borelApproximation PUnit s)) (2 * s)) :
      (relativeHomologyProjection ℤ (pointComplementPair (e x)) (2 * s)).hom
          (homologyMap ℤ (2 * s) p z) =
        relativeHomologyMap ℤ (2 * s) fPair
          ((relativeHomologyProjection ℤ (pointComplementPair x) (2 * s)).hom z) := by
    have h := congrArg (fun f => HomologicalComplex.homologyMap f (2 * s))
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) fPair)
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact (ConcreteCategory.congr_hom h z).symm
  have hfEq : relativeHomologyMap ℤ (2 * s) fPair
        ((relativeHomologyProjection ℤ (pointComplementPair x) (2 * s)).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (borelApproximation PUnit s)) (2 * s)).hom
            (@TauCeti.HomologicalOrientation.fundamentalClass (borelApproximation PUnit s)
              (Fin (2 * s) → ℝ) _ _ _ _ _ chart₁ (2 * s) o₁ (Module.finrank_fin_fun ℝ) _))) =
      relativeHomologyMap ℤ (2 * s) fPair
        ((relativeHomologyProjection ℤ (pointComplementPair x) (2 * s)).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (borelApproximation PUnit s)) (2 * s)).hom
            (@TauCeti.HomologicalOrientation.fundamentalClass (borelApproximation PUnit s)
              (Fin (2 * s) → ℝ) _ _ _ _ _ chart₂ (2 * s) o₂ (Module.finrank_fin_fun ℝ) _))) := by
    refine (hnat _).symm.trans (Eq.trans ?_ (hnat _))
    exact (@borelStageComplexOrientation_apply s _ _ chart₁ o₁ h₁ (e x) _
        (IsManifold.chart_mem_maximalAtlas (e x)) (mem_chart_source _ (e x))).trans
      (@borelStageComplexOrientation_apply s _ _ chart₂ o₂ h₂ (e x) _
        (IsManifold.chart_mem_maximalAtlas (e x)) (mem_chart_source _ (e x))).symm
  have hleft (y : RelativeHomology ℤ (pointComplementPair x) (2 * s)) :
      relativeHomologyMap ℤ (2 * s) gPair (relativeHomologyMap ℤ (2 * s) fPair y) = y := by
    have hcomp := congrArg (fun L => L y) (relativeHomologyMap_comp ℤ (2 * s) fPair gPair).symm
    rw [hfg] at hcomp
    refine hcomp.trans ?_
    change ((relativeHomologyFunctor ℤ (2 * s)).map (𝟙 _)).hom y = y
    rw [CategoryTheory.Functor.map_id]
    rfl
  exact (hleft _).symm.trans ((congrArg (relativeHomologyMap ℤ (2 * s) gPair) hfEq).trans (hleft _))

/-- For a fixed real chart structure on the finite Borel stage of a point,
`BorelStageComplexOrientation` determines the homological orientation uniquely. -/
theorem borelStageComplexOrientation_unique (s : ℕ)
    [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s)]
    (o₁ o₂ : TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ) (2 * s))
    (h₁ : BorelStageComplexOrientation s o₁) (h₂ : BorelStageComplexOrientation s o₂) :
    o₁ = o₂ := by
  have hF := borelStageComplexOrientation_fundamentalClass_eq s _ _ o₁ o₂ h₁ h₂
  apply TauCeti.HomologicalOrientation.ext
  intro x
  apply Subtype.ext
  rw [← o₁.singularHomologyToLocalHomology_fundamentalClass (Module.finrank_fin_fun ℝ) x,
    ← o₂.singularHomologyToLocalHomology_fundamentalClass (Module.finrank_fin_fun ℝ) x, hF]

/-- Any two homological orientations of the finite Borel stage of a point satisfying
`BorelStageComplexOrientation` have the same fundamental class with coefficients in any
commutative ring, even across different real chart structures. -/
theorem borelStageComplexOrientation_coefficientFundamentalClass_eq
    (R : Type) [CommRing R] (s : ℕ)
    [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    (chart₁ chart₂ : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s))
    (o₁ : @TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₁ (2 * s))
    (o₂ : @TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₂ (2 * s))
    (h₁ : @BorelStageComplexOrientation s _ _ chart₁ o₁)
    (h₂ : @BorelStageComplexOrientation s _ _ chart₂ o₂) :
    @coefficientFundamentalClass R _ (2 * s) (borelApproximation PUnit s) _ _ chart₁ _ o₁ =
      @coefficientFundamentalClass R _ (2 * s) (borelApproximation PUnit s) _ _ chart₂ _ o₂ := by
  have hF := borelStageComplexOrientation_fundamentalClass_eq s chart₁ chart₂ o₁ o₂ h₁ h₂
  refine (@coefficientFundamentalClass_value R _ (2 * s) (borelApproximation PUnit s)
    _ _ chart₁ _ o₁).trans ?_
  refine Eq.trans ?_ (@coefficientFundamentalClass_value R _ (2 * s) (borelApproximation PUnit s)
    _ _ chart₂ _ o₂).symm
  exact congrArg (fun z => (generalChainCoefficientChange.1 (Int.castRingHom R)).2.2.2.1
    (TopCat.of (borelApproximation PUnit s)) (2 * s)
    ((TauCeti.uliftIntHomologyIso (TopCat.of (borelApproximation PUnit s)) (2 * s)).hom z)) hF

/-- Poincaré duality depends on the chart structure and homological orientation only through
the coefficient fundamental class. -/
theorem poincareDual_congr_fundamentalClass
    (R : Type) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (chart₁ chart₂ : ChartedSpace (Fin n → ℝ) M)
    (o₁ : @TauCeti.HomologicalOrientation M (Fin n → ℝ) _ _ _ _ _ chart₁ n)
    (o₂ : @TauCeti.HomologicalOrientation M (Fin n → ℝ) _ _ _ _ _ chart₂ n)
    (hF : @coefficientFundamentalClass R _ n M _ _ chart₁ _ o₁ =
      @coefficientFundamentalClass R _ n M _ _ chart₂ _ o₂)
    (k : ℕ) (hk : k ≤ n) (x : Homology R (TopCat.of M) k) :
    @poincareDual R _ n M _ _ chart₁ _ o₁ k hk x =
      @poincareDual R _ n M _ _ chart₂ _ o₂ k hk x := by
  have hinj : ∀ {p q m : ℕ} (hm : p + q = m) (chart : ChartedSpace (Fin m → ℝ) M)
      (o : @TauCeti.HomologicalOrientation M (Fin m → ℝ) _ _ _ _ _ chart m),
      Function.Injective (fun α : Cohomology R (TopCat.of M) p =>
        standardCapCohomologyLinear R (TopCat.of M) p q α
          (Eq.mp (congrArg (fun V : ModuleCat R => (V : Type))
              (congrArg (fun j => Homology R (TopCat.of M) j) hm.symm))
            (@coefficientFundamentalClass R _ m M _ _ chart _ o))) := by
    intro p q m hm
    subst hm
    intro chart o
    exact (@standardCap_coefficientFundamentalClass_bijective R _ p q M _ _ chart _ o).injective
  apply hinj (Nat.sub_add_cancel hk) chart₁ o₁
  refine (@poincareDual_spec R _ n M _ _ chart₁ _ o₁ k hk x).trans ?_
  rw [hF]
  exact (@poincareDual_spec R _ n M _ _ chart₂ _ o₂ k hk x).symm

/-- The finite-stage virtual Borel pushforward depends on the base chart structure and
orientation only through the coefficient fundamental class. -/
theorem virtualBorelPushforward_congr_fundamentalClass
    (K : Type) [CommRing K] {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [CompactSpace B]
    (chart₁ chart₂ : ChartedSpace (Fin b → ℝ) B)
    (o₁ : @TauCeti.HomologicalOrientation B (Fin b → ℝ) _ _ _ _ _ chart₁ b)
    (o₂ : @TauCeti.HomologicalOrientation B (Fin b → ℝ) _ _ _ _ _ chart₂ b)
    (hF : @coefficientFundamentalClass K _ b B _ _ chart₁ _ o₁ =
      @coefficientFundamentalClass K _ b B _ _ chart₂ _ o₂)
    (p : X ⟶ TopCat.of B) (virtualClass : Homology K X v)
    (α : DirectSum ℕ (Hβ(K : X))) :
    @virtualBorelPushforward K _ X B _ _ b v chart₁ _ o₁ p virtualClass α =
      @virtualBorelPushforward K _ X B _ _ b v chart₂ _ o₂ p virtualClass α := by
  rw [@virtualBorelPushforward_apply K _ X B _ _ b v chart₁ _ o₁ p virtualClass α,
    @virtualBorelPushforward_apply K _ X B _ _ b v chart₂ _ o₂ p virtualClass α]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact congrArg (DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k)) (b - (v - j)))
      (poincareDual_congr_fundamentalClass K b B chart₁ chart₂ o₁ o₂ hF (v - j) h.2 _)
  · rfl

/-- On the finite Borel stage of a point, `virtualBorelPushforward` does not depend on the
choice of real chart structure or homological orientation satisfying
`BorelStageComplexOrientation`. -/
theorem virtualBorelPushforward_borelStageComplexOrientation_eq
    (K : Type) [CommRing K] {X : TopCat} (s v : ℕ)
    [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    (chart₁ chart₂ : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s))
    (o₁ : @TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₁ (2 * s))
    (o₂ : @TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₂ (2 * s))
    (h₁ : @BorelStageComplexOrientation s _ _ chart₁ o₁)
    (h₂ : @BorelStageComplexOrientation s _ _ chart₂ o₂)
    (p : X ⟶ TopCat.of (borelApproximation PUnit s)) (virtualClass : Homology K X v)
    (α : DirectSum ℕ (Hβ(K : X))) :
    @virtualBorelPushforward K _ X (borelApproximation PUnit s) _ _ (2 * s) v chart₁ _ o₁
        p virtualClass α =
      @virtualBorelPushforward K _ X (borelApproximation PUnit s) _ _ (2 * s) v chart₂ _ o₂
        p virtualClass α :=
  virtualBorelPushforward_congr_fundamentalClass K (2 * s) v chart₁ chart₂ o₁ o₂
    (borelStageComplexOrientation_coefficientFundamentalClass_eq K s chart₁ chart₂ o₁ o₂ h₁ h₂)
    p virtualClass α

end HodgeAtoms
