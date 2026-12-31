module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_analytic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_cross_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.integral_projective_top_homology_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.point_map_open_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_locally_contractible
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_finite_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.homeomorph_locally_contractible
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.projection

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

open AlgebraicGeometry.ComplexPoint

/-- The cap supported on a divisor lifts to its top homology, with local value computed on the
smooth open on which the resolution is an isomorphism. -/
@[blueprint "relative_divisor_cap_localization"]
theorem relative_divisor_cap_localization
    (k : ℕ) (X V Y : Over (Spec ↧ℂ))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral V.left] (i : V ⟶ X) [IsClosedImmersion i.left]
    (hVDimension : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension k Y.hom] [IsProjective Y.hom]
    (r : Y ⟶ V) [IsProjective r.left]
    (hr : Scheme.BirationalOver r.left (𝟙 V.left))
    (U Z : Over (Spec ↧ℂ)) (j : U ⟶ X) [IsOpenImmersion j.left]
    (q : Z ⟶ U) [IsClosedImmersion q.left]
    [SmoothOfRelativeDimension (k + 1) U.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint Z)
    (hpreimage : ∀ x : ComplexPoint U,
      Point.map j x ∈ Set.range (Point.map i) ↔ x ∈ Set.range (Point.map q))
    (a : Z ⟶ V) [IsOpenImmersion a.left] (b : Z ⟶ Y) [IsOpenImmersion b.left]
    (hambient : q ≫ j = a ≫ i) (hresolution : b ≫ r = a) :
    let P := TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) (Set.range (Point.map i))ᶜ
    let W := smoothClosedSupportNeighborhood U Z q k (k + 1) z ⊤ (by trivial)
    let Q := smoothClosedSupportNeighborhoodPair U Z q k (k + 1) z ⊤ (by trivial)
    let f : Q ⟶ P := TopPair.ofSubsetMap
      (TopCat.ofHom ((Point.continuousMap j).comp (ContinuousMap.subtypeVal (W : Set _))))
      (B := {x : W | x.1 ∉ Set.range (Point.map q)})
      (B' := (Set.range (Point.map i))ᶜ)
      (fun x hx hi => hx ((hpreimage x.1).mp hi))
    let A := ModuleCat.of ℚ ℚ
    let ν := (relativeHomologyTauCetiIso ℚ Q 2).hom
      (show RelativeHomology ℚ Q 2 from
        (show 2 * (k + 1 - k) = 2 by omega) ▸
          smoothClosedSupportNormalClass U Z q k (k + 1) z ⊤ (by trivial))
    let normalValue := fun α : P.singularCohomology A ℚ A 2 =>
      (Q.singularKronecker ℚ 2 (TopPair.singularCohomologyMap f 2 α)).hom ν
    let localAt := relativeHomologyProjection ℚ (pointComplementPair (Point.map a z)) (2 * k)
    let iTop : TopCat.of (ComplexPoint V) ⟶ TopCat.of (ComplexPoint X) :=
      TopCat.ofHom (Point.continuousMap i)
    let rTop : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint V) :=
      TopCat.ofHom (Point.continuousMap r)
    ∀ α : P.singularCohomology A ℚ A 2, normalValue α = 1 →
      ∃ c : Homology ℚ (TopCat.of (ComplexPoint V)) (2 * k),
        homologyMap ℚ (2 * k) iTop c =
          P.singularCap ℚ (λ_ A).inv (λ_ A).hom 2 (2 * k) (2 * (k + 1)) (by omega)
            α (P.singularHomologyπ A (2 * (k + 1)) (rationalFundamentalClass (k + 1) X)) ∧
        localAt c =
          localAt (homologyMap ℚ (2 * k) rTop (rationalFundamentalClass k Y)) := by
  intro P W Q f A ν normalValue localAt iTop rTop α hα
  -- instances
  have hjc := (pointMap_isOpenEmbedding_and_range j).1
  have : IsSeparated Y.hom := by
    have : IsProper Y.hom := inferInstance
    infer_instance
  have hVproj : IsProjective V.hom := by
    rw [← Over.w i]
    exact closedSubscheme_isProjective ℂ X.hom i.left
  have haV : Function.Injective (Point.map a : ComplexPoint Z → ComplexPoint V) :=
    ((pointMap_isOpenEmbedding_and_range a).1).injective
  have h₂ : 2 * (k + 1 - k) = 2 := by omega
  -- the product chart at the point
  obtain ⟨g, σ, τ, hg, hσ0, hgi, hσ, hτg, hν, ⟨hgγ, hγ⟩, ⟨hσx, hY⟩⟩ :=
    capLocalization_model k X V Y i r U Z j q z hpreimage a b hambient hresolution haV h₂
  -- the neighbourhood of the divisor that retracts onto it
  have hi : Topology.IsClosedEmbedding (Point.map i : ComplexPoint V → ComplexPoint X) :=
    ComplexPoint.isClosedEmbedding_map_of_closedImmersion i
  have hXcompact : CompactSpace (ComplexPoint X) := inferInstance
  have hXt2 : T2Space (ComplexPoint X) := inferInstance
  let m := Module.finrank ℝ (Fin (k + 1) → ℂ)
  let eE : (Fin (k + 1) → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) (Fin (k + 1) → ℂ) :=
    eE.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) (ComplexPoint X) :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin m)) (Fin (k + 1) → ℂ) (ComplexPoint X)
  have : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) (ComplexPoint X)
  obtain ⟨n, emb, hemb⟩ := exists_topologicalManifold_embedding (d := m) (ComplexPoint X)
  have hMlc : LocallyContractibleSpace (ComplexPoint X) :=
    topologicalManifold_locallyContractible (d := m) (ComplexPoint X)
  let eS := hi.isEmbedding.toHomeomorph
  have hSlc : LocallyContractibleSpace (Set.range (Point.map i)) :=
    Homeomorph.locallyContractibleSpace eS
      (locallyContractibleSpace_projective_complexPoint V k hVDimension)
  obtain ⟨N, hN, hSN, ρ, hρ, hhom⟩ := capLocalization_retraction n
    (fun x => (emb x).down) (Homeomorph.ulift.isEmbedding.comp hemb) hMlc
    (Set.range (Point.map i)) (isCompact_range hi.continuous) hSlc
  let ρ' : C(N, ComplexPoint V) :=
    (⟨eS.symm, eS.symm.continuous⟩ : C(Set.range (Point.map i), ComplexPoint V)).comp ρ
  have hiN : ∀ v : ComplexPoint V, Point.map i v ∈ N := fun v => hSN ⟨v, rfl⟩
  have hρ' : ∀ v : ComplexPoint V, ρ' ⟨Point.map i v, hiN v⟩ = v := by
    intro v
    change eS.symm (ρ ⟨Point.map i v, hiN v⟩) = v
    rw [hρ ⟨Point.map i v, ⟨v, rfl⟩⟩]
    exact eS.symm_apply_apply v
  have hhom' : (⟨Subtype.val, continuous_subtypeVal⟩ : C(N, ComplexPoint X)).Homotopic
      (iTop.hom.comp ρ') := by
    have he : iTop.hom.comp ρ' =
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(Set.range (Point.map i), ComplexPoint X)).comp
          ρ := by
      refine ContinuousMap.ext fun x => ?_
      change Point.map i (eS.symm (ρ x)) = (ρ x).1
      exact congrArg Subtype.val (eS.apply_symm_apply (ρ x))
    rw [he]
    exact hhom
  -- the class pulled back to the chart takes the value one on the normal line
  have hgα : Set.MapsTo g
      (CartesianMonoidalCategory.fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹'
        ({0}ᶜ : Set (Fin 1 → ℂ)))
      (Set.range (Point.map i))ᶜ :=
    fun w hw h0 => hw ((hgi w).1 h0)
  have hlift : Set.MapsTo (CartesianMonoidalCategory.lift (𝟙 (TopCat.of (Fin 1 → ℂ)))
        (TopCat.ofHom (ContinuousMap.const (Fin 1 → ℂ) (0 : Fin k → ℂ))))
      ({0}ᶜ : Set (Fin 1 → ℂ))
      (CartesianMonoidalCategory.fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹'
        ({0}ᶜ : Set (Fin 1 → ℂ))) := by
    intro v hv h0
    refine hv (Eq.trans ?_ h0)
    exact (ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst
      (𝟙 (TopCat.of (Fin 1 → ℂ)))
      (TopCat.ofHom (ContinuousMap.const (Fin 1 → ℂ) (0 : Fin k → ℂ)))) v).symm
  have hpair : TopPair.ofSubsetMap _ hlift ≫ TopPair.ofSubsetMap g hgα = τ ≫ f := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    ext v : 1
    exact (hτg v).symm
  have hβ : (((TopPair.ofSubset (X := TopCat.of (Fin 1 → ℂ)) ({0}ᶜ : Set _)).singularKronecker
      ℚ 2 ((TopPair.singularCohomologyMap (TopPair.ofSubsetMap _ hlift) 2).hom
        ((TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hgα) 2).hom α))).hom
      ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ 1) (2 * 1)).hom
        (standardComplexLocalClass ℚ 1)) : ℚ) = 1 := by
    have h1 : (TopPair.singularCohomologyMap (TopPair.ofSubsetMap _ hlift) 2).hom
        ((TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hgα) 2).hom α) =
        (TopPair.singularCohomologyMap τ 2).hom ((TopPair.singularCohomologyMap f 2).hom α) := by
      have h2 := ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp
        (R := A) (k := ℚ) (M := A) (TopPair.ofSubsetMap _ hlift)
        (TopPair.ofSubsetMap g hgα) 2) α
      have h3 := ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp
        (R := A) (k := ℚ) (M := A) τ f 2) α
      rw [hpair] at h2
      exact h2.symm.trans h3
    rw [h1, TopPair.singularKronecker_naturality τ ℚ 2]
    change ((Q.singularKronecker ℚ 2 ((TopPair.singularCohomologyMap f 2).hom α)).hom
      ((TopPair.singularHomologyMap τ A 2).hom _)) = 1
    refine Eq.trans ?_ hα
    exact congrArg _ hν.symm
  have hn : 2 + 2 * k = 2 * (k + 1) := by omega
  have hcross := capLocalization_crossCap (E := Fin k → ℂ) (F := Fin 1 → ℂ) 2 (2 * k)
    (2 * (k + 1)) hn
    ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ 1) (2 * 1)).hom
      (standardComplexLocalClass ℚ 1))
    ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ k) (2 * k)).hom
      (standardComplexLocalClass ℚ k))
    ((TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hgα) 2).hom α) hlift hβ
  obtain ⟨c, hc, hloc⟩ := capLocalization_of_chart (M := TopCat.of (ComplexPoint X))
    (V := TopCat.of (ComplexPoint V)) iTop hi (E := Fin k → ℂ) (F := Fin 1 → ℂ) g hg hgi σ hσ
    N hN hiN ρ' hρ' hhom' 2 (2 * k) (2 * (k + 1)) hn (rationalFundamentalClass (k + 1) X) α
    _ hgγ (hγ hn) hgα _ hcross hσx
  refine ⟨c, hc, ?_⟩
  have key := hloc.trans hY.symm
  have hfin : ∀ (p : ComplexPoint V), σ (0 : Fin k → ℂ) = p →
      relativeHomologyProjection ℚ (pointComplementPair p) (2 * k) c =
        relativeHomologyProjection ℚ (pointComplementPair p) (2 * k)
          (homologyMap ℚ (2 * k) rTop (rationalFundamentalClass k Y)) := by
    intro p hp
    subst hp
    have hproj := relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℚ
      (pointComplementPair (σ (0 : Fin k → ℂ))) (2 * k)
    apply (ConcreteCategory.bijective_of_isIso
      (relativeHomologyTauCetiIso ℚ (pointComplementPair (σ (0 : Fin k → ℂ))) (2 * k)).hom).1
    exact (ConcreteCategory.congr_hom hproj c).trans
      (key.trans (ConcreteCategory.congr_hom hproj _).symm)
  exact hfin _ hσ0

end HodgeAtoms
