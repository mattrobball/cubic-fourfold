module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Topology.VectorBundle.Pullback
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.smooth_boundary_pullback_naturality.smooth_boundary_pullback_ext
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_compatibility_continuous
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.Topology.Sheaves.Functors
import TauCeti.Topology.Sheaves.Cohomology.Instances

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Bundle AlgebraicTopology.Singular
open HodgeAtoms.SheafSingular
open scoped ContDiff Manifold

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The integral singular class obtained from the smooth exponential boundary of a line
bundle is natural under pullback by a smooth map. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.smooth_boundary_pullback_naturality"]
theorem smoothBoundaryPullbackNaturality
    (dMC dNC dMR dNR : ℕ) (M N : Type)
    [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (Fin dMC → ℂ) M] [IsManifold 𝓘(ℂ, Fin dMC → ℂ) ω M]
    [ChartedSpace (Fin dNC → ℂ) N] [IsManifold 𝓘(ℂ, Fin dNC → ℂ) ω N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    [CompactSpace M] [CompactSpace N]
    (f : N → M) (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1) :
    let fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞ := ⟨f, hf⟩
    letI : ∀ y, Module ℝ ((fSmooth *ᵖ E) y) := fun y => Module.complexToReal ((fSmooth *ᵖ E) y)
    letI : VectorBundle ℝ ℂ (fSmooth *ᵖ E) := VectorBundle.pullback ℝ fSmooth
    letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ E) 𝓘(ℝ, Fin dNR → ℝ) :=
      ContMDiffVectorBundle.pullback ℂ E 𝓘(ℝ, Fin dNR → ℝ) fSmooth
    let cM :=
      (AddEquiv.ofBijective
        (singularToConstantSheafCohomology dMC M 2)
        (singularToConstantSheafCohomology_bijective dMC M 2)).symm
      ((smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.1
        (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2)
    let cN :=
      (AddEquiv.ofBijective
        (singularToConstantSheafCohomology dNC N 2)
        (singularToConstantSheafCohomology_bijective dNC N 2)).symm
      ((smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
        (fun y => hline (f y))).1.2.1
        (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
          (fun y => hline (f y))).1.2.2)
    cohomologyMap ℤ 2 (TopCat.ofHom (⟨f, hf.continuous⟩ : C(N, M))) cM = cN := by
  let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨f, hf.continuous⟩
  let fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞ := ⟨f, hf⟩
  letI : ∀ y, Module ℝ ((fSmooth *ᵖ E) y) := fun y => Module.complexToReal ((fSmooth *ᵖ E) y)
  letI : VectorBundle ℝ ℂ (fSmooth *ᵖ E) := VectorBundle.pullback ℝ fSmooth
  letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ E) 𝓘(ℝ, Fin dNR → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ E 𝓘(ℝ, Fin dNR → ℝ) fSmooth
  let σM := singularToConstantSheafCohomology dMC M 2
  let σN := singularToConstantSheafCohomology dNC N 2
  let eM := AddEquiv.ofBijective σM (singularToConstantSheafCohomology_bijective dMC M 2)
  let eN := AddEquiv.ofBijective σN (singularToConstantSheafCohomology_bijective dNC N 2)
  let δM := (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.1
    (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2
  let δN := (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
    (fun y => hline (f y))).1.2.1
    (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
      (fun y => hline (f y))).1.2.2
  let cM := eM.symm δM
  let cN := eN.symm δN
  change cohomologyMap ℤ 2 g cM = cN
  apply eN.injective
  rw [eN.apply_symm_apply]
  change σN (cohomologyMap ℤ 2 g cM) = δN
  have hsource : σM cM = δM := eM.apply_symm_apply δM
  have hcmp := HodgeAtoms.SheafSingular.ext_pullback_compatibility_continuous
    dNC N dMC M g 2 cM
  rw [hsource] at hcmp
  letI : (Opens.map g).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)) :=
    (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
      (inferInstance : (Opens.map k).IsContinuous
        (Opens.grothendieckTopology B) (Opens.grothendieckTopology A))) g
  letI : RepresentablyFlat (Opens.map g) :=
    (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
      (inferInstance : RepresentablyFlat (Opens.map k))) g
  letI : (Opens.map g).Final := TopCat.Hom.final_opensMap g
  letI : PreservesFiniteLimits ((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))) :=
    TopCat.Hom.preservesFiniteLimits_sheafPullback g
  have hboundary := HodgeAtoms.smoothBoundaryPullbackExt
    dMC dNC dMR dNR M N f hf E hline
  have hiso (A : AddCommGrpCat.{0}) :
      (Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
          (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)) A =
        (Adjunction.leftAdjointUniq
          (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}
            isTerminalTop).comp
            (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g)).ofNatIsoRight
              (Iso.refl _))
          (constantSheafAdj (Opens.grothendieckTopology (TopCat.of N)) AddCommGrpCat.{0}
            isTerminalTop)).app A := by
    let adjN := constantSheafAdj (Opens.grothendieckTopology (TopCat.of N)) AddCommGrpCat.{0}
      isTerminalTop
    let adjM := (constantSheafAdj (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}
      isTerminalTop).comp (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g)
    have hunit : (adjM.ofNatIsoRight (Iso.refl _)).unit.app A = adjM.unit.app A := by
      simp only [Adjunction.ofNatIsoRight]
      exact (Category.comp_id _)
    refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
    apply (adjN.homEquiv _ _).injective
    have h := (Opens.map g).constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv_comp_map
      (A := AddCommGrpCat.{0}) (J := Opens.grothendieckTopology (TopCat.of M))
      (Opens.grothendieckTopology (TopCat.of N))
      (T := (⊤ : Opens (TopCat.of M))) isTerminalTop isTerminalTop
      (X := A) (𝟙 _)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    refine h.trans ?_
    refine Eq.trans ?_ (adjN.homEquiv_leftAdjointUniq_hom_app
      (adjM.ofNatIsoRight (Iso.refl _)) A).symm
    refine Eq.trans ?_ hunit.symm
    rw [Adjunction.homEquiv_id]
    rfl
  refine Eq.trans ?_ hboundary
  refine hcmp.symm.trans ?_
  rw [Sheaf.H.map_apply, Sheaf.H.pullback_apply, hiso, hiso]
  rfl

end HodgeAtoms
