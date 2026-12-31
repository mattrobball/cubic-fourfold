module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class

import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.divisor_resolution_test_neighborhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.section_chern_normal_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.relative_divisor_cap_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.integral_projective_top_homology_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Prime-divisor case of `section_divisor_chern_cap`: if a nonzero section `t` of an invertible
sheaf `M` on a smooth connected projective complex variety `X` of dimension `k+1` has as divisor
exactly one prime divisor `E₀` with order `1`, then for any integral closed-subvariety carrier of
`E₀` and any projective birational resolution of it by a smooth connected projective variety of
dimension `k`, the pushforward of the rational complex-oriented fundamental class of the
resolution is the cap product of the rational first Chern class of `M^an` with the fundamental
class of `X(C)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.prime_divisor_cap"]
theorem section_divisor_chern_cap_prime_divisor_cap
    (k : ℕ) (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom]
    [IsProjective X.hom] [ConnectedSpace X.left]
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (t : Γ(M.obj, ⊤)) (ht : t ≠ 0)
    (E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left)
    (hdivSelf : TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E₀ = 1)
    (hdivOther : ∀ E' : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left, E' ≠ E₀ →
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E' = 0)
    (V : Over (Spec (CommRingCat.of ℂ))) (i : V ⟶ X)
    (hVIntegral : AlgebraicGeometry.IsIntegral V.left)
    (hVClosed : IsClosedImmersion i.left)
    (hVSupport : Set.range i.left = closure ({(E₀ : X.left)} : Set X.left))
    (hVDimension : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (Y : Over (Spec (CommRingCat.of ℂ))) (r : Y ⟶ V)
    (hRProjective : IsProjective r.left)
    (hRBirational : AlgebraicGeometry.Scheme.BirationalOver r.left (𝟙 V.left))
    (hYIntegral : AlgebraicGeometry.IsIntegral Y.left)
    (hYSmooth : SmoothOfRelativeDimension k Y.hom)
    (hYProjective : IsProjective Y.hom)
    (hYConnected : ConnectedSpace Y.left) :
    let candidate := resolvedCycleCandidate X k 1 (fun _ => V) (fun _ => i)
      (fun _ => hVIntegral) (fun _ => hVClosed) (fun _ => hVDimension) (fun _ => Y)
      (fun _ => r) (fun _ => hRProjective) (fun _ => hRBirational) (fun _ => hYIntegral)
      (fun _ => hYSmooth) (fun _ => hYProjective) (fun _ => 1)
    let T := TopCat.of (ComplexPoint X)
    let orientation := analytic_manifold_orientation_fundamental_class (k + 1) X
    letI : T2Space (ComplexPoint X) := orientation.1.2.2.1
    letI : SecondCountableTopology (ComplexPoint X) := orientation.1.2.2.2.1
    letI : IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) ω (ComplexPoint X) :=
      orientation.1.2.2.2.2
    let fundamentalZ : Homology ℤ T (2 * (k + 1)) :=
      Classical.choose (ExistsUnique.exists orientation.2.2.2)
    let fundamentalQ : Homology ℚ T (2 * (k + 1)) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        T (2 * (k + 1)) fundamentalZ
    let lineBundle := generalAnalyticLineBundle X M
    letI : lineBundle.IsContMDiff 𝓘(ℂ, Fin (k + 1) → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic X M).1 (k + 1)
    let c₁ : Cohomology ℤ T 2 :=
      integralFirstChernClass (k + 1) (ComplexPoint X) lineBundle.Fiber
    let c₁Q :=
      (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom c₁)
    let U := ModuleCat.of ℚ ℚ
    let cap := T.singularCap ℚ (λ_ U).inv (λ_ U).hom
      2 (2 * k) (2 * (k + 1)) (by omega)
    candidate = (cap c₁Q).hom fundamentalQ := by
  intro candidate T orientation fundamentalZ fundamentalQ lineBundle c₁ c₁Q A cap
  let : AlgebraicGeometry.IsIntegral V.left := hVIntegral
  let : IsClosedImmersion i.left := hVClosed
  let : AlgebraicGeometry.IsIntegral Y.left := hYIntegral
  let : SmoothOfRelativeDimension k Y.hom := hYSmooth
  let : IsProjective Y.hom := hYProjective
  let : IsProjective r.left := hRProjective
  let : IsProjective V.hom := by
    rw [← Over.w i]
    exact closedSubscheme_isProjective ℂ X.hom i.left
  obtain ⟨U, Z, j, q, a, b, hj, hq, ha, hb, hU, hZ, ⟨z⟩, hambient, hresolution,
    hpreimage⟩ := divisor_resolution_test_neighborhood k X V Y i r hRBirational
  let : IsOpenImmersion j.left := hj
  let : IsClosedImmersion q.left := hq
  let : IsOpenImmersion a.left := ha
  let : IsOpenImmersion b.left := hb
  let : SmoothOfRelativeDimension (k + 1) U.hom := hU
  let : SmoothOfRelativeDimension k Z.hom := hZ
  obtain ⟨α, hα, hdegree⟩ :=
    section_chern_normal_slice k X M t ht E₀ hdivSelf hdivOther V i hVSupport U Z j q z hpreimage
  obtain ⟨c, hcap, hlocal⟩ := relative_divisor_cap_localization k X V Y i hVDimension r
    hRBirational U Z j q z hpreimage a b hambient hresolution α hdegree
  have hc := integral_projective_top_homology_injective k V hVDimension Z a z hlocal
  have hFundamental : fundamentalQ = rationalFundamentalClass (k + 1) X :=
    (rationalFundamentalClass_eq_analytic_orientation (k + 1) X).symm
  let iTop := TopCat.ofHom (Point.continuousMap i)
  let rTop := TopCat.ofHom (Point.continuousMap r)
  have hcomp : TopCat.ofHom (Point.continuousMap (r ≫ i)) = rTop ≫ iTop :=
    TopCat.ext fun y => Point.map_comp_apply r i y
  let P := TopPair.ofSubset (X := T) (Set.range (Point.map i))ᶜ
  have hCandidate : candidate =
      homologyMap ℚ (2 * k) iTop (homologyMap ℚ (2 * k) rTop (rationalFundamentalClass k Y)) := by
    dsimp only [candidate]
    simp only [resolvedCycleCandidate_single, hcomp, homologyMap_comp, LinearMap.comp_apply]
  have hRelative : P.singularCap ℚ (λ_ A).inv (λ_ A).hom 2 (2 * k) (2 * (k + 1)) (by omega) α
      (P.singularHomologyπ A (2 * (k + 1)) fundamentalQ) = homologyMap ℚ (2 * k) iTop c := by
    rw [hFundamental]
    exact hcap.symm
  have hAbsolute : (cap c₁Q).hom fundamentalQ =
      P.singularCap ℚ (λ_ A).inv (λ_ A).hom 2 (2 * k) (2 * (k + 1)) (by omega) α
        (P.singularHomologyπ A (2 * (k + 1)) fundamentalQ) := by
    change P.singularCohomologyπ A ℚ A 2 α = c₁Q at hα
    rw [← hα]
    exact ConcreteCategory.congr_hom
      (TopPair.singularCap_singularCohomologyπ P ℚ (λ_ A).inv (λ_ A).hom
        2 (2 * k) (2 * (k + 1)) (by omega) α) fundamentalQ
  exact hCandidate.trans ((congrArg (homologyMap ℚ (2 * k) iTop) hc.symm).trans
    (hRelative.symm.trans hAbsolute.symm))

end HodgeAtoms

end
