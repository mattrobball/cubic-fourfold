module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
public import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison

public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.standard_complex_orientation_sign
public import TauCeti.Topology.VectorBundle.EulerClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.section_chern_normal_slice.prime_section_normal_image.analytic_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.section_chern_normal_slice.prime_section_normal_image.normal_slice_simple_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.section_chern_normal_slice.prime_section_normal_image.homology_of_simple_zero

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

open AlgebraicGeometry.ComplexPoint

/-- For a simple prime divisor, a continuous section of the analytic line bundle
`generalAnalyticLineBundle X M`, nonzero off `i(V(C))`, takes the positive rational
normal class `ν` to the standard complex local class in the fiber over
`b = j(q(z))`. Here `ν` is the transport, by `relativeHomologyTauCetiIso`, of
`smoothClosedSupportNormalClass U Z q k (k + 1) z` in the local pair `Q` given by
`smoothClosedSupportNeighborhoodPair`, mapped to the support pair `P` by `f`; the
section induces `σ : P ⟶ TauCeti.thomPair ℂ L.Fiber` by
`TauCeti.thomPairMapOfNeZero`, and the local class is
`standardComplexLocalClass ℚ 1`, transported by the same comparison, carried by
`puncturedOneToComplexPair ℂ` (coordinate evaluation only) and then by
`TauCeti.fiberThomPairMap ℂ L.Fiber b`. -/
@[blueprint "prime_section_normal_image"]
theorem prime_section_normal_image
    (k : ℕ) (X : Over (Spec ↧ℂ))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom]
    [IsProjective X.hom] [ConnectedSpace X.left]
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (t : Γ(M.obj, ⊤)) (ht : t ≠ 0)
    (E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left)
    (hself : TauCeti.AlgebraicGeometry.WeilDivisor.coeff
      (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E₀ = 1)
    (hother : ∀ E' : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left, E' ≠ E₀ →
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E' = 0)
    (V : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral V.left] (i : V ⟶ X) [IsClosedImmersion i.left]
    (hsupport : Set.range i.left = closure ({(E₀ : X.left)} : Set X.left))
    (U Z : Over (Spec ↧ℂ)) (j : U ⟶ X) [IsOpenImmersion j.left]
    (q : Z ⟶ U) [IsClosedImmersion q.left]
    [SmoothOfRelativeDimension (k + 1) U.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint Z)
    (hpreimage : ∀ x : ComplexPoint U,
      Point.map j x ∈ Set.range (Point.map i) ↔ x ∈ Set.range (Point.map q)) :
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
    let L := generalAnalyticLineBundle X M
    let b := Point.map j (Point.map q z)
    ∃ (s : ∀ x, L.Fiber x) (hs : Continuous fun x => Bundle.TotalSpace.mk' ℂ x (s x))
      (hS : ∀ x ∉ Set.range (Point.map i), s x ≠ 0),
      let σ : P ⟶ TauCeti.thomPair ℂ L.Fiber := TauCeti.thomPairMapOfNeZero ⟨_, hs⟩ hS
      (TopPair.singularHomologyMap (f ≫ σ) A 2).hom ν =
        (TopPair.singularHomologyMap
          (puncturedOneToComplexPair ℂ ≫ TauCeti.fiberThomPairMap ℂ L.Fiber b) A 2).hom
          ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ 1) 2).hom
            (standardComplexLocalClass ℚ 1)) := by
  intro P W Q f A ν L b
  obtain ⟨s, hs, hS, hcoord⟩ :=
    prime_section_analytic_section k X M t ht E₀ hother V i hsupport
  obtain ⟨hg0, c, hc, hderiv⟩ :=
    prime_section_normal_slice_simple_zero k X M t ht E₀ hself hother V i hsupport U Z j q z hpreimage
  refine ⟨s, hs, hS, ?_⟩
  apply section_normal_image_of_simple_zero k X V U Z i j q z hpreimage L s hs hS
  let α := L.indexAt b
  let e := smoothClosedSupportRestrictionChart U Z q k (k + 1) z ⊤
  have hsrc : Point.map q z ∈ e.source :=
    smoothClosedSupportRestrictionChart_mem_source U Z q k (k + 1) z ⊤ (by trivial)
  have hctr : e (Point.map q z) = (localChart Z k z z, (0 : Fin (k + 1 - k) → ℂ)) :=
    smoothClosedSupportRestrictionChart_center U Z q k (k + 1) z ⊤
  have he_cont : ContinuousAt
      (fun u : ℂ => Point.map j (e.symm (localChart Z k z z, fun _ : Fin (k + 1 - k) => u))) 0 := by
    let φ : ℂ → (Fin k → ℂ) × (Fin (k + 1 - k) → ℂ) :=
      fun u => (localChart Z k z z, fun _ : Fin (k + 1 - k) => u)
    have htarget : φ 0 ∈ e.target := by
      change (localChart Z k z z, (0 : Fin (k + 1 - k) → ℂ)) ∈ e.target
      rw [← hctr]
      exact e.map_source hsrc
    have hpair : ContinuousAt φ 0 :=
      continuousAt_const.prodMk (continuous_pi fun _ => continuous_id).continuousAt
    have hsymm : ContinuousAt (e.symm ∘ φ) 0 :=
      ContinuousAt.comp (f := φ) (e.continuousAt_symm htarget) hpair
    exact (Point.continuous_map j).continuousAt.comp hsymm
  have hval0 : Point.map j (e.symm (localChart Z k z z, (0 : Fin (k + 1 - k) → ℂ))) = b := by
    change Point.map j (e.symm (localChart Z k z z, 0)) = Point.map j (Point.map q z)
    rw [← hctr, e.left_inv hsrc]
  have hev : (fun u : ℂ =>
      (L.localTriv α ⟨Point.map j (e.symm (localChart Z k z z, fun _ => u)),
        s (Point.map j (e.symm (localChart Z k z z, fun _ => u)))⟩).2) =ᶠ[nhds 0]
      (fun u : ℂ =>
        Point.evaluate ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).X α)
          (Scheme.Modules.trivializationCoordinate M.obj
            ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj).iso α)
            (𝟙 _) (M.obj.presheaf.map (homOfLE le_top).op t))
          (Point.map j (e.symm (localChart Z k z z, fun _ => u)))) := by
    have hmem0 : (fun u : ℂ => Point.map j (e.symm (localChart Z k z z, fun _ : Fin (k + 1 - k) => u))) 0 ∈
        L.baseSet α := by
      change Point.map j (e.symm (localChart Z k z z, (0 : Fin (k + 1 - k) → ℂ))) ∈ L.baseSet α
      rw [hval0]
      exact L.mem_baseSet_at b
    filter_upwards [he_cont ((L.isOpen_baseSet α).mem_nhds hmem0)] with u hu
    exact hcoord α _ hu
  refine ⟨?_, c, hc, hderiv.congr_of_eventuallyEq hev⟩
  rw [hev.self_of_nhds]
  exact hg0

end HodgeAtoms
