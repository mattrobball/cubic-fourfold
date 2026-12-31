module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The resolved rational cycle classes of the zero divisors of two nonzero sections of the
same invertible sheaf on a smooth connected projective complex variety agree. The finite list
of prime divisors may enumerate the union of the two supports; coefficients are the full orders
of vanishing, and each component is represented by any smooth projective birational resolution. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent"]
theorem section_divisor_class_independent
    (k : ℕ) (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom]
    [IsProjective X.hom] [ConnectedSpace X.left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (s t : Γ(L.obj, ⊤)) (hs : s ≠ 0) (ht : t ≠ 0) :
    let Dₛ := OfflineLineSectionDivisor.lineBundleSectionDivisor
      (d := k + 1) L.obj s hs
    let Dₜ := OfflineLineSectionDivisor.lineBundleSectionDivisor
      (d := k + 1) L.obj t ht
    ∀ (m : ℕ) (E : Fin m → TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left),
      (∀ E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left,
        (TauCeti.AlgebraicGeometry.WeilDivisor.coeff Dₛ E₀ ≠ 0 ∨
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff Dₜ E₀ ≠ 0) ↔ ∃ j, E j = E₀) →
      Function.Injective E →
      ∀ (V : Fin m → Over (Spec (CommRingCat.of ℂ)))
        (i : ∀ j, V j ⟶ X)
        (hVIntegral : ∀ j, AlgebraicGeometry.IsIntegral (V j).left)
        (hVClosed : ∀ j, IsClosedImmersion (i j).left)
        (hVSupport : ∀ j, Set.range (i j).left = closure ({(E j : X.left)} : Set X.left))
        (hVDimension : ∀ j, topologicalKrullDim (V j).left = (k : WithBot ℕ∞))
        (Y : Fin m → Over (Spec (CommRingCat.of ℂ)))
        (r : ∀ j, Y j ⟶ V j)
        (hRProjective : ∀ j, IsProjective (r j).left)
        (hRBirational : ∀ j,
          AlgebraicGeometry.Scheme.BirationalOver (r j).left (𝟙 (V j).left))
        (hYIntegral : ∀ j, AlgebraicGeometry.IsIntegral (Y j).left)
        (hYSmooth : ∀ j, SmoothOfRelativeDimension k (Y j).hom)
        (hYProjective : ∀ j, IsProjective (Y j).hom)
        (hYConnected : ∀ j, ConnectedSpace (Y j).left),
        resolvedCycleCandidate X k m V i hVIntegral hVClosed hVDimension Y r
          hRProjective hRBirational hYIntegral hYSmooth hYProjective
          (fun j => ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff Dₛ (E j) : ℤ) : ℚ)) =
        resolvedCycleCandidate X k m V i hVIntegral hVClosed hVDimension Y r
          hRProjective hRBirational hYIntegral hYSmooth hYProjective
          (fun j => ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff Dₜ (E j) : ℤ) : ℚ)) := by
  classical
  intro D_s D_t
  intro m E hUnion hInj V i hVIntegral hVClosed hVSupport hVDimension Y r hRProjective hRBirational hYIntegral hYSmooth hYProjective hYConnected
  -- Filtered enumeration for D_s.
  let Fs := Finset.univ.filter (fun j => TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (E j) ≠ 0)
  let m_s := Fs.card
  let e_s : Fin m_s ≃ ↥Fs := (Finset.equivFin Fs).symm
  let Es : Fin m_s → TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left := fun j => E (e_s j).1
  have hEs_mem : ∀ j, (e_s j).1 ∈ Fs := fun j => (e_s j).2
  have hEs_coeff_ne : ∀ j, TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (Es j) ≠ 0 := fun j =>
    Finset.mem_filter.mp (e_s j).2 |>.2
  have hEs_inj : Function.Injective Es := by
    intro a b hab
    have ha : (e_s a).1 = (e_s b).1 := hInj hab
    have : e_s a = e_s b := Subtype.ext ha
    exact e_s.injective this
  have hExactS : ∀ E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s E₀ ≠ 0 ↔ ∃ j, Es j = E₀ := by
    intro E₀
    constructor
    · intro hne
      have hmem : (TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s E₀ ≠ 0 ∨ TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t E₀ ≠ 0) ↔ ∃ j, E j = E₀ := hUnion E₀
      obtain ⟨j₀, hj₀⟩ := (hmem.mp (Or.inl hne))
      have hj₀_mem : j₀ ∈ Fs := by
        simp only [Fs, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hj₀]; exact hne
      let x₀ : ↥Fs := ⟨j₀, hj₀_mem⟩
      let j' : Fin m_s := e_s.symm x₀
      exact ⟨j', by
        have h : e_s j' = x₀ := Equiv.apply_symm_apply e_s x₀
        simp only [Es, h]
        exact hj₀⟩
    · intro hex
      obtain ⟨j, hj⟩ := hex
      have : TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (Es j) ≠ 0 := hEs_coeff_ne j
      rwa [hj] at this
  let Vs : Fin m_s → Over (Spec (CommRingCat.of ℂ)) := fun j => V (e_s j).1
  let i_s : ∀ j, Vs j ⟶ X := fun j => i (e_s j).1
  let Ys : Fin m_s → Over (Spec (CommRingCat.of ℂ)) := fun j => Y (e_s j).1
  let r_s : ∀ j, Ys j ⟶ Vs j := fun j => r (e_s j).1
  have hVsInt : ∀ j, AlgebraicGeometry.IsIntegral (Vs j).left := fun j => hVIntegral (e_s j).1
  have hVsClosed : ∀ j, IsClosedImmersion (i_s j).left := fun j => hVClosed (e_s j).1
  have hVsSupp : ∀ j, Set.range (i_s j).left = closure ({(Es j : X.left)} : Set X.left) := fun j => hVSupport (e_s j).1
  have hVsDim : ∀ j, topologicalKrullDim (Vs j).left = (k : WithBot ℕ∞) := fun j => hVDimension (e_s j).1
  have hYsInt : ∀ j, AlgebraicGeometry.IsIntegral (Ys j).left := fun j => hYIntegral (e_s j).1
  have hYsSmooth : ∀ j, SmoothOfRelativeDimension k (Ys j).hom := fun j => hYSmooth (e_s j).1
  have hYsProj : ∀ j, IsProjective (Ys j).hom := fun j => hYProjective (e_s j).1
  have hYsConn : ∀ j, ConnectedSpace (Ys j).left := fun j => hYConnected (e_s j).1
  have hRsProj : ∀ j, IsProjective (r_s j).left := fun j => hRProjective (e_s j).1
  have hRsBir : ∀ j, AlgebraicGeometry.Scheme.BirationalOver (r_s j).left (𝟙 (Vs j).left) := fun j => hRBirational (e_s j).1
  -- Similarly for D_t.
  let Ft := Finset.univ.filter (fun j => TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (E j) ≠ 0)
  let m_t := Ft.card
  let e_t : Fin m_t ≃ ↥Ft := (Finset.equivFin Ft).symm
  let Et : Fin m_t → TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left := fun j => E (e_t j).1
  have hEt_coeff_ne : ∀ j, TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (Et j) ≠ 0 := fun j =>
    Finset.mem_filter.mp (e_t j).2 |>.2
  have hEt_inj : Function.Injective Et := by
    intro a b hab
    have ha : (e_t a).1 = (e_t b).1 := hInj hab
    have : e_t a = e_t b := Subtype.ext ha
    exact e_t.injective this
  have hExactT : ∀ E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t E₀ ≠ 0 ↔ ∃ j, Et j = E₀ := by
    intro E₀
    constructor
    · intro hne
      have hmem : (TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s E₀ ≠ 0 ∨ TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t E₀ ≠ 0) ↔ ∃ j, E j = E₀ := hUnion E₀
      obtain ⟨j₀, hj₀⟩ := (hmem.mp (Or.inr hne))
      have hj₀_mem : j₀ ∈ Ft := by
        simp only [Ft, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hj₀]; exact hne
      let x₀ : ↥Ft := ⟨j₀, hj₀_mem⟩
      let j' : Fin m_t := e_t.symm x₀
      exact ⟨j', by
        have h : e_t j' = x₀ := Equiv.apply_symm_apply e_t x₀
        simp only [Et, h]
        exact hj₀⟩
    · intro hex
      obtain ⟨j, hj⟩ := hex
      have : TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (Et j) ≠ 0 := hEt_coeff_ne j
      rwa [hj] at this
  let Vt : Fin m_t → Over (Spec (CommRingCat.of ℂ)) := fun j => V (e_t j).1
  let i_t : ∀ j, Vt j ⟶ X := fun j => i (e_t j).1
  let Yt : Fin m_t → Over (Spec (CommRingCat.of ℂ)) := fun j => Y (e_t j).1
  let r_t : ∀ j, Yt j ⟶ Vt j := fun j => r (e_t j).1
  have hVtInt : ∀ j, AlgebraicGeometry.IsIntegral (Vt j).left := fun j => hVIntegral (e_t j).1
  have hVtClosed : ∀ j, IsClosedImmersion (i_t j).left := fun j => hVClosed (e_t j).1
  have hVtSupp : ∀ j, Set.range (i_t j).left = closure ({(Et j : X.left)} : Set X.left) := fun j => hVSupport (e_t j).1
  have hVtDim : ∀ j, topologicalKrullDim (Vt j).left = (k : WithBot ℕ∞) := fun j => hVDimension (e_t j).1
  have hYtInt : ∀ j, AlgebraicGeometry.IsIntegral (Yt j).left := fun j => hYIntegral (e_t j).1
  have hYtSmooth : ∀ j, SmoothOfRelativeDimension k (Yt j).hom := fun j => hYSmooth (e_t j).1
  have hYtProj : ∀ j, IsProjective (Yt j).hom := fun j => hYProjective (e_t j).1
  have hYtConn : ∀ j, ConnectedSpace (Yt j).left := fun j => hYConnected (e_t j).1
  have hRtProj : ∀ j, IsProjective (r_t j).left := fun j => hRProjective (e_t j).1
  have hRtBir : ∀ j, AlgebraicGeometry.Scheme.BirationalOver (r_t j).left (𝟙 (Vt j).left) := fun j => hRBirational (e_t j).1
  -- Apply Chern cap to the filtered enumerations.
  have hCapS := (section_divisor_chern_cap k X L s hs).2 m_s Es hExactS hEs_inj Vs i_s hVsInt hVsClosed hVsSupp hVsDim Ys r_s hRsProj hRsBir hYsInt hYsSmooth hYsProj hYsConn
  have hCapT := (section_divisor_chern_cap k X L t ht).2 m_t Et hExactT hEt_inj Vt i_t hVtInt hVtClosed hVtSupp hVtDim Yt r_t hRtProj hRtBir hYtInt hYtSmooth hYtProj hYtConn
  have hEqS : resolvedCycleCandidate X k m V i hVIntegral hVClosed hVDimension Y r hRProjective hRBirational hYIntegral hYSmooth hYProjective
      (fun j => ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (E j) : ℤ) : ℚ))
      = resolvedCycleCandidate X k m_s Vs i_s hVsInt hVsClosed hVsDim Ys r_s hRsProj hRsBir hYsInt hYsSmooth hYsProj
        (fun j => ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (Es j) : ℤ) : ℚ)) := by
    classical
    unfold HodgeAtoms.resolvedCycleCandidate
    have hzeroS : ∀ j ∉ Fs, ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (E j) : ℤ) : ℚ) = 0 := by
      intro j hj
      have h0 : TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (E j) = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [h0]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => by
      have hz : ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (E x) : ℤ) : ℚ) = 0 := hzeroS x hx
      simp [hz])]
    -- Now relate Fs sum to Fin m_s sum via equiv
    have h1 : (∑ x ∈ Fs, ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (E x) : ℤ) : ℚ) • (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r x ≫ i x))) ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of (AlgebraicGeometry.ComplexPoint (Y x))) (2 * k) (Classical.choose (ExistsUnique.exists (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y x)).2.2.2))))) = (∑ j' : Fin m_s, ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (Es j') : ℤ) : ℚ) • (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r_s j' ≫ i_s j'))) ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of (AlgebraicGeometry.ComplexPoint (Ys j'))) (2 * k) (Classical.choose (ExistsUnique.exists (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Ys j')).2.2.2))))) := by
      let f : Fin m → AlgebraicTopology.Singular.Homology ℚ (TopCat.of (AlgebraicGeometry.ComplexPoint X)) (2 * k) := fun x =>
        ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (E x) : ℤ) : ℚ) • (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r x ≫ i x))) ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of (AlgebraicGeometry.ComplexPoint (Y x))) (2 * k) (Classical.choose (ExistsUnique.exists (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y x)).2.2.2))))
      have h2 : (∑ x ∈ Fs, f x) = ∑ x : ↥Fs, f x.val := (Finset.sum_coe_sort Fs f).symm
      have h3 : (∑ j' : Fin m_s, f (e_s j').val) = (∑ j' : Fin m_s, ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (Es j') : ℤ) : ℚ) • (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r_s j' ≫ i_s j'))) ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of (AlgebraicGeometry.ComplexPoint (Ys j'))) (2 * k) (Classical.choose (ExistsUnique.exists (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Ys j')).2.2.2))))) := by
        apply Finset.sum_congr rfl
        intro j' _
        rfl
      rw [← h3]
      rw [Fintype.sum_equiv e_s (fun j' => ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_s (Es j') : ℤ) : ℚ) • (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r_s j' ≫ i_s j'))) ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of (AlgebraicGeometry.ComplexPoint (Ys j'))) (2 * k) (Classical.choose (ExistsUnique.exists (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Ys j')).2.2.2))))) (fun x : ↥Fs => f x.val) (fun j' => rfl)]
      rw [← h2]
    exact h1
  have hEqT : resolvedCycleCandidate X k m V i hVIntegral hVClosed hVDimension Y r hRProjective hRBirational hYIntegral hYSmooth hYProjective
      (fun j => ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (E j) : ℤ) : ℚ))
      = resolvedCycleCandidate X k m_t Vt i_t hVtInt hVtClosed hVtDim Yt r_t hRtProj hRtBir hYtInt hYtSmooth hYtProj
        (fun j => ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (Et j) : ℤ) : ℚ)) := by
    classical
    unfold HodgeAtoms.resolvedCycleCandidate
    have hzeroT : ∀ j ∉ Ft, ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (E j) : ℤ) : ℚ) = 0 := by
      intro j hj
      have h0 : TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (E j) = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [h0]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => by
      have hz : ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (E x) : ℤ) : ℚ) = 0 := hzeroT x hx
      simp [hz])]
    have h1 : (∑ x ∈ Ft, ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (E x) : ℤ) : ℚ) • (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r x ≫ i x))) ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of (AlgebraicGeometry.ComplexPoint (Y x))) (2 * k) (Classical.choose (ExistsUnique.exists (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y x)).2.2.2))))) = (∑ j' : Fin m_t, ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (Et j') : ℤ) : ℚ) • (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r_t j' ≫ i_t j'))) ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of (AlgebraicGeometry.ComplexPoint (Yt j'))) (2 * k) (Classical.choose (ExistsUnique.exists (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Yt j')).2.2.2))))) := by
      let f : Fin m → AlgebraicTopology.Singular.Homology ℚ (TopCat.of (AlgebraicGeometry.ComplexPoint X)) (2 * k) := fun x =>
        ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (E x) : ℤ) : ℚ) • (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r x ≫ i x))) ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of (AlgebraicGeometry.ComplexPoint (Y x))) (2 * k) (Classical.choose (ExistsUnique.exists (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y x)).2.2.2))))
      have h2 : (∑ x ∈ Ft, f x) = ∑ x : ↥Ft, f x.val := (Finset.sum_coe_sort Ft f).symm
      have h3 : (∑ j' : Fin m_t, f (e_t j').val) = (∑ j' : Fin m_t, ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (Et j') : ℤ) : ℚ) • (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r_t j' ≫ i_t j'))) ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of (AlgebraicGeometry.ComplexPoint (Yt j'))) (2 * k) (Classical.choose (ExistsUnique.exists (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Yt j')).2.2.2))))) := by
        apply Finset.sum_congr rfl
        intro j' _
        rfl
      rw [← h3]
      rw [Fintype.sum_equiv e_t (fun j' => ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D_t (Et j') : ℤ) : ℚ) • (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r_t j' ≫ i_t j'))) ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of (AlgebraicGeometry.ComplexPoint (Yt j'))) (2 * k) (Classical.choose (ExistsUnique.exists (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Yt j')).2.2.2))))) (fun x : ↥Ft => f x.val) (fun j' => rfl)]
      rw [← h2]
    exact h1
  rw [hEqS, hEqT, hCapS, hCapT]

end HodgeAtoms
