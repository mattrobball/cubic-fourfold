module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import Mathlib.AlgebraicGeometry.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.section_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms

/-- Two irreducible components through a point with an integral domain as local ring agree. -/
private lemma eq_of_mem_irreducibleComponents_of_isDomain_stalk {X : Scheme.{0}} (x : X)
    [IsDomain (X.presheaf.stalk x)] {Z₁ Z₂ : Set X} (h₁ : Z₁ ∈ irreducibleComponents X)
    (h₂ : Z₂ ∈ irreducibleComponents X) (hx₁ : x ∈ Z₁) (hx₂ : x ∈ Z₂) : Z₁ = Z₂ := by
  let η₀ : X := X.fromSpecStalk x (⊥ : PrimeSpectrum (X.presheaf.stalk x))
  have key : ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z = closure {η₀} := by
    intro Z hZ hxZ
    have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    have hη := hZ.1.isGenericPoint_genericPoint hZc
    have hsp : hZ.1.genericPoint ⤳ x := hη.specializes hxZ
    have hmem : hZ.1.genericPoint ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hsp
    obtain ⟨p, hp⟩ := hmem
    have h0 : η₀ ⤳ hZ.1.genericPoint := by
      rw [← hp]
      exact ((PrimeSpectrum.le_iff_specializes _ _).1 bot_le).map (X.fromSpecStalk x).continuous
    have hsub : Z ⊆ closure {η₀} := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.2 h0.mem_closure) isClosed_closure
    exact Set.Subset.antisymm hsub (hZ.2 isIrreducible_singleton.closure hsub)
  exact (key Z₁ h₁ hx₁).trans (key Z₂ h₂ hx₂).symm

/-- The points of the normalization of a component lie on that component. -/
private lemma range_fromNormalization_subset_component {D : Scheme.{0}} (v : Set D)
    (hv : v ∈ irreducibleComponents D)
    [QuasiCompact (D.fromSpecResidueField hv.1.genericPoint)]
    [QuasiSeparated (D.fromSpecResidueField hv.1.genericPoint)] :
    Set.range (D.fromSpecResidueField hv.1.genericPoint).fromNormalization ⊆ v := by
  set g := D.fromSpecResidueField hv.1.genericPoint with hg
  have hvc : IsClosed v := isClosed_of_mem_irreducibleComponents v hv
  have hrange : Set.range g ⊆ v := by
    rw [hg, Scheme.range_fromSpecResidueField]
    exact Set.singleton_subset_iff.2 (hv.1.isGenericPoint_genericPoint hvc).mem
  have hdense : DenseRange g.toNormalization := g.toNormalization.denseRange
  rintro _ ⟨z, rfl⟩
  have hsub : closure (Set.range g.toNormalization) ⊆ g.fromNormalization ⁻¹' v := by
    refine closure_minimal ?_ (hvc.preimage g.fromNormalization.continuous)
    rintro _ ⟨t, rfl⟩
    change g.fromNormalization (g.toNormalization t) ∈ v
    rw [← Scheme.Hom.comp_apply, g.toNormalization_fromNormalization]
    exact hrange ⟨t, rfl⟩
  exact hsub (hdense z)

/-- The line bundle of a section through the smooth locus of a prestable family has degree one
on every geometric fibre and nonnegative degree on every component of every geometric fibre. -/
theorem sectionLineBundle_fiber_degrees {S C : Scheme.{0}} (π : C ⟶ S) [PrestableFamily π]
    (σ : S ⟶ C) (hσ : σ ≫ π = 𝟙 S) (hσclosed : IsClosedImmersion σ)
    (U : C.Opens) (hU : Set.range σ ⊆ U) [SmoothOfRelativeDimension 1 (U.ι ≫ π)]
    (hI : (Scheme.Hom.ker σ).IsEffectiveCartier)
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) :
    letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
    let Ls := (InvertibleSheaf.pullback (pullback.fst π s)).obj hI.toInvertibleSheaf.dual
    InvertibleSheaf.eulerDegree K Ls = ((1 : ℕ) : ℤ) ∧
    ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
      let g := Scheme.fromSpecResidueField (pullback π s) hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
      0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj Ls) := by
  classical
  set D := pullback π s with hD
  intro Ls
  have h1 := eulerDegree_pullback_fiber_dual_ker_section_eq_one π σ hσ hσclosed U hU hI K s
  refine ⟨h1, fun v hv => ?_⟩
  intro g ν
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
  have : PrestableFamily (pullback.snd π s) :=
    inferInstanceAs (PrestableFamily (pullback.snd π s))
  let σs : Spec (.of K) ⟶ D := pullback.lift (s ≫ σ) (𝟙 _)
    (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  have hσsfst : σs ≫ pullback.fst π s = s ≫ σ := pullback.lift_fst _ _ _
  have hσssnd : σs ≫ pullback.snd π s = 𝟙 _ := pullback.lift_snd _ _ _
  set d : D := σs (IsLocalRing.closedPoint K) with hd
  have hsq : IsPullback σs s (pullback.fst π s) σ := by
    refine IsPullback.of_right (h₁₂ := pullback.snd π s) (h₂₂ := π) (v₁₃ := s) ?_ hσsfst
      (IsPullback.of_hasPullback π s).flip
    rw [hσssnd, hσ]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have huniq : ∀ (y : D) (t : S), pullback.fst π s y = σ t → y = d := by
    intro y t hyt
    obtain ⟨z, hz, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hsq y t hyt
    rw [← hz, hd, Subsingleton.elim z (IsLocalRing.closedPoint K)]
  have hdsm : d ∈ (pullback.snd π s).smoothLocus := by
    refine Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd π s ?_
    change pullback.fst π s d ∈ π.smoothLocus
    have hfd : pullback.fst π s d = σ (s (IsLocalRing.closedPoint K)) := by
      rw [hd]
      exact congrArg (fun f : Spec (.of K) ⟶ C => f (IsLocalRing.closedPoint K)) hσsfst
    rw [hfd]
    have hUsm : U ≤ π.smoothLocus := by
      intro c hc
      have : Smooth (U.ι ≫ π) := SmoothOfRelativeDimension.smooth 1 (U.ι ≫ π)
      exact (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus π U).1 this hc
    exact hUsm (hU ⟨_, rfl⟩)
  have : IsDomain (D.presheaf.stalk d) := by
    set V := (pullback.snd π s).smoothLocus with hV
    have : Smooth (V.ι ≫ pullback.snd π s) := inferInstance
    have := isDomain_stalk_of_smooth (V.ι ≫ pullback.snd π s) ⟨d, hdsm⟩
    exact (V.stalkIso ⟨d, hdsm⟩).commRingCatIsoToRingEquiv.toMulEquiv.isDomain_iff.1 this
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π s)
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace (pullback.snd π s)
  have : AlgebraicGeometry.IsNoetherian D := {}
  have : Finite (irreducibleComponents D) := finite_irreducibleComponents_of_isNoetherian
  letI : Fintype (irreducibleComponents D) := Fintype.ofFinite (irreducibleComponents D)
  have hzero : ∀ (w : irreducibleComponents D), d ∉ w.1 →
      let g := D.fromSpecResidueField w.property.1.genericPoint
      letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ pullback.snd π s⟩
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback g.fromNormalization).obj Ls) = 0 := by
    intro w hdw g
    letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ pullback.snd π s⟩
    have hdisj : Disjoint (Set.range (g.fromNormalization ≫ pullback.fst π s)) (Set.range σ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨t, ht⟩
      apply hdw
      have h := huniq (g.fromNormalization z) t ht.symm
      rw [← h]
      exact range_fromNormalization_subset_component w.1 w.2 ⟨z, rfl⟩
    have h := eulerDegree_pullback_dual_ker_section_eq_zero_of_disjoint π σ hσ hσclosed hI K
      (X := g.normalization) (g.fromNormalization ≫ pullback.fst π s)
      (fun h => Set.disjoint_left.1 hdisj (Set.mem_range_self _) h) hdisj
    rw [← LineBundleClass.eulerDegree_mk] at h ⊢
    change LineBundleClass.eulerDegree K (LineBundleClass.mk
      ((InvertibleSheaf.pullback g.fromNormalization).obj
        ((InvertibleSheaf.pullback (pullback.fst π s)).obj hI.toInvertibleSheaf.dual))) = 0
    rw [← LineBundleClass.pullback_mk] at h
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp]
    exact h
  by_cases hdv : d ∈ v
  · have hsum := nodal_euler_degree_sum_normalizations K D (pullback.snd π s) Ls
    rw [Finset.sum_eq_single ⟨v, hv⟩] at hsum
    · rw [h1] at hsum
      exact hsum ▸ zero_le_one
    · intro w _ hw
      refine hzero w fun hdw => hw (Subtype.ext ?_)
      exact eq_of_mem_irreducibleComponents_of_isDomain_stalk d w.2 hv hdw hdv
    · exact fun h => (h (Finset.mem_univ _)).elim
  · exact le_of_eq (hzero ⟨v, hv⟩ hdv).symm
end HodgeAtoms
