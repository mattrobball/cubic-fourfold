module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.Modules.AffineLocal
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- Pull back the degree-one Serre twist along a projective embedding. -/
@[blueprint "projective_has_ample_invertible_sheaf"]
theorem HodgeAtoms.projectiveHasAmpleInvertibleSheaf
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsGrothendieckProjective (X ↘ Spec (.of K))] :
    ∃ H : TauCeti.AlgebraicGeometry.InvertibleSheaf X, HodgeAtoms.IsAmple X H := by
  obtain ⟨E, hE, hfin, i, hi, -⟩ := IsGrothendieckProjective.exists_isClosedImmersion
    (f := X ↘ Spec (.of K))
  haveI := hE
  haveI := hfin
  haveI := hi
  let e : affineProjectiveBundle Γ(Spec (.of K), ⊤) Γ(E, ⊤) ⟶ E.projectiveBundle :=
    colimit.ι ((projectiveBundleGluingData E).functor) ⟨⊤, isAffineOpen_top _⟩
  have he : IsIso e := by
    show IsIso (colimit.ι ((projectiveBundleGluingData E).functor)
      ⟨⊤, isAffineOpen_top _⟩)
    apply (colimit.isColimit ((projectiveBundleGluingData E).functor)).isIso_ι_app_of_isTerminal
    exact IsTerminal.ofUniqueHom
      (fun (U : (Spec (.of K)).affineOpens) => homOfLE (show U.1 ≤ ⊤ from le_top))
      (fun _ _ => rfl)
  haveI := he
  let j : X ⟶ affineProjectiveBundle Γ(Spec (.of K), ⊤) Γ(E, ⊤) := i ≫ inv e
  have hjclosed : IsClosedImmersion j := by
    show IsClosedImmersion (i ≫ inv e)
    infer_instance
  haveI := hjclosed
  have hne : Nonempty (PrimeSpectrum K) := inferInstance
  obtain ⟨x₀⟩ := hne
  obtain ⟨U, hU, hxU, hfinU⟩ := Scheme.Modules.exists_isAffineOpen_finite_sections E x₀
  have hUtop : U = ⊤ := by
    apply top_unique
    intro y _
    have hprime : ∀ z : PrimeSpectrum K, (z : Ideal K) = ⊥ := by
      intro z
      apply le_antisymm _ bot_le
      intro a ha
      rw [Ideal.mem_bot]
      by_contra ha0
      have hne' : (z : Ideal K) ≠ ⊤ := (PrimeSpectrum.isPrime z).ne_top
      refine hne' ((Ideal.eq_top_iff_one _).mpr ?_)
      have h1 : a⁻¹ * a ∈ (z : Ideal K) := Ideal.mul_mem_left (z : Ideal K) a⁻¹ ha
      rwa [inv_mul_cancel₀ ha0] at h1
    have hyx : y = x₀ := PrimeSpectrum.ext ((hprime y).trans (hprime x₀).symm)
    rwa [hyx]
  subst hUtop
  haveI : Module.Finite Γ(Spec (.of K), ⊤) Γ(E, ⊤) := hfinU
  haveI : Algebra.FiniteType
      (SymmetricAlgebra.grading Γ(Spec (.of K), ⊤) Γ(E, ⊤) 0)
      (SymmetricAlgebra Γ(Spec (.of K), ⊤) Γ(E, ⊤)) :=
    AlgebraicGeometry.affineProjectiveBundle.finiteType_symmetricAlgebra
  haveI : CompactSpace ↥(Proj (SymmetricAlgebra.grading Γ(Spec (.of K), ⊤) Γ(E, ⊤))) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero _)
  have hf : ∀ m : Γ(E, ⊤),
      SymmetricAlgebra.ι Γ(Spec (.of K), ⊤) Γ(E, ⊤) m ∈
        SymmetricAlgebra.grading Γ(Spec (.of K), ⊤) Γ(E, ⊤) 1 := by
    intro m
    simpa only [SymmetricAlgebra.grading, pow_one] using LinearMap.mem_range_self _ m
  have hcover :
      ⨆ m : Γ(E, ⊤), Proj.basicOpen (SymmetricAlgebra.grading Γ(Spec (.of K), ⊤) Γ(E, ⊤))
        (SymmetricAlgebra.ι Γ(Spec (.of K), ⊤) Γ(E, ⊤) m) = ⊤ := by
    apply top_unique
    intro y _
    rw [TopologicalSpace.Opens.mem_iSup]
    by_contra hnone
    push_neg at hnone
    have hmem : ∀ m : Γ(E, ⊤),
        SymmetricAlgebra.ι Γ(Spec (.of K), ⊤) Γ(E, ⊤) m ∈
          y.asHomogeneousIdeal := fun m => by
      have h := hnone m
      rw [Proj.mem_basicOpen, not_not] at h
      exact h
    have hsub : Ideal.span
        (Set.range (SymmetricAlgebra.ι Γ(Spec (.of K), ⊤) Γ(E, ⊤))) ≤
        y.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      exact HomogeneousIdeal.mem_iff.mp (hmem m)
    have hle : HomogeneousIdeal.irrelevant _ ≤ y.asHomogeneousIdeal := by
      rw [← _root_.toIdeal_le_toIdeal_iff]
      exact SymmetricAlgebra.irrelevant_le_span_ι.trans hsub
    exact y.not_irrelevant_le hle
  have ha : (TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ⟨Proj.twistingSheaf (SymmetricAlgebra.grading Γ(Spec (.of K), ⊤) Γ(E, ⊤)) (1 : ℤ),
        Proj.isInvertible_twistingSheaf_of_iSup_eq_top
          (fun m ↦ SymmetricAlgebra.ι Γ(Spec (.of K), ⊤) Γ(E, ⊤) m) hf hcover 1⟩).IsAmple :=
    Proj.isAmple_twistingSheaf
      (fun m ↦ SymmetricAlgebra.ι Γ(Spec (.of K), ⊤) Γ(E, ⊤) m) hf hcover one_pos
  obtain ⟨O1, hO1⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ⟨Proj.twistingSheaf (SymmetricAlgebra.grading Γ(Spec (.of K), ⊤) Γ(E, ⊤)) (1 : ℤ),
        Proj.isInvertible_twistingSheaf_of_iSup_eq_top
          (fun m ↦ SymmetricAlgebra.ι Γ(Spec (.of K), ⊤) Γ(E, ⊤) m) hf hcover 1⟩)
  refine ⟨(TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj O1, ?_⟩
  show (TauCeti.AlgebraicGeometry.LineBundleClass.mk
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj O1)).IsAmple
  refine ⟨?_, fun x => ?_⟩
  · exact Topology.IsClosedEmbedding.compactSpace j.isClosedEmbedding
  · obtain ⟨n, hn, L, hL, s, hx, haff⟩ := ha.exists_isAffineOpen_nonvanishingLocus (j x)
    refine ⟨n, hn, (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj L, ?_,
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L.obj).app ⊤ s, ?_, ?_⟩
    · calc TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj L)
        = TauCeti.AlgebraicGeometry.LineBundleClass.pullback j
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) :=
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk j L).symm
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback j
            ((TauCeti.AlgebraicGeometry.LineBundleClass.mk
              ⟨Proj.twistingSheaf (SymmetricAlgebra.grading Γ(Spec (.of K), ⊤) Γ(E, ⊤))
                (1 : ℤ), Proj.isInvertible_twistingSheaf_of_iSup_eq_top
                (fun m ↦ SymmetricAlgebra.ι Γ(Spec (.of K), ⊤) Γ(E, ⊤) m) hf hcover 1⟩) ^ n) := by
          rw [hL]
        _ = (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj O1)) ^ n := by
          rw [← hO1, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow,
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    · exact HodgeAtoms.le_nonvanishingLocus_pullback_unit j L.obj s hx
    · convert haff.preimage j using 1
      exact le_antisymm (HodgeAtoms.nonvanishingLocus_pullback_unit_le j L.obj s)
        (HodgeAtoms.le_nonvanishingLocus_pullback_unit j L.obj s)

