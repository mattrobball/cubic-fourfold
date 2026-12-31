module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_continuity
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalCubicFiber_smoothOfRelativeDimension
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_scheme_iso
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_pullback_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The inverse-induced cohomology isomorphism carries the Hodge components of the universal
fiber onto those of the projective zero set. -/
@[blueprint "def.cubic_fourfold.analytic_transport.hodge_hyperplane.hodge_pieces"]
theorem universalCubicFiber_hodge_pieces
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : IsCubicFormPoint F hhom b)
    (ψ : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
        cubicFourfoldComplexPoints F hF hhom)
    (_hψ : IsAmbientComparison b (fun x => (ψ x).1)) :
    haveI := universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth b hb
    letI : SmoothOfRelativeDimension 4
        ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1).hom :=
      (cubicFourfoldComplexPointsAnalyticBridge F hF hhom hsmooth).2.1
    let Xsch : Over (Spec (CommRingCat.of ℂ)) := Over.mk
      (pullback.snd «def.parameter_space_of_cubics.universal_hypersurface».hom b)
    haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ω (ComplexPoint Xsch) :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint Xsch))
    let hη := cubicCoordinateBijection F hF hhom
    let hc := cubicCoordinateContinuity F hF hhom hη.choose hη.choose_spec
    let eY : cubicFourfoldComplexPoints F hF hhom ≃ₜ
        ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) :=
      { toEquiv := hη.choose, continuous_toFun := hc.1, continuous_invFun := hc.2 }
    letI : ChartedSpace (Fin 4 → ℂ) (↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)) :=
      eY.symm.chartedSpace
    haveI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)) := by
      have hdeck : ∀ z w, eY.symm z = eY.symm w →
          ∃ φ, ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω φ z ∧
            φ z = w ∧ eY.symm ∘ φ =ᶠ[nhds z] eY.symm := by
        intro z w hzw
        refine ⟨id, contMDiffAt_id, eY.symm.injective hzw, ?_⟩
        exact Filter.EventuallyEq.rfl
      exact eY.symm.isLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
        (hg := eY.symm.surjective.hasRightInverse.choose_spec) hdeck
    haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)) :=
      IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
        (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω
          (↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)))
    letI : CompactSpace ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F) :=
      isCompact_iff_compactSpace.mp (TauCeti.isCompact_complexProjectiveZeroLocus fun _ : Fin 1 => F)
    letI : CompactSpace (cubicFourfoldComplexPoints F hF hhom) :=
      inferInstanceAs (CompactSpace ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F))
    haveI : T2Space (Projectivization ℂ (Fin 6 → ℂ)) :=
      @Projectivization.instT2Space ℂ (Fin 6 → ℂ) _ _ _ _ _ _ _ _ _
    letI : T2Space (cubicFourfoldComplexPoints F hF hhom) :=
      inferInstanceAs (T2Space ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F))
    letI : T2Space (ComplexPoint Xsch) := ψ.isEmbedding.t2Space
    letI : CompactSpace (ComplexPoint Xsch) := ψ.symm.compactSpace
    let X : TopCat.{0} := TopCat.of (ComplexPoint Xsch)
    let T : TopCat.{0} := cubicFourfoldComplexPoints F hF hhom
    let fInv : T ⟶ X := TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩
    (∀ p q : ℕ,
      Submodule.map ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q)).map fInv.op).hom
        ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Xsch)).2 p q) =
      ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F))).2 p q)) := by
  intro Xsch hη hc eY X T fInv
  intro p q
  let φ := («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom b hb).1
  haveI : SmoothOfRelativeDimension 4 Xsch.hom :=
    universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth b hb
  haveI : SmoothOfRelativeDimension 4
      ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1).hom :=
    (cubicFourfoldComplexPointsAnalyticBridge F hF hhom hsmooth).2.1
  letI : ChartedSpace (Fin 4 → ℂ) (cubicFourfoldComplexPoints F hF hhom) :=
    eY.symm.chartedSpace
  haveI : T2Space (Projectivization ℂ (Fin 6 → ℂ)) :=
    @Projectivization.instT2Space ℂ (Fin 6 → ℂ) _ _ _ _ _ _ _ _ _
  haveI : T2Space (cubicFourfoldComplexPoints F hF hhom) :=
    inferInstanceAs (T2Space ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F))
  haveI : T2Space (ComplexPoint Xsch) := ψ.isEmbedding.t2Space
  letI : CompactSpace ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_complexProjectiveZeroLocus fun _ : Fin 1 => F)
  letI : CompactSpace (cubicFourfoldComplexPoints F hF hhom) :=
    inferInstanceAs (CompactSpace ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F))
  letI : CompactSpace (ComplexPoint Xsch) := ψ.symm.compactSpace
  have hφhomCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω
      (Point.continuousMap φ.hom) :=
    complexPoint_map_contMDiff _ _ φ.hom 4 4
  have hφinvCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω
      (Point.continuousMap φ.inv) :=
    complexPoint_map_contMDiff _ _ φ.inv 4 4
  have hdeck : ∀ z w : ComplexPoint
        ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1),
      eY.symm z = eY.symm w →
      ∃ φc : ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) →
          ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1),
        ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω φc z ∧ φc z = w ∧
          eY.symm ∘ φc =ᶠ[nhds z] eY.symm := by
    intro z w hzw
    exact ⟨id, contMDiffAt_id, eY.symm.injective hzw, Filter.EventuallyEq.rfl⟩
  haveI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (cubicFourfoldComplexPoints F hF hhom) :=
    eY.symm.isLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
      (hg := eY.symm.surjective.hasRightInverse.choose_spec) hdeck
  haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (cubicFourfoldComplexPoints F hF hhom) :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
      (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (cubicFourfoldComplexPoints F hF hhom))
  haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Xsch) :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
      (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint Xsch))
  have heYsCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω eY.symm :=
    eY.symm.isLocalHomeomorph.contMDiff_chartedSpaceOfRightInverse
      (hg := eY.symm.surjective.hasRightInverse.choose_spec) hdeck
  have heYCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω eY := by
    intro y
    have hf := (eY.symm.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceOfRightInverse
      (hg := eY.symm.surjective.hasRightInverse.choose_spec) hdeck) (eY y)
    have hloc := hf.contMDiffAt_localInverse
    rw [eY.symm_apply_apply] at hloc
    apply hloc.congr_of_eventuallyEq
    have hev := hf.localInverse_eventuallyEq_right
    rw [eY.symm_apply_apply] at hev
    have hmem : y ∈ hf.localInverse.source := by
      have h1 : eY.symm (eY y) ∈ hf.localInverse.source := hf.localInverse_mem_source
      rwa [eY.symm_apply_apply] at h1
    filter_upwards [hf.localInverse_open_source.eventually_mem hmem, hev] with t ht ht2
    apply eY.symm.injective
    rw [eY.symm_apply_apply]
    exact ht2.symm
  have hψeq : ∀ x, ψ x = eY.symm (Point.map φ.hom x) := by
    intro x
    exact (ambientComparison_factorization F hF hhom b φ
      («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom b hb).2.1
      hη.choose hη.choose_spec).2 (fun x => ψ x) _hψ x
  have hψCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω ψ := by
    apply ContMDiff.congr (heYsCD.comp hφhomCD)
    intro x
    exact hψeq x
  have hψseq : ∀ t, ψ.symm t = Point.map φ.inv (eY t) := by
    intro t
    apply ψ.injective
    rw [ψ.apply_symm_apply, hψeq]
    have hpt : Point.map φ.hom (Point.map φ.inv (eY t)) = eY t := by
      apply Over.OverMorphism.ext
      show ((eY t).left ≫ φ.inv.left) ≫ φ.hom.left = (eY t).left
      rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id]
      exact Category.comp_id _
    rw [hpt, eY.symm_apply_apply]
  have hψsCD : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω ψ.symm := by
    apply ContMDiff.congr (hφinvCD.comp heYCD)
    intro t
    exact hψseq t
  have pullback_mem : ∀ {M N : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
      [ChartedSpace (Fin 4 → ℂ) M] [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω M]
      [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ M]
      [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
      [ChartedSpace (Fin 4 → ℂ) N] [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω N]
      [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ N]
      (f : M → N) (hf : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω f)
      (p q : ℕ) (y : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (p + q)).obj (Opposite.op (TopCat.of N)))
      (hy : y ∈ (deRhamClass (E := Fin 4 → ℂ) N).2 p q),
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (p + q)).map (Opposite.op (TopCat.ofHom ⟨f, hf.continuous⟩))).hom y ∈
        (deRhamClass (E := Fin 4 → ℂ) M).2 p q := by
    intro M N _ _ _ _ _ _ _ _ _ _ _ _ f hf p q y hy
    have hfRω : ContMDiff 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ω f := by
      simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ
    have hfR : ContMDiff 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ∞ f :=
      hfRω.of_le le_top
    have hJ : TauCeti.IsPseudoholomorphic
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) M)
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) N) f :=
      TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
        (hf.mdifferentiable (by simp))
    rw [deRhamClass_snd_eq_map_hodgePiece] at hy
    rw [deRhamClass_snd_eq_map_hodgePiece]
    obtain ⟨c, hc, hcy⟩ := hy
    obtain ⟨θ, hθtype, hθmk⟩ := (TauCeti.complexDeRhamCohomology.mem_hodgePiece_iff
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) N) rfl c).mp hc
    let ξform : TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℂ) M ℂ (p + q) :=
      TauCeti.SmoothForm.mpullback f hfR θ.val
    have hξclosed : ξform.IsClosed :=
      TauCeti.SmoothForm.IsClosed.mpullback
        ((TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero θ.val).2
          ((TauCeti.mem_complexClosedForms (I := 𝓘(ℝ, Fin 4 → ℂ)) θ.val).mp θ.property)) f hfR
    have hξtype : ξform.IsOfType
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) M) p q :=
      TauCeti.SmoothForm.IsOfType.mpullback hfR hJ hθtype
    let ξ : TauCeti.complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) M (p + q) :=
      ⟨ξform, (TauCeti.mem_complexClosedForms (I := 𝓘(ℝ, Fin 4 → ℂ)) ξform).2
        ((TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero ξform).1 hξclosed)⟩
    have hnat := complexDeRhamComparison_pullback 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ)
      M N f hfR (p + q) θ ξ rfl
    refine ⟨TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) (p + q) ξ,
      TauCeti.complexDeRhamCohomology.mk_mem_hodgePiece _ hξtype, ?_⟩
    rw [hnat, hθmk, hcy, TauCeti.singularCohomologyFunctor_map]
    rfl
  apply le_antisymm
  · rintro z ⟨y, hy, rfl⟩
    exact pullback_mem ψ.symm hψsCD p q y hy
  · intro z hz
    refine ⟨((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (p + q)).map
        (Opposite.op (TopCat.ofHom ⟨ψ, ψ.continuous⟩))).hom z,
      pullback_mem ψ hψCD p q z hz, ?_⟩
    have hfwd : (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) ≫
        (TopCat.ofHom ⟨ψ, ψ.continuous⟩) = 𝟙 _ :=
      TopCat.hom_ext (ContinuousMap.ext fun t => ψ.apply_symm_apply t)
    have hcomp := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩)
      (TopCat.ofHom ⟨ψ, ψ.continuous⟩) (p + q)
    rw [hfwd, TopCat.singularCohomologyMap_id] at hcomp
    rw [TauCeti.singularCohomologyFunctor_map, TauCeti.singularCohomologyFunctor_map]
    change (TopCat.singularCohomologyMap (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) (p + q)).hom
        ((TopCat.singularCohomologyMap (TopCat.ofHom ⟨ψ, ψ.continuous⟩) (p + q)).hom z) = z
    have h2 := ConcreteCategory.congr_hom hcomp z
    exact h2.symm

end HodgeAtoms
