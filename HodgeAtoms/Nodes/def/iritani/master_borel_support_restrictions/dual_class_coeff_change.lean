module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_euler_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.tube_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child4
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Unit

public section

open CategoryTheory Manifold Bundle Set TauCeti MonoidalCategory
open scoped Manifold ContDiff

attribute [local instance high] ModuleCat.instLinear
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

variable {E H G V P Z X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z] [ChartedSpace E Z]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X] [ChartedSpace V X]
  [I.Boundaryless] [J.Boundaryless] [T2Space Z] [T2Space X] [SecondCountableTopology X]
  [CompactSpace Z] [CompactSpace X]

/-- The cap product with the fundamental class of the complex dual class (complexified canonical
Thom class) of a smooth embedding equals the push-forward of the fundamental class. -/
theorem complexDualClass_cap_fundamentalClass
    {f : TauCeti.SmoothEmbedding I J ∞ Z X} {hn : (∞ : ℕ∞ω) ≠ 0}
    {hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E}
    (hf : IsClosed (range f)) {m r d : ℕ}
    (hE : Module.finrank ℝ E = m + 1) (hP : Module.finrank ℝ P = r + 1)
    (hV : Module.finrank ℝ V = d + 1)
    (h : Module.finrank ℝ P + (m + 1) = d + 1)
    (h' : m + 1 + Module.finrank ℝ P = d + 1)
    (heven : Even (Module.finrank ℝ P))
    (oX : Manifold.Orientation J X (Fin (m + 1 + Module.finrank ℝ P)))
    (oZ : Manifold.Orientation I Z (Fin (m + 1))) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    let PT := thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)
    let o := f.normalOrientation hn hdim oX oZ
    let uℂ : PT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ P) :=
      (((singularRelativeCoefficientChange (Int.castRingHom ℂ) PT).1.2
          (Module.finrank ℝ P)).hom
        (TopPair.singularCohomologyLinearCongr
          (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
          PT (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Module.finrank ℝ P) (o.canonicalThomClass rfl)))
    (complexCoefficientCap (TopCat.of X) (Module.finrank ℝ P) (m + 1) (d + 1) h
        (f.dualClassOf hn hdim hf uℂ)).hom
        (((oX.reindex (finCongr h')).toHomologicalOrientation hV).fundamentalClassOver
          hV ℂ) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) (m + 1)).obj
        (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩)
        ((oZ.toHomologicalOrientation hE).fundamentalClassOver hE ℂ) := by
  dsimp only
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  let PT := thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)
  let o := f.normalOrientation hn hdim oX oZ
  let uℂ : PT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ P) :=
    (((singularRelativeCoefficientChange (Int.castRingHom ℂ) PT).1.2
        (Module.finrank ℝ P)).hom
      (TopPair.singularCohomologyLinearCongr
        (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
        PT _ _ (Module.finrank ℝ P) (o.canonicalThomClass rfl)))
  obtain ⟨W, Φ, hΦ, hC⟩ :=
    f.exists_isNormalizedTube_singularCohomologyMap_excisionMap_relDualClassOf
      (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) hn hdim hf
  have hfW := TauCeti.SmoothEmbedding.range_subset_of_apply_zeroSection f hn hdim Φ
    hΦ.apply_zeroSection
  have hK : IsCompact (Subtype.val ⁻¹' range f : Set W) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hf.isCompact (by simpa using hfW)
  have hζ := map_proj_complexCap_tubeFundamentalClass (f := f) (hn := hn) (hdim := hdim)
    (Φ := Φ) (hK := hK) hΦ hE hP hV h h' oX oZ
  let Θ : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ P) :=
    f.relDualClassOf hn hdim hf uℂ
  have hrel := hC (Module.finrank ℝ P) uℂ
  have hΘ : TopPair.singularCohomologyMap
      ((f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ)
      (Module.finrank ℝ P) Θ =
      PT.singularCup ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom 0 (Module.finrank ℝ P)
        (Module.finrank ℝ P) (Nat.zero_add _)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩) 0
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z))) uℂ := by
    have hcomp : TopPair.singularCohomologyMap
        ((f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom ≫
          TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ)
        (Module.finrank ℝ P) Θ =
        TopPair.singularCohomologyMap (f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom
          (Module.finrank ℝ P)
          (TopPair.singularCohomologyMap
            (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ)
            (Module.finrank ℝ P) Θ) := by
      rw [TopPair.singularCohomologyMap_comp]
      rfl
    have hstep : TopPair.singularCohomologyMap (f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom
          (Module.finrank ℝ P)
          (TopPair.singularCohomologyMap
            (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ)
            (Module.finrank ℝ P) Θ) = uℂ := by
      rw [hrel]
      have hcomp2 := TopPair.singularCohomologyMap_comp
        (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (f := (f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom)
        (g := (f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).inv)
        (n := Module.finrank ℝ P)
      have hhi := ConcreteCategory.congr_hom hcomp2 uℂ
      rw [(f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom_inv_id,
        TopPair.singularCohomologyMap_id] at hhi
      simpa [ModuleCat.hom_comp] using hhi.symm
    rw [hcomp, hstep]
    let g : PT.fst ⟶ TopCat.of Z :=
      TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩
    have hcup := TopPair.pullbackCup_apply (P := PT) (K := ℂ) (M := ModuleCat.of ℂ ℂ)
      g (n := Module.finrank ℝ P) (p := 0) (m := Module.finrank ℝ P) (Nat.zero_add _)
      uℂ (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z))
    rw [TopCat.singularCohomologyZeroOne_def]
    have hcup' := hcup
    rw [TopCat.singularCohomologyZeroOne_def] at hcup'
    exact (TopPair.pullbackCup_one PT g (n := Module.finrank ℝ P)
      (Nat.zero_add _) uℂ).symm.trans hcup'
  have hcap := singularCap_tube_fundamentalClassOver (f := f) (hn := hn) (hdim := hdim)
    (W := W) (Φ := Φ) (hΦ := hΦ.apply_zeroSection) (hK := hK)
    (n := Module.finrank ℝ P) (r := 0) (q := m + 1)
    (s := Module.finrank ℝ P) (q' := m + 1) (m := d + 1)
    (hev := heven) (h₀ := by omega) (h₁ := h) (h₂ := h) (h₃ := by omega)
    (oX := (oX.reindex (finCongr h')).toHomologicalOrientation hV) (hnX := hV)
    (u := uℂ)
    (ζ := (oZ.toHomologicalOrientation hE).fundamentalClassOver hE ℂ)
    (hζ := hζ) (ψ := TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z))
    (Θ := Θ) (hΘ := hΘ)
  have hunit := TauCeti.singularCap_unit (X := TopCat.of Z) (C := ModuleCat.{0} ℂ)
    (k := ℂ) (S := 𝟙_ (ModuleCat.{0} ℂ)) (m + 1)
  -- Reassociate the cap with the unit class to obtain the pushforward of the source fundamental
  -- class.
  have hdc := TauCeti.SmoothEmbedding.dualClassOf_def
    (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
    (n := Module.finrank ℝ P) f hn hdim hf uℂ
  rw [hdc]
  change ((TopCat.of X).singularCap ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom
      (Module.finrank ℝ P) (m + 1) (d + 1) h
      ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ P) Θ)).hom
      (((oX.reindex (finCongr h')).toHomologicalOrientation hV).fundamentalClassOver hV ℂ) =
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) (m + 1)).obj
      (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩)
      ((oZ.toHomologicalOrientation hE).fundamentalClassOver hE ℂ)
  refine hcap.trans ?_
  congr 1
  rw [TopCat.singularCohomologyZeroOne_def]
  simpa using congrArg (fun g => (ConcreteCategory.hom g)
    ((oZ.toHomologicalOrientation hE).fundamentalClassOver hE ℂ)) hunit

end HodgeAtoms
