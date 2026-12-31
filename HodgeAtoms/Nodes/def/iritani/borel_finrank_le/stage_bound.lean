module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_thom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
import HodgeAtoms.Nodes.«def».iritani.borel_finrank_le.e0_homeomorph
import HodgeAtoms.Nodes.«def».iritani.seidel_space.low_degree_sphere
import StacksFrontier.AlgebraicGeometry.Cohomology.KunnethLowDegree.Bound
import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Relative
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

public noncomputable section

open CategoryTheory Bundle

namespace HodgeAtoms


/-- The relative (Thom pair) cohomology of the pullback weight-one bundle over a
finite Borel model is finite-dimensional in degree `k` when the cohomology of
the model in degree `k - 2` is, and its finrank is that degree `k - 2` finrank
(for `k ≥ 2`) or `0` (for `k < 2`). -/
theorem finiteDimensional_and_finrank_pullbackWeightOneThomPair (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s k : ℕ)
    (hprev : ∀ m : ℕ, m + 2 = k → FiniteDimensional ℂ
      ((borelApproximation Y s).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) m)) :
    FiniteDimensional ℂ
        ((TauCeti.thomPair ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) ∧
      Module.finrank ℂ
        ((TauCeti.thomPair ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) =
        if 2 ≤ k then
          Module.finrank ℂ
            ((borelApproximation Y s).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) (k - 2))
        else 0 := by
  have h2 : Module.finrank ℝ ℂ = 2 := by simp [Complex.finrank_real_complex]
  by_cases hk2 : 2 ≤ k
  · haveI hprev' := hprev (k - 2) (by omega)
    have hbij := bijective_borelWeightOneThomMap Y s (k - 2)
    have hequiv := LinearEquiv.ofBijective _ hbij
    have hfinrank : Module.finrank ℂ
        ((TauCeti.thomPair ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) =
        Module.finrank ℂ
          ((borelApproximation Y s).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) (k - 2)) := by
      have h := hequiv.finrank_eq
      rw [h2, Nat.sub_add_cancel hk2] at h
      exact h.symm
    refine ⟨?_, by rw [if_pos hk2]; exact hfinrank⟩
    have hkm : k = (k - 2) + Module.finrank ℝ ℂ := by rw [h2]; omega
    rw [hkm]
    exact Module.Finite.equiv hequiv
  · have hk0 : k < Module.finrank ℝ ℂ := by rw [h2]; omega
    have hzero : CategoryTheory.Limits.IsZero
        ((TauCeti.thomPair ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
      TauCeti.isZero_singularCohomology_thomPair
        (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) hk0
    have hall : ∀ a : ↥((TauCeti.thomPair ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k), a = 0 := by
      intro a
      have hid : (𝟙 ((TauCeti.thomPair ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) = 0 := hzero.eq_of_tgt _ 0
      have h := ConcreteCategory.congr_hom hid a
      simpa using h
    haveI : Subsingleton ↥((TauCeti.thomPair ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
      ⟨fun a b => (hall a).trans (hall b).symm⟩
    refine ⟨inferInstance, by rw [if_neg hk2]; exact Module.finrank_zero_of_subsingleton⟩

/-- Stage bound: in degree `k ≤ 2s`, the cohomology of the `s`-th finite Borel
model has finrank at most the finrank of the relative Thom pair cohomology in
degree `k` plus the finrank of the ordinary cohomology of `Y` in degree `k`,
and is finite-dimensional when both ends are. -/
theorem finrank_borelApproximation_le (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s k : ℕ)
    (hk : k ≤ 2 * s)
    (hY : Module.Finite ℂ
      ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))
    (hpair : FiniteDimensional ℂ
      ((TauCeti.thomPair ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) :
    FiniteDimensional ℂ
        ((borelApproximation Y s).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) k) ∧
      Module.finrank ℂ
          ((borelApproximation Y s).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) k) ≤
        Module.finrank ℂ
          ((TauCeti.thomPair ℂ
            (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) +
          Module.finrank ℂ
            ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) k) := by
  obtain ⟨e⟩ := exists_pullbackWeightOne_zeroSectionCompl_homeomorph Y s
  have hE0 : FiniteDimensional ℂ
        ((TopCat.of ↥(TauCeti.zeroSectionCompl ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) ∧
      Module.finrank ℂ
        ((TopCat.of ↥(TauCeti.zeroSectionCompl ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) =
      Module.finrank ℂ
        ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) := by
    have hiso1 : CategoryTheory.IsIso
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom e.toContinuousMap) k) :=
      e.toHomotopyEquiv.isIso_singularCohomologyMap (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k
    have hbij1 : Function.Bijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom e.toContinuousMap) k).hom :=
      ConcreteCategory.bijective_of_isIso _
    have hbij2 : Function.Bijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (ContinuousMap.snd :
            C(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y, Y))) k).hom :=
      puncturedProj_cohomology_bijective s k hk
    have eq1 := (LinearEquiv.ofBijective _ hbij1).finrank_eq
    have eq2 := (LinearEquiv.ofBijective _ hbij2).finrank_eq
    haveI := hY
    haveI hfinProd : FiniteDimensional ℂ
        ((TopCat.of (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
      Module.Finite.equiv (LinearEquiv.ofBijective _ hbij2)
    refine ⟨Module.Finite.equiv (LinearEquiv.ofBijective _ hbij1), ?_⟩
    rw [← eq1]
    exact eq2.symm
  haveI := hpair
  haveI hE0fin' : FiniteDimensional ℂ
      ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (TauCeti.thomPair ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).snd k) :=
    hE0.1
  have hE0eq' : Module.finrank ℂ
      ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (TauCeti.thomPair ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).snd k) =
      Module.finrank ℂ
        ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
    hE0.2
  have hexact := (TauCeti.thomPair ℂ
    (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology_exact_space
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
  have hfunexact := (CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hexact
  have hrange : LinearMap.range
        ((TauCeti.thomPair ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomologyπ
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).hom =
      LinearMap.ker
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TauCeti.thomPair ℂ
            (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).map k).hom :=
    (LinearMap.exact_iff.mp hfunexact).symm
  obtain ⟨hfinE, hleE⟩ :=
    Stacks.KunnethLowDegree.finiteDimensional_and_finrank_le_of_exact _ _ hrange
  have hisoE : CategoryTheory.IsIso
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (TauCeti.VectorBundle.totalSpaceHomotopyEquiv ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).toFun) k) :=
    (TauCeti.VectorBundle.totalSpaceHomotopyEquiv ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).isIso_singularCohomologyMap
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
  have hbijE : Function.Bijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (TauCeti.VectorBundle.totalSpaceHomotopyEquiv ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).toFun) k).hom :=
    ConcreteCategory.bijective_of_isIso _
  have hfinrankE := (LinearEquiv.ofBijective _ hbijE).finrank_eq
  haveI hfinE' : FiniteDimensional ℂ
      ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.of (Bundle.TotalSpace ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))) k) :=
    hfinE
  refine ⟨Module.Finite.equiv (LinearEquiv.ofBijective _ hbijE).symm, ?_⟩
  rw [hfinrankE]
  exact hleE.trans (by gcongr; exact hE0eq'.le)

end HodgeAtoms
