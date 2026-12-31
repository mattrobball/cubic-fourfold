module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.affine_charts
public import HodgeAtoms.Nodes.def.ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Bound
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

namespace HodgeAtoms

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Serre's eventual evaluation-epimorphism step for one finite-type quasi-coherent module.
For every sufficiently high twist of the pulled-back Serre sheaf, there is a finite family of
global sections whose associated free-module map is an epimorphism.  This is the single-module
obligation used for the two sheaves in `high_twist_global_generation`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.ample_twist_evaluation_epimorphism"]
theorem ample_twist_evaluation_epimorphism
    (N : ℕ) (X : Scheme)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    [IsClosedImmersion i] (F : X.Modules) [F.IsQuasicoherent]
    (hF : SheafOfModules.IsFiniteType F) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let O1 : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 (1 : ℤ)
    let H1 : X.Modules := (pullback i).obj O1
    let Pow (n : ℕ) : X.Modules :=
      (TauCeti.SheafOfModules.nFoldSheafTensorPower X.sheaf H1 n).1
    let T (n : ℕ) : X.Modules := TauCeti.SheafOfModules.tensorProduct X.sheaf F (Pow n)
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ G : (T n).GeneratingSections, G.IsFiniteType := by
  intro 𝒜 O1 H1 Pow T
  have hX (j : Fin (N + 1)) : (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) ℂ) ∈ 𝒜 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ j)
  have hcharts := closedImmersion_proj_mvPolynomial_affine_charts N X i
  have hcov : ⨆ j : Fin (N + 1), Proj.basicOpen 𝒜 (MvPolynomial.X j) = ⊤ :=
    (closedImmersion_proj_mvPolynomial_affine_charts N (Proj 𝒜) (𝟙 _)).2.2
  have hO : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) O1 :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun j => MvPolynomial.X j) hX hcov 1
  have hH : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X H1 :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback i O1
  let c (j : Fin (N + 1)) : Γ(O1, ⊤) :=
    Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ ⟨MvPolynomial.X j, hX j⟩
  have hc (j : Fin (N + 1)) :
      O1.nonvanishingLocus (c j) = Proj.basicOpen 𝒜 (MvPolynomial.X j) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (fun j => MvPolynomial.X j) hX hcov 1
      ⟨_, hX j⟩
  let h (j : Fin (N + 1)) : Γ(H1, ⊤) :=
    ((pullbackPushforwardAdjunction i).unit.app O1).app ⊤ (c j)
  have hloc (j : Fin (N + 1)) :
      H1.nonvanishingLocus (h j) = i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (hcharts.2.2.symm ▸ TopologicalSpace.Opens.mem_top x)
      have hkc : x ∈ i ⁻¹ᵁ O1.nonvanishingLocus (c k) := by
        rw [hc k]
        exact hk
      have hmem : x ∈ i ⁻¹ᵁ O1.nonvanishingLocus (c j) :=
        inf_nonvanishingLocus_pullback_unit_le i O1 (c j) (c k) ⟨hkc, hx⟩
      rw [hc j] at hmem
      exact hmem
    · rw [← hc]
      exact le_nonvanishingLocus_pullback_unit i O1 (c j)
  have hcompact : CompactSpace X := ⟨by
    have huniv : (Set.univ : Set X) =
        ⋃ j, ((i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j) : X.Opens) : Set X) := by
      have hsets := congrArg (fun U : X.Opens => (U : Set X)) hcharts.2.2
      simpa [TopologicalSpace.Opens.coe_iSup] using hsets.symm
    rw [huniv]
    exact isCompact_iUnion fun j => (hcharts.1 j).isCompact⟩
  have hFinite : F.IsFiniteType := hF
  have hSerre := eventually_exists_generatingSections_tensor_tensorPow F (L := H1) (fun x => by
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (hcharts.2.2.symm ▸ TopologicalSpace.Opens.mem_top x)
    exact ⟨h j, by rw [hloc]; exact hj, by rw [hloc]; exact hcharts.1 j⟩)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hSerre
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨σ, hσ⟩ := hn₀ n hn
  obtain ⟨e⟩ := nonempty_nFoldSheafTensorPower_iso_tensorPow X.sheaf H1 n
  let ε : T n ≅ MonoidalCategoryStruct.tensorObj F (TauCeti.tensorPow H1 n) :=
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf e ≪≫
      TauCeti.SheafOfModules.tensorProductIso X.sheaf F _ ≪≫
      (F.tensorUnderlyingIso _).symm
  exact ⟨_, SheafOfModules.GeneratingSections.isFiniteType_equivOfIso ε.symm σ⟩

/-- For a closed immersion into complex projective space, all sufficiently high
tensor powers of the pulled-back Serre sheaf and their tensor products with a
quasi-coherent finite-type module are generated by finite families of global
sections. This includes an invertible module on a smooth connected projective
complex curve. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation"]
theorem high_twist_global_generation
    (N : ℕ) (X : Scheme)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    [IsClosedImmersion i] (L : X.Modules) [L.IsQuasicoherent]
    (hL : SheafOfModules.IsFiniteType L) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let O1 : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 (1 : ℤ)
    let H : X.Modules := (pullback i).obj O1
    let Pow (n : ℕ) : X.Modules :=
      (TauCeti.SheafOfModules.nFoldSheafTensorPower X.sheaf H n).1
    let T (n : ℕ) : X.Modules := TauCeti.SheafOfModules.tensorProduct X.sheaf L (Pow n)
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∃ G : (Pow n).GeneratingSections, G.IsFiniteType) ∧
      (∃ G : (T n).GeneratingSections, G.IsFiniteType) := by
  intro 𝒜 O1 H Pow T
  have hunit : SheafOfModules.IsFiniteType (SheafOfModules.unit X.ringCatSheaf) := inferInstance
  obtain ⟨nL, hnL⟩ := ample_twist_evaluation_epimorphism N X i L hL
  obtain ⟨nO, hnO⟩ :=
    ample_twist_evaluation_epimorphism N X i (SheafOfModules.unit X.ringCatSheaf) hunit
  refine ⟨max nL nO, fun n hn => ?_⟩
  have hnL' : n ≥ nL := le_trans (le_max_left nL nO) hn
  have hnO' : n ≥ nO := le_trans (le_max_right nL nO) hn
  obtain ⟨gL, hgL⟩ := hnL n hnL'
  obtain ⟨gO, hgO⟩ := hnO n hnO'
  refine ⟨?_, ⟨gL, hgL⟩⟩
  obtain ⟨e⟩ := nonempty_nFoldSheafTensorPower_iso_tensorPow X.sheaf H n
  let ε : TauCeti.SheafOfModules.tensorProduct X.sheaf (SheafOfModules.unit X.ringCatSheaf)
      (Pow n) ≅ Pow n :=
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf e ≪≫
      TauCeti.SheafOfModules.tensorProductIso X.sheaf (SheafOfModules.unit X.ringCatSheaf) _ ≪≫
      ((SheafOfModules.unit X.ringCatSheaf).tensorUnderlyingIso _).symm ≪≫
      MonoidalCategoryStruct.leftUnitor _ ≪≫ e.symm
  exact ⟨SheafOfModules.GeneratingSections.equivOfIso ε gO,
    SheafOfModules.GeneratingSections.isFiniteType_equivOfIso ε gO⟩

end

end HodgeAtoms
