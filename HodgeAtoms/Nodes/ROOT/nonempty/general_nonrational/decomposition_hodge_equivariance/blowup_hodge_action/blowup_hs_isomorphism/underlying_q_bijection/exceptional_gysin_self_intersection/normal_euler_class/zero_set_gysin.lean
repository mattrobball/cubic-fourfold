module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.zero_set_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.tube_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.complex_integral_class_ulift_coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler
import SymplecticGeometry.AlgebraicTopology.Cohomology.LinearCongr
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass
import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars

public section

open CategoryTheory Manifold Bundle Module Set TauCeti MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Two equal structures of the category of abelian groups as an integral linear category give the
same singular cohomology classes. -/
private theorem singularCohomologyLinearCongr_eq_of_heq {L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)}
    (e : L₁ = L₂) (X : TopCat.{0}) (R M : ModuleCat.{0} ℤ) (n : ℕ)
    (a : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ R ℤ _ L₁ M X n)
    (b : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ R ℤ _ L₂ M X n) (h : HEq a b) :
    TopCat.singularCohomologyLinearCongr e X R M n a = b := by
  subst e
  obtain rfl := eq_of_heq h
  simp only [TopCat.singularCohomologyLinearCongr_refl, LinearEquiv.refl_apply]

/-- If an integral class is the negative of the image of a class `z` with lifted integral
coefficients, then its complex image is the negative of the complex image of `z`. -/
private theorem complexIntegralClass_eq_neg_of_ulift (X : TopCat.{0}) (n : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℤ X n)
    (z : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) X n)
    (h : (cochainModelComparison ℤ X n).hom a =
      -((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℤ X).1).hom z) :
    complexIntegralClass X n a =
      -((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ X).1).hom.hom
        (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 n).hom
          (TopCat.singularCohomologyLinearCongr
            (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
            _ _ _ n z)) := by
  let z' : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n := z
  have hz : TopCat.singularCohomologyLinearCongr
      (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear) _ _ _ n z =
        z' :=
    singularCohomologyLinearCongr_eq_of_heq _ _ _ _ _ _ _ HEq.rfl
  have h1 : a = -(cochainModelComparison ℤ X n).inv.hom
      (singularCohomologyULiftEquiv ℤ X n z') := by
    refine (ConcreteCategory.congr_hom
      (cochainModelComparison ℤ X n).hom_inv_id _).symm.trans ?_
    refine (congrArg (cochainModelComparison ℤ X n).inv.hom h).trans ?_
    exact map_neg (cochainModelComparison ℤ X n).inv.hom _
  rw [h1, complexIntegralClass_neg,
    complexIntegralClass_inv_cochainModelComparison_uliftEquiv, hz]
  rfl

/-- The complex image of the first Chern class of a holomorphic line bundle on a compact complex
manifold is the negative of the complex image of the Euler class of its complex orientation. -/
private theorem complexIntegralClass_integralFirstChernClass
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] (hL : 2 * finrank ℂ ℂ = 1 + 1) :
    complexIntegralClass (TopCat.of M) 2 (integralFirstChernClass d M L) =
      -((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ (TopCat.of M)).1).hom.hom
        (((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of M)).1.2 2).hom
          (TopCat.singularCohomologyLinearCongr
            (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
            _ _ _ 2 (eulerClass _ _ _ ℂ L 2 ((VectorBundleOrientation.reindex (finCongr hL)
              (VectorBundleOrientation.complex ℂ L)).canonicalThomClass
                Complex.finrank_real_complex)))) := by
  let o : VectorBundleOrientation ℂ L (Fin (1 + 1)) :=
    VectorBundleOrientation.reindex (finCongr hL) (VectorBundleOrientation.complex ℂ L)
  have he : eulerClass _ _ _ ℂ L 2 (o.canonicalThomClass Complex.finrank_real_complex) =
      o.eulerClass Complex.finrank_real_complex :=
    (congrArg (eulerClass _ _ _ ℂ L 2)
      (o.canonicalThomClass_eq_thomClass Complex.finrank_real_complex)).trans
      (o.eulerClass_def Complex.finrank_real_complex).symm
  refine (complexIntegralClass_eq_neg_of_ulift (TopCat.of M) 2 _ _
    (complexLineBundleC1_eq_neg_tauCetiEuler d M L)).trans ?_
  rw [← he]

/-- **The class of the zero divisor of a holomorphic section.** Let `L` be a holomorphic line bundle
on a compact complex manifold `X` of dimension `c + 1`, and let `s` be a holomorphic section whose
zero set is the image of a holomorphic embedding `f : N → X` of a compact complex manifold of
dimension `c`, with nonzero derivative at each zero. Then the Gysin image of `1` along `f`, for the
fundamental classes normalized by holomorphic charts, is the complex image of `c₁(L)`. -/
theorem gysin_one_eq_firstChernClass_of_section (c : ℕ) (N X : Type)
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (Fin c → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin c → ℂ) ω N]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ChartedSpace (Fin (c + 1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) ω X]
    (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin (c + 1) → ℂ)]
    (f : N → X) (hf : IsSmoothEmbedding 𝓘(ℂ, Fin c → ℂ) 𝓘(ℂ, Fin (c + 1) → ℂ) ω f)
    (s : ∀ x, L x)
    (hs : ContMDiff 𝓘(ℂ, Fin (c + 1) → ℂ) (𝓘(ℂ, Fin (c + 1) → ℂ).prod 𝓘(ℂ)) ω
      fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hzero : ∀ x, s x = 0 ↔ x ∈ range f)
    (hreg : ∀ x, s x = 0 → mfderiv 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
      (fun y ↦ (trivializationAt ℂ L x ⟨y, s y⟩).2) x ≠ 0) :
    letI := (complexChartTauOrientation c N).choose
    letI := (complexChartTauOrientation (c + 1) X).choose
    bettiOrientedGysinPushforward ℂ (2 * c) (2 * (c + 1)) N X
        (complexChartTauOrientation c N).choose_spec.choose
        (complexChartTauOrientation (c + 1) X).choose_spec.choose
        (TopCat.ofHom ⟨f, hf.isEmbedding.continuous⟩) 0 2 (by omega)
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of N)) =
      complexIntegralClass (TopCat.of X) 2 (integralFirstChernClass (c + 1) X L) := by
  have hN1 : IsManifold 𝓘(ℂ, Fin c → ℂ) 1 N := .of_le (n := ω) le_top
  have hX1 : IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) 1 X := .of_le (n := ω) le_top
  have hNi : IsManifold 𝓘(ℂ, Fin c → ℂ) ∞ N := .of_le (n := ω) le_top
  have hXi : IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) ∞ X := .of_le (n := ω) le_top
  have hNr : IsManifold 𝓘(ℝ, Fin c → ℂ) ω N := ComplexManifold.isManifold_real
  have hXr : IsManifold 𝓘(ℝ, Fin (c + 1) → ℂ) ω X := ComplexManifold.isManifold_real
  have hNs : IsManifold 𝓘(ℝ, Fin c → ℂ) ∞ N := .of_le (n := ω) le_top
  have hXs : IsManifold 𝓘(ℝ, Fin (c + 1) → ℂ) ∞ X := .of_le (n := ω) le_top
  have hN1r : IsManifold 𝓘(ℝ, Fin c → ℂ) 1 N := .of_le (n := ω) le_top
  have hX1r : IsManifold 𝓘(ℝ, Fin (c + 1) → ℂ) 1 X := .of_le (n := ω) le_top
  have hfd (p : N) : MDifferentiableAt 𝓘(ℂ, Fin c → ℂ) 𝓘(ℂ, Fin (c + 1) → ℂ) f p :=
    hf.contMDiff.mdifferentiableAt (by simp)
  obtain ⟨f, rfl⟩ : ∃ e : SmoothEmbedding 𝓘(ℝ, Fin c → ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ) ∞ N X,
      ⇑e = f :=
    ⟨.ofIsSmoothEmbedding f ((hf.of_le (n := ∞) le_top).restrictScalars ℝ (by simp)),
      SmoothEmbedding.coe_ofIsSmoothEmbedding _ _⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hC : finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  have hd (c : ℕ) : finrank ℝ (Fin c → ℂ) = 2 * c := by
    rw [finrank_real_of_complex, finrank_fin_fun]
  have hdim : finrank ℝ ℂ = finrank ℝ (Fin (c + 1) → ℂ) - finrank ℝ (Fin c → ℂ) := by
    rw [hd, hd, hC]; omega
  have hN : 2 * finrank ℂ (Fin c → ℂ) = 2 * c := by rw [finrank_fin_fun]
  have hX : 2 * finrank ℂ (Fin (c + 1) → ℂ) = 2 * c + finrank ℝ ℂ := by
    rw [finrank_fin_fun, hC]; ring
  have hL : 2 * finrank ℂ ℂ = 1 + 1 := by simp
  have h₀ : 0 + finrank ℝ ℂ = 0 + 2 := by rw [hC]
  have hfc : IsClosed (range f) := (isCompact_range f.isEmbedding.continuous).isClosed
  obtain ⟨Θ, hΘ, hπ⟩ := exists_zeroSet_class (L := L) f hn hdim hfc hfd hs hzero hreg hX hN
    (r := 0 + 2) Complex.finrank_real_complex hL h₀
  obtain ⟨W, -, Φ, hΦ⟩ := f.exists_isNormalizedTube_subset (P := ℂ) hdim isOpen_univ
    (subset_univ _)
  let _ := (complexChartTauOrientation c N).choose
  let _ := (complexChartTauOrientation (c + 1) X).choose
  have hJ := singularCohomologyπ_eq_neg_gysin c N X f hn hdim hC Φ hΦ hX hN
    (Nat.zero_le _) h₀ (TopCat.singularCohomologyZeroOne (TopCat.of N)) Θ (hΘ Φ hΦ)
  refine (neg_eq_iff_eq_neg.mp (hJ.symm.trans hπ)).trans ?_
  exact (complexIntegralClass_integralFirstChernClass (c + 1) X L hL).symm

end HodgeAtoms
