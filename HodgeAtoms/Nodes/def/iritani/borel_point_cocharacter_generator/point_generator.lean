module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing
public import Mathlib.Topology.VectorBundle.Constructions
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.weight_one_integral_pairing
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.projective_plane_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_complement_vanishes
import HodgeAtoms.Nodes.«def».thom_class.ulift_integral_cohomology_comparison
import SymplecticGeometry.Topology.VectorBundle.Thom.CupEulerClass
import SymplecticGeometry.AlgebraicTopology.Cohomology.Sphere.Basic
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.«kernel_torsion_evaluation_chern_comparison.integralLineFirstChernClass_spanModel_eq_eulerClass_choose»
import HodgeAtoms.Nodes.Concepts.line_euler_coeff_change
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.pairing_compat
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing.api
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.borel_trivial_weight_one_euler_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph

public noncomputable section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- On a point with the trivial `ℂˣ`-action, some integral class in `H_2(E_2 ×_T pt; ℤ)` pairs
to `1` with the weight-one trivial equivariant line bundle. -/
@[blueprint "HodgeAtoms.borelPoint_weightOne_pairing_generator"]
theorem borelPoint_weightOne_pairing_generator :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∃ σ₁ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2),
      ∀ (hρ_one₀ : ∀ (y : PUnit.{1}) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
        (hρ_mul₀ : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
        (hρ_cont₀ : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
        equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one₀ hρ_mul₀ hρ_cont₀ σ₁ = 1 := by
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  let P := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
  let B := TopCat.of (borelApproximation PUnit.{1} 2)
  let e := IsHomeomorph.homeomorph (finiteModelProjectiveProjection PUnit.{1} 2)
    (finiteModelProjectiveProjection_point_isHomeomorph 2)
  let f : B ⟶ P := TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 2)
  let g : P ⟶ B := TopCat.ofHom e.symm.toContinuousMap
  let c : P.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    Complex.finrank_real_complex ▸
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) (weightOneLineBundle 2)).Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique
          (weightOneLineBundle 2)).exists)
  have hprojective : ∃ σ : ↑(Singular.Homology ℤ P 2),
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        P ℂ 2 c).hom (integralToComplexHomology P 2 σ) = 1 := by
    let α := integralLineFirstChernClass (TauCeti.ComplexProjectiveSpace 2) ℂ
      (weightOneLineBundle 2).Fiber (Module.finrank_self ℂ)
    have hprimitive : ∃ τ : ↑(Singular.Homology ℤ P 2),
        (P.singularKronecker ℤ 2 α).hom τ = 1 := weightOneLineBundle_integralPairing_one
    have hc : c =
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ P).1).hom
          ((singularCoefficientChange (Int.castRingHom ℂ) P).1.2 2
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℤ P).1).inv α)) := by
      rw [show α = singularCohomologyULiftEquiv ℤ P 2
        (TauCeti.lineFirstChernClass ℂ (weightOneLineBundle 2).Fiber
          (Module.finrank_self ℂ)) from integralLineFirstChernClass_eq _ _ _ _]
      change c = singularCohomologyULiftEquiv ℂ P 2
        ((singularCoefficientChange (Int.castRingHom ℂ) P).1.2 2
          ((singularCohomologyULiftEquiv ℤ P 2).symm
            (singularCohomologyULiftEquiv ℤ P 2
              (TauCeti.lineFirstChernClass ℂ (weightOneLineBundle 2).Fiber
                (Module.finrank_self ℂ)))))
      have hcancel : (singularCohomologyULiftEquiv ℤ P 2).symm
          ((singularCohomologyULiftEquiv ℤ P 2)
            (TauCeti.lineFirstChernClass ℂ (weightOneLineBundle 2).Fiber
              (Module.finrank_self ℂ))) =
          TauCeti.lineFirstChernClass ℂ (weightOneLineBundle 2).Fiber
            (Module.finrank_self ℂ) := LinearEquiv.symm_apply_apply _ _
      rw [hcancel, ← complexEulerClass_eq_singularCoefficientChange_lineFirstChernClass,
        eulerClass_choose_pointIndexedCore_eq_public]
    obtain ⟨τ, hτ⟩ := hprimitive
    refine ⟨τ, ?_⟩
    rw [hc]
    have hpair := pairingCompat_kronecker_intCast_complex P 2 α τ
    rw [TopCat.singularKronecker_instLinear (ModuleCat.of ℤ ℤ) P 2 α] at hpair
    have hcast : ((P.singularKronecker ℤ 2 α).hom τ : ℂ) = 1 := by
      exact_mod_cast hτ
    simpa only [integralToComplexHomology_eq] using hpair.symm.trans hcast
  obtain ⟨τ, hτ⟩ := hprojective
  let σ : ↑(Singular.Homology ℤ B 2) := Singular.homologyMap ℤ 2 g τ
  have hgf : g ≫ f = 𝟙 P := by
    apply TopCat.ext
    intro x
    exact e.apply_symm_apply x
  have hpush : Singular.homologyMap ℤ 2 f σ = τ := by
    change Singular.homologyMap ℤ 2 f (Singular.homologyMap ℤ 2 g τ) = τ
    rw [← LinearMap.comp_apply, ← Singular.homologyMap_comp, hgf, Singular.homologyMap_id]
    rfl
  refine ⟨-σ, ?_⟩
  intro hρ_one hρ_mul hρ_cont
  have hc : equivariantFirstChernClass PUnit.{1} (fun _ => ℂ)
      (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont =
      -(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f 2).hom c := by
    apply Eq.trans (equivariantFirstChernClass_eq_neg_eulerClass_choose PUnit.{1} (fun _ => ℂ)
      (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont)
    refine congrArg Neg.neg ?_
    convert borelTrivialWeightOneEuler_eq_pullback hρ_one hρ_mul hρ_cont using 2
    dsimp only [c, f]
    apply iff_of_eq
    congr 2
    apply eq_of_heq
    refine HEq.trans (eqRec_heq_self _ _) ?_
    apply HEq.symm
    apply HEq.trans (eqRec_heq_self _ _)
    exact eqRec_heq_self _ _
  have hneg : ∀ (x : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (y : ↑(Singular.Homology ℂ B 2)),
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) B ℂ 2 (-x)).hom y =
        -(TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          B ℂ 2 x).hom y := by
    intro x y
    rw [map_neg]
    rfl
  have hnegneg : ∀ (x : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (y : ↑(Singular.Homology ℂ B 2)),
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) B ℂ 2 (-x)).hom
        (-y) =
        (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          B ℂ 2 x).hom y := by
    intro x y
    rw [hneg, map_neg, neg_neg]
  have hσ : integralToComplexHomology B 2 (-σ) = -integralToComplexHomology B 2 σ :=
    map_neg _ _
  refine (equivariantDivisorPairing_apply _ _ _ _ _ _ _).trans ?_
  rw [hc]
  refine (congrArg _ hσ).trans ((hnegneg _ _).trans ?_)
  have hnat := singularKronecker_integralToComplexHomology_naturality f c σ
  change (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
    B ℂ 2 (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 2).map f.op).hom c)).hom
      (integralToComplexHomology B 2 σ) = 1
  rw [hnat]
  change (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
    P ℂ 2 c).hom (integralToComplexHomology P 2 (Singular.homologyMap ℤ 2 f σ)) = 1
  rw [hpush]
  exact hτ

end HodgeAtoms
