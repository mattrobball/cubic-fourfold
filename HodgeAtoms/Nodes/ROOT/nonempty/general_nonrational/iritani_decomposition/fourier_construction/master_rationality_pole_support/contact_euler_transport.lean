module

public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.chern_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.core_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_two_chern
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import TauCeti.Topology.VectorBundle.RestrictScalars

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability

public section

open CategoryTheory Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
  (h₁ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
  (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
    (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
  (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
    (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))


open AlgebraicGeometry TauCeti.AlgebraicGeometry
local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Detect the comparison on stage two using the fibre map into the analytic
line on the actual mixed scheme. This does not require the chosen homeomorphism
of the higher stage to be holomorphic. -/
theorem contact_euler_transport (s : ℕ) (hs : 2 ≤ s)
    (W : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m W.hom]
    [T2Space (ComplexPoint W)] [SecondCountableTopology (ComplexPoint W)]
    [CompactSpace (ComplexPoint W)] (A : InvertibleSheaf W.left)
    (eY : ComplexPoint W ≃ₜ borelApproximation Y s)
    (h : let Z := borelAssociatedLineBundle Y L ρ h₁ hₘ hc 2
         let Z' := generalAnalyticLineBundle W A
         let g := finiteModelInclusion Y 2 s hs ≫ TopCat.ofHom eY.symm.toContinuousMap
         ∃ e : ∀ q, Z.Fiber q ≃L[ℂ] Z'.Fiber (g q),
           Continuous fun v : TotalSpace ℂ Z.Fiber ↦
             (TotalSpace.mk' ℂ (g v.proj) (e v.proj v.snd) : TotalSpace ℂ Z'.Fiber)) :
    ∃ c : Hβ(borelApproximation Y s) 2,
      DirectSum.of (Hβ(borelApproximation Y s)) 2 c =
        borelStageRestriction Y s (DirectSum.lof ℂ ℕ (borelRingFamily Y) 2
          (equivariantFirstChernClass Y L ρ h₁ hₘ hc)) ∧
      complexIntegralClass (TopCat.of (ComplexPoint W)) 2
        (algebraicLineBundleFirstChernClass W m A) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom eY.toContinuousMap) 2).hom c := by
  let i := finiteModelInclusion Y 2 s hs
  let f : TopCat.of (ComplexPoint W) ⟶ borelApproximation Y s := TopCat.ofHom eY.toContinuousMap
  let r : borelApproximation Y s ⟶ TopCat.of (ComplexPoint W) := TopCat.ofHom eY.symm.toContinuousMap
  let g := i ≫ r
  let C := complexIntegralClass (TopCat.of (ComplexPoint W)) 2
    (algebraicLineBundleFirstChernClass W m A)
  let c := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) r 2).hom C
  refine ⟨c, ?_, ?_⟩
  · have hg : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Y 2 s hs) 2).hom c =
          equivariantFirstChernClass Y L ρ h₁ hₘ hc := by
      change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) r 2 ≫ TopCat.singularCohomologyMap i 2).hom C = _
      rw [← TopCat.singularCohomologyMap_comp]
      obtain ⟨e, he⟩ := h
      let Z := generalAnalyticLineBundle W A
      let : Z.IsContMDiff 𝓘(ℂ, Fin m → ℂ) ω := (algebraicLineBundleCore_isHolomorphic W A).1 m
      have h2 : C = _ := (congrArg (complexIntegralClass (TopCat.of (ComplexPoint W)) 2)
        (algebraicLineBundleFirstChernClass_eq_integralFirstChernClass W m A)).trans
          (complexIntegralClass_integralFirstChernClass_eq m (ComplexPoint W) Z.Fiber)
      let c := TauCeti.lineFirstChernClass ℂ Z.Fiber
        (Module.finrank_self ℂ)
      let c' := TauCeti.lineFirstChernClass ℂ (borelAssociatedLineBundle Y L ρ h₁ hₘ hc 2).Fiber
        (Module.finrank_self ℂ)
      have h3 := singularCohomologyMap_uliftEquiv_coefficientChange g 2 c
      have h4 : c' = TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g 2 c :=
        (TauCeti.lineFirstChernClass_def ℂ _ (Module.finrank_self ℂ)).trans
          ((TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise (r := 0)
            (Module.finrank_self ℂ) (Module.finrank_self ℂ) he).trans
            (congrArg _ (TauCeti.lineFirstChernClass_def ℂ _ (Module.finrank_self ℂ)).symm))
      refine (congrArg _ h2).trans ((map_neg _ _).trans ?_)
      refine (congrArg Neg.neg (h3.trans (congrArg (fun z ↦ singularCohomologyULiftEquiv ℂ _ 2
        ((singularCoefficientChange (Int.castRingHom ℂ) _).1.2 2 z)) h4.symm))).trans ?_
      exact (equivariantFirstChernClass_eq_neg_lineFirstChernClass L ρ h₁ hₘ hc).symm
    
    rw [borelStageRestriction_of]
    change DirectSum.lof ℂ ℕ (borelStageFamily Y s) 2 c = _
    apply congrArg (DirectSum.lof ℂ ℕ (borelStageFamily Y s) 2)
    by_cases hle : s ≤ 2
    · obtain rfl := le_antisymm hle hs
      rw [borelStageComponent_of_le hle]
      rw [finiteModelInclusion_self, TopCat.singularCohomologyMap_id] at hg ⊢
      exact hg
    · rw [borelStageComponent_of_lt hle]
      exact ((LinearEquiv.symm_apply_eq (LinearEquiv.ofBijective _
        (finiteBorelCohomologyStability Y 2 s 2 hs (by omega)))).mpr hg.symm).symm
  · have hfr : f ≫ r = 𝟙 _ := by apply ConcreteCategory.hom_ext; intro x; exact eY.symm_apply_apply x
    change C = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) r 2 ≫ TopCat.singularCohomologyMap f 2).hom C
    rw [← TopCat.singularCohomologyMap_comp, hfr, TopCat.singularCohomologyMap_id]
    rfl

end HodgeAtoms
