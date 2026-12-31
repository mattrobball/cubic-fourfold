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

/-!
# The first Chern class of an associated line bundle on a higher Borel stage

The equivariant first Chern class is read on the second Borel stage. It is the restriction of the
first Chern class of the associated line bundle on every higher stage.
-/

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

/-- The associated line bundle of a stage is the restriction of that of a higher stage. -/
private theorem exists_stage_inclusion_equiv (k s : ℕ) (hs : k ≤ s) :
    let Z := borelAssociatedLineBundle Y L ρ h₁ hₘ hc k
    let Z' := borelAssociatedLineBundle Y L ρ h₁ hₘ hc s
    let g : C(borelApproximation Y k, borelApproximation Y s) := (finiteModelInclusion Y k s hs).hom
    ∃ e : ∀ q, Z.Fiber q ≃L[ℂ] Z'.Fiber (g q),
      Continuous fun v : TotalSpace ℂ Z.Fiber ↦
        (TotalSpace.mk' ℂ (g v.proj) (e v.proj v.snd) : TotalSpace ℂ Z'.Fiber) := by
  intro Z Z' g
  let φ : Fin (k + 1) × Y → Fin (s + 1) × Y := fun a ↦
    (Fin.castLE (Nat.add_le_add_right hs 1) a.1, a.2)
  let c (e : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
    ⟨Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (Nat.add_le_add_right hs 1)) e.val,
      (map_ne_zero_iff _ (Function.ExtendByZero.leftInverse_compRightL_continuousLinearMap
        ℂ ℂ _ (Fin.castLE_injective _)).injective).2 e.property⟩
  have hg (e : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) (y : Y) :
      g (TauCeti.BalancedProduct.mk ℂˣ e y) =
        (TauCeti.BalancedProduct.mk ℂˣ (c e) y : borelApproximation Y s) :=
    finiteModelInclusion_mk Y k s hs e y
  have hval (e : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) (i : Fin (k + 1)) :
      (c e).val (Fin.castLE (Nat.add_le_add_right hs 1) i) = e.val i :=
    congrFun (Function.ExtendByZero.leftInverse_compRightL_continuousLinearMap ℂ ℂ
      (Fin.castLE (Nat.add_le_add_right hs 1)) (Fin.castLE_injective _) e.val) i
  have hu (e : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) (i : Fin (k + 1)) :
      stageUnit (Fin.castLE (Nat.add_le_add_right hs 1) i) (c e) = stageUnit i e :=
    stageUnit_congr _ _ _ _ (hval e i)
  refine exists_fibrewise_equiv_of_frames Z Z' g φ (fun a q hq ↦ ?_) fun a b q hq v ↦ ?_
  · induction q using TauCeti.BalancedProduct.ind with
    | _ e y =>
      obtain ⟨ha, hya⟩ := (mem_stage_baseSet L ρ h₁ hₘ hc k a e y).1 hq
      rw [hg]
      refine (mem_stage_baseSet L ρ h₁ hₘ hc s (φ a) (c e) y).2 ⟨?_, ?_⟩
      · exact (hval e a.1).trans_ne ha
      · show (stageUnit (Fin.castLE (Nat.add_le_add_right hs 1) a.1) (c e))⁻¹ • y ∈ _
        rw [hu]
        exact hya
  · induction q using TauCeti.BalancedProduct.ind with
    | _ e y =>
      obtain ⟨ha, hya⟩ := (mem_stage_baseSet L ρ h₁ hₘ hc k a e y).1 hq.1
      obtain ⟨hb, hyb⟩ := (mem_stage_baseSet L ρ h₁ hₘ hc k b e y).1 hq.2
      rw [hg]
      refine (stage_coordChange L ρ h₁ hₘ hc s (φ a) (φ b) (c e) y v
        ((hval e a.1).trans_ne ha) ((hval e b.1).trans_ne hb)).trans ?_
      refine Eq.trans ?_ (stage_coordChange L ρ h₁ hₘ hc k a b e y v ha hb).symm
      show (trivializationAt ℂ L b.2).continuousLinearMapAt ℂ
          ((stageUnit (Fin.castLE (Nat.add_le_add_right hs 1) a.1) (c e) * (stageUnit (Fin.castLE (Nat.add_le_add_right hs 1) b.1) (c e))⁻¹) •
            (stageUnit (Fin.castLE (Nat.add_le_add_right hs 1) a.1) (c e))⁻¹ • y)
        (ρ (stageUnit (Fin.castLE (Nat.add_le_add_right hs 1) a.1) (c e) * (stageUnit (Fin.castLE (Nat.add_le_add_right hs 1) b.1) (c e))⁻¹)
          ((stageUnit (Fin.castLE (Nat.add_le_add_right hs 1) a.1) (c e))⁻¹ • y)
          ((trivializationAt ℂ L a.2).symmL ℂ ((stageUnit (Fin.castLE (Nat.add_le_add_right hs 1) a.1) (c e))⁻¹ • y) v)) = _
      rw [hu, hu]

/-- **The equivariant first Chern class on a higher stage.** Suppose the Borel stage `E_s ×_T Y`,
`s ≥ 2`, is a compact complex manifold and the associated line bundle has holomorphic transition
functions. Then the equivariant first Chern class of `L` is the restriction to the second stage of
the complex image of the first Chern class of the associated line bundle. -/
theorem singularCohomologyMap_stage_firstChernClass (s : ℕ) (hs : 2 ≤ s) {d : ℕ}
    [T2Space (borelApproximation Y s)] [SecondCountableTopology (borelApproximation Y s)]
    [CompactSpace (borelApproximation Y s)] [ChartedSpace (Fin d → ℂ) (borelApproximation Y s)]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (borelApproximation Y s)]
    [(borelAssociatedLineBundle Y L ρ h₁ hₘ hc s).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω] :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Y 2 s hs) 2).hom
        (complexIntegralClass (borelApproximation Y s) 2
          (integralFirstChernClass d (borelApproximation Y s)
            (borelAssociatedLineBundle Y L ρ h₁ hₘ hc s).Fiber)) =
      equivariantFirstChernClass Y L ρ h₁ hₘ hc := by
  obtain ⟨e, he⟩ := exists_stage_inclusion_equiv L ρ h₁ hₘ hc 2 s hs
  have h2 := complexIntegralClass_integralFirstChernClass_eq d (borelApproximation Y s)
    (borelAssociatedLineBundle Y L ρ h₁ hₘ hc s).Fiber
  let c := TauCeti.lineFirstChernClass ℂ (borelAssociatedLineBundle Y L ρ h₁ hₘ hc s).Fiber
    (Module.finrank_self ℂ)
  let c' := TauCeti.lineFirstChernClass ℂ (borelAssociatedLineBundle Y L ρ h₁ hₘ hc 2).Fiber
    (Module.finrank_self ℂ)
  have h3 := singularCohomologyMap_uliftEquiv_coefficientChange (finiteModelInclusion Y 2 s hs) 2 c
  have h4 : c' = TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (finiteModelInclusion Y 2 s hs) 2 c :=
    (TauCeti.lineFirstChernClass_def ℂ _ (Module.finrank_self ℂ)).trans
      ((TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise (r := 0)
        (Module.finrank_self ℂ) (Module.finrank_self ℂ) he).trans
        (congrArg _ (TauCeti.lineFirstChernClass_def ℂ _ (Module.finrank_self ℂ)).symm))
  refine (congrArg _ h2).trans ((map_neg _ _).trans ?_)
  refine (congrArg Neg.neg (h3.trans (congrArg (fun z ↦ singularCohomologyULiftEquiv ℂ _ 2
    ((singularCoefficientChange (Int.castRingHom ℂ) _).1.2 2 z)) h4.symm))).trans ?_
  exact (equivariantFirstChernClass_eq_neg_lineFirstChernClass L ρ h₁ hₘ hc).symm

end HodgeAtoms
