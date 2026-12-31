module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.projective_resolution_of_integral_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension

public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped TensorProduct
open TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- A complex cohomology class of degree `2 * k` on a projective variety that is killed by
pullback to every smooth projective variety of dimension `k` pairs to zero with the class of
every rational `k`-cycle. -/
@[blueprint "projective_cycle_class_pairing_vanishing"]
theorem mixedKroneckerPairing_projectiveCycleClass_eq_zero
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (k : ℕ)
    (ξ : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k))
    (hξ : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
      [SmoothOfRelativeDimension k Y.hom] [IsProjective Y.hom] (f : Y ⟶ X),
      TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) (2 * k) ξ = 0)
    (a : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ))) :
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) (2 * k) ξ
      (projectiveCycleClass X (Int.ofNat k) a) = 0 := by
  classical
  have : AlgebraicGeometry.IsNoetherian X.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective X
  have : CompactSpace X.left := inferInstance
  let cl : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ)) →ₗ[ℚ]
      Homology ℚ (TopCat.of (ComplexPoint X)) (2 * k) :=
    Classical.choose rationalEquivalenceAndProperPushforward X k
  have hcl : projectiveCycleClass X (Int.ofNat k) a = cl a :=
    congrArg (fun F => F a) (projectiveCycleClass_ofNat X k)
  refine (congrArg (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) (2 * k) ξ) hcl).trans ?_
  -- The cycle class of one point of dimension `k` is pushed forward from a resolution.
  have hpoint : ∀ (x : X.left) (hx : x ∈ pointsOfDimension X.left (k : ℤ)),
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) (2 * k) ξ
        (cl ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single x 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)) = 0 := by
    intro x hx
    have hheight : Order.height x = (k : ℕ∞) := by
      obtain ⟨r, hr, hrk⟩ := mem_pointsOfDimension.mp hx
      have : r = k := by exact_mod_cast hrk
      rw [hr, this]
    let Z : Over (Spec (CommRingCat.of ℂ)) := Over.mk (cycleComponentι X.left x ≫ X.hom)
    let i : Z ⟶ X := Over.homMk (cycleComponentι X.left x) rfl
    have : AlgebraicGeometry.IsIntegral Z.left :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral (cycleComponent X.left x))
    have : IsClosedImmersion (cycleComponentι X.left x) := inferInstance
    have : IsProjective Z.hom := closedSubscheme_isProjective ℂ X.hom (cycleComponentι X.left x)
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (cycleComponentι X.left x))
    have hZdim : topologicalKrullDim Z.left = (k : WithBot ℕ∞) := by
      change topologicalKrullDim (cycleComponent X.left x) = _
      rw [topologicalKrullDim_cycleComponent X.left x, hheight]
      rfl
    obtain ⟨Ytilde, r, ⟨hYInt, hYProj⟩, hYSmooth, _, _, hRProj, ⟨pIso, hpIso⟩, _⟩ :=
      projective_resolution_of_integral_variety Z.left Z.hom ⟨inferInstance, inferInstance⟩ k hZdim
    let Y : Over (Spec (CommRingCat.of ℂ)) := Over.mk (r ≫ Z.hom)
    let rOver : Y ⟶ Z := Over.homMk r rfl
    have : AlgebraicGeometry.IsIntegral Y.left := hYInt
    have : IsProjective Y.hom := hYProj
    have : SmoothOfRelativeDimension k Y.hom := hYSmooth
    have : IsProjective rOver.left := hRProj
    have : AlgebraicGeometry.IsNoetherian Y.left := @isNoetherian_of_isProjective Y hYProj
    have : IsLocallyNoetherian Y.left := inferInstance
    have : AlgebraicGeometry.IsNoetherian Z.left := @isNoetherian_of_isProjective Z inferInstance
    have : IsLocallyNoetherian Z.left := inferInstance
    have hBir : Scheme.BirationalOver rOver.left (𝟙 Z.left) := by
      refine ⟨pIso, ?_⟩
      change pIso.iso.hom ≫ pIso.target.ι ≫ 𝟙 Z.left = pIso.source.ι ≫ r
      rw [Category.comp_id]
      exact hpIso
    have hres := ((Classical.choose_spec rationalEquivalenceAndProperPushforward)
      X X k (𝟙 X) 1 0).2 X Z k i hZdim
    have hgZ : genericPoint Z.left ∈ pointsOfDimension Z.left (k : ℤ) := by
      refine mem_pointsOfDimension.mpr ⟨k, ?_, rfl⟩
      have h1 : (Order.height (genericPoint Z.left) : WithBot ℕ∞) = Order.krullDim Z.left := by
        rw [Order.height_eq_krullDim_Iic]
        let eIic : Set.Iic (genericPoint Z.left) ≃o Z.left :=
          { toFun := Subtype.val
            invFun := fun z => ⟨z, Set.mem_Iic.mpr
              (Scheme.le_iff_specializes.mpr (genericPoint_specializes z))⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact Order.krullDim_eq_of_orderIso eIic
      rw [← Scheme.topologicalKrullDim_eq_orderKrullDim, hZdim] at h1
      exact_mod_cast h1
    let αZ : cyclesOfDimension Z.left (k : ℤ) :=
      ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hgZ⟩
    have hres_eq := hres αZ rfl Y rOver hBir
    have hi_gen : i.left (genericPoint Z.left) = x := by
      have hle : i.left (genericPoint Z.left) ≤ x :=
        (cycleComponentOrderIsoIic X.left x (genericPoint Z.left)).2
      have hge : x ≤ i.left (genericPoint Z.left) := by
        let xZ : Z.left := (cycleComponentOrderIsoIic X.left x).symm ⟨x, Set.mem_Iic.mpr le_rfl⟩
        have hspecZ : genericPoint Z.left ⤳ xZ := genericPoint_specializes xZ
        have hspecX : i.left (genericPoint Z.left) ⤳ i.left xZ :=
          hspecZ.map i.left.continuous
        have hxZ : i.left xZ = x :=
          cycleComponentOrderIsoIic_symm_apply_coe X.left x ⟨x, Set.mem_Iic.mpr le_rfl⟩
        rw [hxZ] at hspecX
        exact Scheme.le_iff_specializes.mpr hspecX
      exact ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq
    have hpush : cyclesPushforward i.left αZ =
        ⟨Function.locallyFinsuppWithin.single x 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩ := by
      apply Subtype.ext
      apply Function.locallyFinsuppWithin.ext
      intro z
      rw [coe_cyclesPushforward]
      by_cases hz : z ∈ Set.range i.left
      · obtain ⟨w, rfl⟩ := hz
        rw [← coe_cyclesPushforward, cyclesPushforward_apply]
        simp only [αZ, Function.locallyFinsuppWithin.single_apply]
        by_cases hw : w = genericPoint Z.left
        · subst hw; simp [hi_gen]
        · have hne : i.left w ≠ x := by
            intro heq; apply hw
            exact i.left.isClosedEmbedding.injective (heq.trans hi_gen.symm)
          simp [hw, hne]
      · have hne : z ≠ x := by
          rintro rfl; exact hz ⟨genericPoint Z.left, hi_gen⟩
        have hnotmem : z ∉ (cyclesPushforward i.left αZ : AlgebraicCycle X.left ℤ).support := by
          intro hmem
          exact hz ((mem_range_cyclesPushforward_iff.mp ⟨αZ, rfl⟩) hmem)
        have hzero : (cyclesPushforward i.left αZ : AlgebraicCycle X.left ℤ) z = 0 := by
          by_contra h; exact hnotmem h
        rw [← coe_cyclesPushforward, hzero, Function.locallyFinsuppWithin.single_apply]
        simp [hne]
    rw [hpush] at hres_eq
    have hclass := hres_eq.trans (resolvedCycleCandidate_single X k Z i inferInstance
      inferInstance hZdim Y rOver inferInstance hBir)
    refine (congrArg (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) (2 * k) ξ)
      hclass).trans ?_
    refine (mixedKroneckerPairing_naturality ℂ
      (TopCat.ofHom (Point.continuousMap (rOver ≫ i))) (2 * k) ξ _).symm.trans ?_
    rw [hξ Y (rOver ≫ i), map_zero, LinearMap.zero_apply]
  -- Extend linearly over rational Chow classes.
  let L : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ)) →ₗ[ℚ] ℂ :=
    (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) (2 * k) ξ).comp cl
  change L a = 0
  induction a using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, ha (congrArg (fun F => F a) (projectiveCycleClass_ofNat X k)),
      hb (congrArg (fun F => F b) (projectiveCycleClass_ofNat X k)), add_zero]
  | tmul q z =>
    obtain ⟨c, rfl⟩ := cycleClass_surjective z
    have hsmul : q ⊗ₜ[ℤ] cycleClass c = q • ((1 : ℚ) ⊗ₜ[ℤ] cycleClass c) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul, map_smul]
    obtain ⟨s, hs, hc⟩ := HodgeAtoms.Chow.cyclesOfDimension_eq_sum_single c
    have h0 : L ((1 : ℚ) ⊗ₜ[ℤ] cycleClass c) = 0 := by
      rw [hc, map_sum, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [map_zsmul, TensorProduct.tmul_smul, map_zsmul]
      have hx0 : L ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single x.1 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs x.1 x.2)⟩) = 0 :=
        hpoint x.1 (hs x.1 x.2)
      rw [hx0, smul_zero]
    rw [h0, smul_zero]

end HodgeAtoms
