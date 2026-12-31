module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.poincare_duality_eq_cap
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.cap_natural_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- Under an isomorphism of smooth projective complex fourfolds over `ℂ`, the image of the
rational cohomological cycle-class map for 2-dimensional cycles on `V` is carried by the
singular-cohomology pullback to the image of the cycle-class map for 2-dimensional cycles on
`W`. -/
@[blueprint "fourfold_cycle_transport_of_iso"]
theorem fourfoldCycleTransport_of_iso
    (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
    [IsLocallyNoetherian V.left] [IsProjective V.hom]
    [LocallyOfFiniteType V.hom]
    [Smooth V.hom] [SmoothOfRelativeDimension 4 V.hom]
    (W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral W.left]
    [IsLocallyNoetherian W.left] [IsProjective W.hom]
    [LocallyOfFiniteType W.hom]
    [Smooth W.hom] [SmoothOfRelativeDimension 4 W.hom]
    (e : V ≅ W) :
    letI : LocallyOfFiniteType (V.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType V.hom)
    letI : LocallyOfFiniteType (W.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType W.hom)
    Submodule.map
      ((fourfoldIsoSingularCohomologyEquiv V W 4 e).symm.toLinearMap)
      (LinearMap.range (projectiveCohomologicalClass V 4 2)) ≤
    LinearMap.range (projectiveCohomologicalClass W 4 2) := by
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hv
  letI : LocallyOfFiniteType (V.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType V.hom)
  letI : LocallyOfFiniteType (W.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType W.hom)
  have hkle : (2 : ℕ) ≤ 4 := by omega
  -- Cohomological cycle class is Poincaré dual to the homological cycle class.
  have hCoh (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [IsLocallyNoetherian X.left] [IsProjective X.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
      (a : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (2 : ℤ))) :
      projectiveCohomologicalClass X 4 (2 : ℤ) a =
        (smoothProjectivePoincareDuality X 4 2 hkle)
          (projectiveCycleClass X (2 : ℤ) a) := by
    unfold projectiveCohomologicalClass
    rfl
  -- Proper pushforward on Chow agrees with singular homology pushforward.
  have hpush
      (a : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup V.left (2 : ℤ))) :
      projectiveCycleClass W (2 : ℤ)
          (TensorProduct.map LinearMap.id
            (HodgeAtoms.Chow.ChowGroup.map ℂ e.hom.left).toIntLinearMap a) =
        AlgebraicTopology.Singular.homologyMap ℚ (2 * 2)
          (complexAnalytification.map e.hom)
          (projectiveCycleClass V (2 : ℤ) a) := by
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso e).hom)
    rw (config := { transparency := .all }) [projectiveCycleClass_ofNat, projectiveCycleClass_ofNat]
    let pushH : AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint V)) (2 * 2) →ₗ[ℚ]
        AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint W)) (2 * 2) :=
      AlgebraicTopology.Singular.homologyMap ℚ (2 * 2) (complexAnalytification.map e.hom)
    change _ = pushH _
    induction a using TensorProduct.inductionOn with
    | tmul q a =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply]
        have hTensor : q ⊗ₜ[ℤ] a = q • ((1 : ℚ) ⊗ₜ[ℤ] a) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hTensor, (Classical.choose rationalEquivalenceAndProperPushforward V 2).map_smul,
          pushH.map_smul]
        exact (Classical.choose_spec rationalEquivalenceAndProperPushforward V W 2 e.hom q a).1
    | add x y hx hy =>
        simp only [map_add, hx, hy]
  -- `(e^*)⁻¹ ∘ PD_V = PD_W ∘ e_*`, from cap inversion and cap naturality.
  have hdual :
      (fourfoldIsoSingularCohomologyEquiv V W 4 e).symm.toLinearMap
          ((smoothProjectivePoincareDuality V 4 2 hkle)
            (projectiveCycleClass V (2 : ℤ) c)) =
        (smoothProjectivePoincareDuality W 4 2 hkle)
          (AlgebraicTopology.Singular.homologyMap ℚ (2 * 2)
            (complexAnalytification.map e.hom)
            (projectiveCycleClass V (2 : ℤ) c)) := by
    let PDV := smoothProjectivePoincareDuality V 4 2 hkle
    let PDW := smoothProjectivePoincareDuality W 4 2 hkle
    let pull := fourfoldIsoSingularCohomologyEquiv V W 4 e
    let z := projectiveCycleClass V (2 : ℤ) c
    change pull.symm (PDV z) = PDW
      (AlgebraicTopology.Singular.homologyMap ℚ (2 * 2) (complexAnalytification.map e.hom) z)
    have hcapV : PDV.symm.toLinearMap = complexPointRationalCap V 4 2 hkle :=
      smoothProjectivePoincareDuality_eq_cap V 4 2 hkle
    have hcapW : PDW.symm.toLinearMap = complexPointRationalCap W 4 2 hkle :=
      smoothProjectivePoincareDuality_eq_cap W 4 2 hkle
    have hnat := capFundamental_natural_of_iso V W 4 2 hkle e (pull.symm (PDV z))
    have hback : pull (pull.symm (PDV z)) = PDV z := pull.apply_symm_apply _
    rw [hback] at hnat
    have hcapVz : complexPointRationalCap V 4 2 hkle (PDV z) = z := by
      rw [← hcapV]
      exact PDV.symm_apply_apply z
    rw [hcapVz] at hnat
    have hcapWβ : PDW (complexPointRationalCap W 4 2 hkle (pull.symm (PDV z))) =
        pull.symm (PDV z) := by
      rw [← hcapW]
      exact PDW.apply_symm_apply _
    exact hcapWβ.symm.trans (congrArg PDW hnat.symm)
  rw [hCoh V c, hdual, ← hpush]
  refine LinearMap.mem_range.mpr
    ⟨TensorProduct.map LinearMap.id
        (HodgeAtoms.Chow.ChowGroup.map ℂ e.hom.left).toIntLinearMap c, ?_⟩
  exact (hCoh W _).symm

end HodgeAtoms
