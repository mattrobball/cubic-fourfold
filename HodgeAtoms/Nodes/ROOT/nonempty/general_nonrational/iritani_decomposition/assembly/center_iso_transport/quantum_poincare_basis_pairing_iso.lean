module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_iso_transport.quantum_poincare_basis_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.poincare_pairing_invariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.transport

public section

noncomputable section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- Pairing and dual-basis compatibility of `quantumPoincareBasis` along a compatible
isomorphism of smooth projective complex varieties. -/
theorem quantumPoincareBasis_iso_pairing_dual
    (Y Y' : SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y'.over)) n)))
    (φ' : Module.Basis J ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (hφrel : ∀ i, φ' i = DirectSum.lmap
      (fun n => Singular.cohomologyMap ℚ n (complexAnalytification.map
        (Over.homMk e.hom he : Y.over ⟶ Y'.over))) (φ i)) :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    let eC : (DirectSum ℕ (fun n =>
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n)) →ₗ[ℂ]
      (DirectSum ℕ (fun n =>
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :=
      DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n eTop)
    (∀ x y, (quantumPoincareBasis Y φ').2.2 (eC x) (eC y) =
      (quantumPoincareBasis Y' φ).2.2 x y) ∧
    ∀ i, (quantumPoincareBasis Y φ').2.1 i =
      eC ((quantumPoincareBasis Y' φ).2.1 i) := by
  intro eTop eC
  have hbasis : ∀ i, (quantumPoincareBasis Y φ').1 i =
      eC ((quantumPoincareBasis Y' φ).1 i) := by
    intro i
    exact quantumPoincareBasis_iso_pullback Y Y' e he φ φ' hφrel i
  have hpair : ∀ x y, (quantumPoincareBasis Y φ').2.2 (eC x) (eC y) =
      (quantumPoincareBasis Y' φ).2.2 x y := by
    intro x y
    rw [quantumPoincareBasis_snd Y φ', quantumPoincareBasis_snd Y' φ]
    exact canonicalPoincarePairing_iso_invariance Y Y' e he x y
  have hpair_can : ∀ x y, (canonicalPoincarePairing Y).1 (eC x) (eC y) =
      (canonicalPoincarePairing Y').1 x y := by
    intro x y
    have h := hpair x y
    rwa [quantumPoincareBasis_snd Y φ', quantumPoincareBasis_snd Y' φ] at h
  have hsep : ∀ v : DirectSum ℕ (fun n =>
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n),
      (∀ j, (canonicalPoincarePairing Y).1 v
        ((quantumPoincareBasis Y φ').1 j) = 0) → v = 0 := by
    intro v hv
    refine (canonicalPoincarePairing Y).2.1 v ?_
    intro w
    have hw : w = ∑ j, (quantumPoincareBasis Y φ').1.repr w j •
        (quantumPoincareBasis Y φ').1 j :=
      ((quantumPoincareBasis Y φ').1.sum_repr w).symm
    rw [hw]
    simp only [map_sum, map_smul, hv, smul_zero, Finset.sum_const_zero]
  constructor
  · exact hpair
  · intro i
    rw [quantumPoincareBasis_dual Y φ', quantumPoincareBasis_dual Y' φ]
    rw [← sub_eq_zero]
    refine hsep _ ?_
    intro j
    rw [map_sub, LinearMap.sub_apply]
    have hdY : (canonicalPoincarePairing Y).1
        (((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2
          (quantumPoincareBasis Y φ').1) i) ((quantumPoincareBasis Y φ').1 j) =
        if j = i then 1 else 0 :=
      LinearMap.BilinForm.apply_dualBasis_left (B := (canonicalPoincarePairing Y).1)
        (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ').1 i j
    have hdY' : (canonicalPoincarePairing Y').1
        (((canonicalPoincarePairing Y').1.dualBasis (canonicalPoincarePairing Y').2
          (quantumPoincareBasis Y' φ).1) i) ((quantumPoincareBasis Y' φ).1 j) =
        if j = i then 1 else 0 :=
      LinearMap.BilinForm.apply_dualBasis_left (B := (canonicalPoincarePairing Y').1)
        (canonicalPoincarePairing Y').2 (quantumPoincareBasis Y' φ).1 i j
    rw [hdY, hbasis j, hpair_can, hdY']
    simp

end HodgeAtoms

