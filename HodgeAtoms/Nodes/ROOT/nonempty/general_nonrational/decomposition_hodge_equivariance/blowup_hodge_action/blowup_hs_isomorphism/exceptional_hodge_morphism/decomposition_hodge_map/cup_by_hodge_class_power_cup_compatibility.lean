module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The complex image of the `l`-th cup power of a rational class of Hodge type
`(1,1)` belongs to the de Rham Hodge component of type `(l,l)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power.cup_compatibility"]
theorem cupByHodgeClassPowerCupCompatibility
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : «def.projective_variety» Y.left Y.hom)
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)] :
    let X := TopCat.of (ComplexPoint Y)
    let BQ := ModuleCat.of ℚ ℚ
    let BC := ModuleCat.of ℂ ℂ
    let HQ : ℕ → ModuleCat ℚ := fun n => X.singularCohomology BQ ℚ BQ n
    let HC : ℕ → ModuleCat ℂ := fun n => X.singularCohomology BC ℂ BC n
    let hodge := (deRhamClass (E := Fin d → ℂ) (ComplexPoint Y)).2
    ∀ (c : HQ 2),
      (rationalToComplexCohomology X 2 c : HC 2) ∈ hodge 1 1 →
      ∀ l : ℕ,
        let power := (singularCohomologyCupPower X (K := ℚ) c).1 l
        (show 2 * l = l + l by omega) ▸
          (rationalToComplexCohomology X (2 * l) power : HC (2 * l)) ∈
          hodge l l := by
  intro X BQ BC HQ HC hodge c hc l
  obtain ⟨_, hone, hcup, _, _⟩ := complexCoefficientCupMultiplicative X
  have hone' :
      (rationalToComplexCohomology X 0
        ((singularCohomologyCupPower X (K := ℚ) c).1 0) : HC 0) =
        (X.singularCochainComplex BC ℂ BC).homologyπ 0 (X.constSingularCocycle ℂ (𝟙 BC)) := by
    rw [(singularCohomologyCupPower X (K := ℚ) c).2.1]
    exact hone
  have hjcup : ∀ (p q : ℕ) (x : HQ p) (y : HQ q),
      (rationalToComplexCohomology X (p + q)
        (X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
          (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
          (P := ModuleCat.of ℚ ℚ) (λ_ _).inv (λ_ _).hom p q (p + q) rfl x y) : HC (p + q)) =
      X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom p q (p + q) rfl
        (rationalToComplexCohomology X p x) (rationalToComplexCohomology X q y) := by
    intro p q x y
    exact hcup p q x y
  have mem_transport {i j : ℕ} (e : i = j) (v : HC i) (P : Submodule ℂ (HC j)) :
      (e ▸ v) ∈ P ↔ v ∈ (e.symm ▸ P : Submodule ℂ (HC i)) := by
    cases e
    rfl
  induction l with
  | zero =>
      change (rationalToComplexCohomology X 0
        ((singularCohomologyCupPower X (K := ℚ) c).1 0) : HC 0) ∈ hodge 0 0
      rw [hone']
      exact HodgeAtoms.unit_mem_deRhamHodge (E := Fin d → ℂ) (ComplexPoint Y)
  | succ l ih =>
      have hShift (a b m k p q : ℕ) (hm : l + l = m) (hk : a + b = k)
          (hp : l + a = p) (hq : l + b = q)
          (z : HC m) (hz : z ∈ (hm ▸ hodge l l : Submodule ℂ (HC m)))
          (v : HC k) (hv : v ∈ (hk ▸ hodge a b : Submodule ℂ (HC k))) :
          X.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC) (P := BC)
              (λ_ _).inv (λ_ _).hom m k (m + k) rfl z v ∈
            ((by omega : p + q = m + k) ▸ hodge p q) := by
        subst m
        subst k
        subst p
        subst q
        exact (mem_transport (Nat.add_add_add_comm l l a b) _ (hodge (l + a) (l + b))).mp
          ((cup_type_additive (E := Fin d → ℂ) (ComplexPoint Y)).1 l l a b ⟨z, hz⟩ ⟨v, hv⟩)
      have hz :
          (rationalToComplexCohomology X (2 * l)
            ((singularCohomologyCupPower X (K := ℚ) c).1 l) : HC (2 * l)) ∈
            ((show l + l = 2 * l by omega) ▸ hodge l l : Submodule ℂ (HC (2 * l))) := by
        exact (mem_transport (show 2 * l = l + l by omega) _ (hodge l l)).mp ih
      have hv : (rationalToComplexCohomology X 2 c : HC 2) ∈
          ((show 1 + 1 = 2 by omega) ▸ hodge 1 1 : Submodule ℂ (HC 2)) := by
        exact (mem_transport (show 2 = 1 + 1 by omega) _ (hodge 1 1)).mp hc
      change (show 2 * (l + 1) = (l + 1) + (l + 1) by omega) ▸
        (rationalToComplexCohomology X (2 * (l + 1))
          ((singularCohomologyCupPower X (K := ℚ) c).1 (l + 1)) : HC (2 * (l + 1))) ∈
        hodge (l + 1) (l + 1)
      rw [(singularCohomologyCupPower X (K := ℚ) c).2.2.1 l]
      simp only [Nat.mul_succ]
      rw [hjcup (2 * l) 2 ((singularCohomologyCupPower X (K := ℚ) c).1 l) c]
      exact (mem_transport (show 2 * l + 2 = (l + 1) + (l + 1) by omega) _
          (hodge (l + 1) (l + 1))).mpr
        (hShift 1 1 (2 * l) 2 (l + 1) (l + 1) (by omega) (by omega) rfl rfl _ hz
          (rationalToComplexCohomology X 2 c) hv)

end HodgeAtoms
