module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_of_parametrization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_degree_dichotomy
import HodgeAtoms.Nodes.def.projective_variety
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

/-- For a marked family over a complex scheme `S` and a complex point `s` of `S`, vanishing of the
fiber class at `s` forces every normalization parametrization of the fiber to have zero degree
against a given ample invertible sheaf. -/
@[blueprint "fiber_class_zero_each_parametrization_class"]
theorem fiberClassZeroEachParametrizationClass
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over B) (s : Over.mk (𝟙 B) ⟶ S)
    (ξ : MarkedMapObject Y.structureMap S.hom n)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (h0 : complexFiberClass (Over.mk Y.structureMap) S n ξ s = 0) :
    letI : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) B)).left :=
      { toIsLocallyNoetherian :=
          LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) B)
        toCompactSpace :=
          QuasiCompact.compactSpace_of_compactSpace (ProjectiveSpace.toBase (Fin 2) B) }
    ∀ (p : ComplexFiberParametrization Y.over (S := S) n ξ s)
      (v : complexFiberComponents Y.over (S := S) n ξ s),
      cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.structureMap A
        (imageCycle (complexFiberFamilyOf Y.over (S := S) n ξ s p v).left) = 0 := by
  letI : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) B)).left :=
    { toIsLocallyNoetherian :=
        LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) B)
      toCompactSpace :=
        QuasiCompact.compactSpace_of_compactSpace (ProjectiveSpace.toBase (Fin 2) B) }
  intro p v
  have hnonneg : ∀ w : complexFiberComponents Y.over (S := S) n ξ s,
      0 ≤ cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.structureMap A
        (imageCycle (complexFiberFamilyOf Y.over (S := S) n ξ s p w).left) :=
    fun w => (rationalCurveDegreeDichotomy Y A hA
      (complexFiberFamilyOf Y.over (S := S) n ξ s p w)).1
  have hclass : stableMapHomologyClass Y.over (complexFiberComponents Y.over (S := S) n ξ s)
      (fun w => ⟨Point.map (complexFiberFamilyOf Y.over (S := S) n ξ s p w),
        Point.continuous_map (complexFiberFamilyOf Y.over (S := S) n ξ s p w)⟩) = 0 :=
    (complexFiberClass_eq_of_parametrization Y.over S n ξ s p).symm.trans h0
  have hsum : ∑ w : complexFiberComponents Y.over (S := S) n ξ s,
      cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.structureMap A
        (imageCycle (complexFiberFamilyOf Y.over (S := S) n ξ s p w).left) = 0 := by
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    rw [← map_sum]
    show cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.over.hom A
        (∑ w : complexFiberComponents Y.over (S := S) n ξ s,
          imageCycle (complexFiberFamilyOf Y.over (S := S) n ξ s p w).left) = 0
    have hcompat := homologicalClassCompatibility Y.over hd.choose
      (complexFiberComponents Y.over (S := S) n ξ s)
      (complexFiberFamilyOf Y.over (S := S) n ξ s p) A
    dsimp only at hcompat
    rw [hcompat, hclass]
    simp
  exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun w _ => hnonneg w)).1 hsum v (Finset.mem_univ v)

end HodgeAtoms
