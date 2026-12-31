module
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Shrink inside the two connected components at the chosen point. -/
theorem regularSpecialization_integralCentre {K : Type} [Field K]
    {P C : Scheme.{0}} (i : C ⟶ P) [IsClosedImmersion i]
    (p : P ⟶ Spec (.of K)) [Smooth p] [Smooth (i ≫ p)]
    (x : C) (U : P.Opens) (hx : i x ∈ U) :
    ∃ V : P.Opens, i x ∈ V ∧ V ≤ U ∧ IsAffineOpen V ∧
      IsIntegral V.toScheme ∧ IsIntegral (i ⁻¹ᵁ V).toScheme := by
  have aux {X : Scheme.{0}} (q : X ⟶ Spec (.of K)) [Smooth q] (z : X) :
      ∃ W : X.Opens, z ∈ W ∧ IsIntegral W.toScheme := by
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
    let W : X.Opens := ⟨connectedComponent z,
      Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian z⟩
    have : ConnectedSpace W.toScheme :=
      isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := z))
    exact ⟨W, mem_connectedComponent, Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (W.ι ≫ q)⟩
  obtain ⟨A, ha, hi⟩ := aux p (i x)
  obtain ⟨B, hb, hj⟩ := aux (i ≫ p) x
  obtain ⟨T, ho, ht⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp B.isOpen
  let W : P.Opens := ⟨T, ho⟩
  have hW : i ⁻¹ᵁ W = B := SetLike.ext' ht
  have hxW : i x ∈ W := show x ∈ i ⁻¹ᵁ W from hW.symm ▸ hb
  obtain ⟨V, hv, h, le⟩ := exists_isAffineOpen_mem_and_subset
    (show i x ∈ U ⊓ A ⊓ W from ⟨⟨hx, ha⟩, hxW⟩)
  have : Nonempty V.toScheme := ⟨⟨_, h⟩⟩
  have : Nonempty (i ⁻¹ᵁ V).toScheme := ⟨⟨x, h⟩⟩
  have e : V ≤ A := fun _ hy => (le hy).1.2
  have f : i ⁻¹ᵁ V ≤ B := by
    rw [← hW]
    exact fun _ hy => (le hy).2
  exact ⟨V, h, fun _ hy => (le hy).1.1, hv, isIntegral_of_isOpenImmersion (P.homOfLE e),
    isIntegral_of_isOpenImmersion (C.homOfLE f)⟩

end HodgeAtoms.Stack
