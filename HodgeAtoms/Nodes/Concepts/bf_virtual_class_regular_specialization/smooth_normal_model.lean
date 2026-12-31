module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normal_model
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocusCodimensionZero
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisorIntegral

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry (IsNormalScheme)

namespace HodgeAtoms.Stack

/-- On integral charts the finite normal models compare by smooth dominant
Cartesian maps without specifying a common open in advance. -/
theorem regularSpecialization_smoothNormalModel {X X' Y Y' : Scheme.{0}}
    [IsNoetherian X] [IsLocallyNoetherian X'] [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral X'] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral Y'] [IsNormalScheme Y] [IsNormalScheme Y']
    (n : Y ⟶ X) (n' : Y' ⟶ X') [IsFinite n] [IsFinite n'] [IsDominant n]
    (hn : Stacks.AlgebraicGeometry.IsBirational n)
    (hn' : ∀ U : X'.Opens, (U : Set X').Nonempty → IsNormalScheme U →
        Dense (n' ⁻¹ᵁ U : Set Y') ∧ IsIso (n' ∣_ U))
    (g : X' ⟶ X) [Smooth g] :
    ∃ h : Y' ⟶ Y, IsPullback h n' n g ∧ Smooth h ∧ IsDominant h := by
  obtain ⟨U, hd, hi⟩ :=
    Stacks.AlgebraicGeometry.exists_dense_open_isIso_morphismRestrict_of_isBirational_of_isNoetherian n hn
  have normal : Stacks.AlgebraicGeometry.IsNormal Y :=
    ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  have hU := Stacks.AlgebraicGeometry.isNormal_of_smooth (inv (n ∣_ U) ≫ (n ⁻¹ᵁ U).ι)
  have hv := Stacks.AlgebraicGeometry.isNormal_of_smooth (g ∣_ U)
  obtain ⟨hd', hi'⟩ := hn' (g ⁻¹ᵁ U) (hd.preimage g.isOpenMap).nonempty
    ⟨hv.stalk_isDomain, hv.stalk_normal⟩
  obtain ⟨h, sq, sm⟩ := regularSpecialization_normalSquare n n' g U
    (n.dense_preimage_of_isDominant hd.nonempty) hd'
  exact ⟨h, sq, sm, Stacks.Chow.isDominant_of_flat h⟩

end HodgeAtoms.Stack
