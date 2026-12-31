module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_comp_full
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `j : B ⟶ D` is fully faithful on the fibres over every scheme and `w` is isomorphic to
`g ≫ j`, then the square with top the identity of `A`, left `g`, right `w` and bottom `j` is
2-Cartesian. -/
theorem isTwoCartesian_id_of_fullyFaithful {A B D : StackInGroupoids.{u}}
    (g : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (j : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (hj : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (j.app b).toFunctor.Full ∧ (j.app b).toFunctor.Faithful)
    {w : A.toSchPseudofunctor ⟶ D.toSchPseudofunctor} (κ : g ≫ j ≅ w) :
    IsTwoCartesian (𝟙 A.toSchPseudofunctor) g w j := by
  let e : 𝟙 A.toSchPseudofunctor ≫ g ≅ g ≫ 𝟙 B.toSchPseudofunctor := λ_ g ≪≫ (ρ_ g).symm
  have h : IsTwoCartesian (𝟙 A.toSchPseudofunctor) g g (𝟙 B.toSchPseudofunctor) :=
    isTwoCartesian_of_isFiberwiseEquiv (StackInGroupoids.Hom.isFiberwiseEquiv_id A)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id B) e.hom.as
      (fun U => ⟨e.inv.as.app U, congrArg (fun x => x.as.app U) e.hom_inv_id,
        congrArg (fun x => x.as.app U) e.inv_hom_id⟩)
  have h1 : IsTwoCartesian (𝟙 A.toSchPseudofunctor) g (g ≫ j)
      (𝟙 B.toSchPseudofunctor ≫ j) := isTwoCartesian_comp_full hj h
  have h2 : IsTwoCartesian g (𝟙 A.toSchPseudofunctor) j w :=
    isTwoCartesian_of_iso_bottom κ (isTwoCartesian_swap (isTwoCartesian_of_iso_bottom (λ_ j) h1))
  exact isTwoCartesian_swap h2

end HodgeAtoms.Stack
