module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Relative cotangent comparison over a change of base with unchanged source. -/
theorem bigJFixed_loop_map_eq {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {p : St X ⟶ St C} {q : St X ⟶ St D} (γ : St D ⟶ St C) (e : 𝟙 _ ≫ p ≅ q ≫ γ)
    (G : RelativeDmCotangentPresentation p) (R : RelativeDmCotangentPresentation q) :
    bigJFixed_loop_map hX hC hD γ e G R =
  (dmDerivedPullbackIdentityIso X hX).inv.app (G.cotangentObject hX hC) ≫
    (RelativeDmCotangentDescent hX hX hC hD p q (𝟙 _) γ e G R).val
    := by unfold bigJFixed_loop_map
          rfl

end HodgeAtoms.Stack
