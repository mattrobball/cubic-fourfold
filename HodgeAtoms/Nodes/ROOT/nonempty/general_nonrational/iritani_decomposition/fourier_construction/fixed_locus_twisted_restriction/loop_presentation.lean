module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation

public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Changing the presentation of the target map of a relative cotangent comparison composes it
with the change of presentation. -/
theorem bigJFixed_loop_target_change {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {p : St X ⟶ St C} {q : St X ⟶ St D} (γ : St D ⟶ St C) (e : 𝟙 _ ≫ p ≅ q ≫ γ)
    (G : RelativeDmCotangentPresentation p) (R R' : RelativeDmCotangentPresentation q) :
    bigJFixed_loop_map hX hC hD γ e G R ≫ (dmCotangentIdentitySquareIso hX hD q R R').hom =
      bigJFixed_loop_map hX hC hD γ e G R' := by
  rw [bigJFixed_loop_map_eq, bigJFixed_loop_map_eq, Category.assoc]
  exact congrArg (fun m => (dmDerivedPullbackIdentityIso X hX).inv.app
      (G.cotangentObject hX hC) ≫ m)
    (relativeDmCotangentDescent_comp_identitySquareIso hX hX hC hD p q (𝟙 _) γ e G R R')

/-- Changing the presentation of the source map of a relative cotangent comparison composes it
with the change of presentation. -/
theorem bigJFixed_loop_source_change {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {p : St X ⟶ St C} {q : St X ⟶ St D} (γ : St D ⟶ St C) (e : 𝟙 _ ≫ p ≅ q ≫ γ)
    (G G' : RelativeDmCotangentPresentation p) (R : RelativeDmCotangentPresentation q) :
    (dmCotangentIdentitySquareIso hX hC p G G').hom ≫ bigJFixed_loop_map hX hC hD γ e G' R =
      bigJFixed_loop_map hX hC hD γ e G R := by
  rw [bigJFixed_loop_map_eq, bigJFixed_loop_map_eq]
  have n := (dmDerivedPullbackIdentityIso X hX).inv.naturality
    (dmCotangentIdentitySquareIso hX hC p G G').hom
  have c := dmStackDerivedPullback_map_identitySquareIso_comp hX hX hC hD p q (𝟙 _) γ e G G' R
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun x => x ≫ (RelativeDmCotangentDescent hX hX hC hD p q (𝟙 _) γ e G' R).val) n).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun m => (dmDerivedPullbackIdentityIso X hX).inv.app
          (G.cotangentObject hX hC) ≫ m) c)))

end HodgeAtoms.Stack
