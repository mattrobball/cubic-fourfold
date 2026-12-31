module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasting
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.transfer
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_overlap
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Transport from the presentation over the seed base to the composite presentation
preserves both the change of base map and the induced loop. -/
theorem bigJFixed_piece_loop_recell {Q B D : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    {f : St Q ⟶ St B} {q : St Q ⟶ St D} {γ : St D ⟶ St B}
    (d : f ≅ q ≫ γ) (η : q ≅ q) (v : f ≅ f)
    (h : d ≪≫ whiskerRightIso η γ = v ≪≫ d)
    (G : RelativeDmCotangentPresentation f) (R : RelativeDmCotangentPresentation q)
    (G₁ : RelativeDmCotangentPresentation (q ≫ γ))
    (W : StackCotangentTransitivityForComposite q γ hQ hD hB R G₁) :
    let c := bigJFixed_loop_map hQ hB hB (𝟙 _) ((λ_ f) ≪≫ d ≪≫ (ρ_ (q ≫ γ)).symm) G G₁
    c ≫ relativeDmCotangentChangeBaseMap γ _ W.chartComparison hQ hD hB =
      bigJFixed_loop_map hQ hB hD γ ((λ_ f) ≪≫ d) G R ∧
    bigJFixed_loop_map hQ hB hB (𝟙 _) ((λ_ f) ≪≫ v ≪≫ (ρ_ f).symm) G G ≫ c =
      c ≫ bigJFixed_loop_map hQ hB hB (𝟙 _)
        ((λ_ (q ≫ γ)) ≪≫ whiskerRightIso η γ ≪≫ (ρ_ (q ≫ γ)).symm) G₁ G₁ := by
  dsimp only
  constructor
  · rw [relativeDmCotangentChangeBaseMap_eq_descent, ← bigJFixed_loop_map_eq]
    refine Eq.trans (bigJFixed_loop_square hQ hB hB hD hD _ _ ((λ_ f) ≪≫ d)
      ((λ_ q) ≪≫ (ρ_ q).symm) ((ρ_ γ) ≪≫ (λ_ γ).symm) ?_ G G₁ R R) ?_
    · apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory
    · rw [bigJFixed_loop_identity, Category.comp_id]
  · refine bigJFixed_loop_square hQ hB hB hB hB _ _ _ _ (Iso.refl _) ?_ G G G₁ G₁
    apply Iso.ext
    have he := congrArg Iso.hom h
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at he ⊢
    calc
      _ = (λ_ f).hom ≫ (d.hom ≫ η.hom ▷ γ) ≫ (ρ_ (q ≫ γ)).inv ≫ (q ≫ γ) ◁ (λ_ (𝟙 _)).inv := by bicategory
      _ = _ := by rw [he]; bicategory

end HodgeAtoms.Stack
