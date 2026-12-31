module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.domain
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechRetracts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.section_retraction
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.retracts.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_general_bc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.alg_space_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

/-! # The doubled retraction on differentials pulled back along a map and a section -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open SimplicialSpaceEtaleSite

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Let `p : W ⟶ U` have a section `s`, and let the points of `W` over doubled levels be glued from
their two halves. For every `k : Y ⟶ U` and common section `δ` of the doubled projections of `Y`,
the pullback along `k` and `s` of the relative differentials of `p` has a retraction for the
doubled diagram. -/
theorem GluesDoubled.doubleCechRetracts {W U Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {p : W ⟶ U}
    (H : GluesDoubled p) (s : U ⟶ W) (hs : s ≫ p = 𝟙 U) (k : Y ⟶ U)
    (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
    (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y) :
    DoubleCechRetracts Y δ hp hq
      ((modulePullback (SimplicialSpaceEtaleSite.structureSheaf U)
        (SimplicialSpaceEtaleSite.structureSheaf Y) (Ringed k)).obj
        ((modulePullback (SimplicialSpaceEtaleSite.structureSheaf W)
          (SimplicialSpaceEtaleSite.structureSheaf U) (Ringed s)).obj
          (sheafDifferentialPair (Ringed p).structureMap).1)) := by
  obtain ⟨E, q, r, σ, ν, hE, hw, hσq, hσr, hν₁, hν₂, hσν, hνq⟩ := H.exists_domain s hs k δ hp hq
  obtain ⟨f, hf, -⟩ := simplicialDifferentials_cartesian_baseChange p q r k hw
    (fun n => algSpacePullbackIsTwoCartesian (hE n).2.flip)
  obtain ⟨e, -⟩ := ringedToposMorphism_square_iso r σ s k hσr
  exact DoubleCechRetracts.of_iso
    ((modulePullback _ _ (Ringed σ)).mapIso (asIso f).symm ≪≫
      (modulePullbackCompIso (Ringed r) (Ringed σ)).symm.app _ ≪≫
      (modulePullbackTwoIso e).app _ ≪≫ (modulePullbackCompIso (Ringed s) (Ringed k)).app _)
    (doubleCechRetracts_section_differentials q σ δ ν hp hq hσq hν₁ hν₂ hσν hνq)

end HodgeAtoms.Stack
