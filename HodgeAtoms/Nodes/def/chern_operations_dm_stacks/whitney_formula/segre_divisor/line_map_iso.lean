module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_residue_field_pullbacks_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_completion_hyperplane_zero_coord

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of rank-one finite locally free sheaves whose pullback to every field-valued point
is nonzero is an isomorphism. -/
theorem finiteLocallyFree_isIso_of_ne_zero_fieldPoints {T : Scheme.{u}}
    (A B : FiniteLocallyFreeSheaf T) (hA : ∀ t, A.rank t = 1) (hB : ∀ t, B.rank t = 1)
    (b : A ⟶ B)
    (h : ∀ (K : Type u) [Field K] (f : Spec (CommRingCat.of K) ⟶ T),
      (FiniteLocallyFreeSheaf.pullback f).map b ≠ 0) :
    IsIso b := by
  have iA : SheafOfModules.isInvertible T A.obj :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one A).2 hA
  have iB : SheafOfModules.isInvertible T B.obj :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one B).2 hB
  have hEpi : Epi b.hom := by
    apply epi_of_residueField_pullbacks_epi
    intro x
    let f : Spec (CommRingCat.of (T.residueField x)) ⟶ T := T.fromSpecResidueField x
    have hne := h (T.residueField x) f
    have hrank : ∀ (E : FiniteLocallyFreeSheaf T), (∀ t, E.rank t = 1) →
        SheafOfModules.isInvertible _ ((FiniteLocallyFreeSheaf.pullback f).obj E).obj :=
      fun E hE => (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).2 fun t => by
        rw [FiniteLocallyFreeSheaf.rank_pullback]
        exact hE _
    have := hrank A hA
    have := hrank B hB
    have hne' : ((FiniteLocallyFreeSheaf.pullback f).map b).hom ≠ 0 := fun h0 =>
      hne (ObjectProperty.hom_ext _ h0)
    have hiso : IsIso ((FiniteLocallyFreeSheaf.pullback f).map b).hom :=
      (projectiveCompletion_isIso_iff_ne_zero_specField _).2 hne'
    have hmap := FiniteLocallyFreeSheaf.pullback_map_hom f b
    have hiso' : IsIso ((Scheme.Modules.pullback f).map b.hom) := by
      rw [hmap] at hiso
      have h2 := @IsIso.of_isIso_comp_left _ _ _ _ _
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f A)) _ _ hiso
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f B).symm) _ h2
    exact IsIso.epi_of_iso _
  have hiso : IsIso b.hom := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible b.hom
  exact (ObjectProperty.isIso_hom_iff _).1 hiso

end HodgeAtoms.Stack
