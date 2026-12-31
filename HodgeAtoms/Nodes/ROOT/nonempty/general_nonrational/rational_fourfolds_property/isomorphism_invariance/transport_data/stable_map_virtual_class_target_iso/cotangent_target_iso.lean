module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.comparison_squares
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.inverse_pullback
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Mathlib.CategoryTheory.Functor.EpiMono

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of schemes over a common base induces an isomorphism on relative
cotangent complexes for any choices of the two presentations. -/
theorem relativeDmCotangentDescent_targetIso
    {Y Y' S : Scheme.{u}} (y : Y ⟶ S) (y' : Y' ⟶ S)
    (e : Y ≅ Y') (he : e.hom ≫ y' = y)
    (hY : IsDeligneMumford (schemeStack Y)) (hY' : IsDeligneMumford (schemeStack Y'))
    (hS : IsAlgebraicStack (schemeStack S))
    [HasDerivedCategory.{u + 1} (DifferentialStackModules (schemeStack Y))]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules (schemeStack Y'))]
    (A : RelativeDmCotangentPresentation (schemeStackMap y'))
    (B : RelativeDmCotangentPresentation (schemeStackMap y))
    (w : (schemeStackMap e.hom).vcomp (schemeStackMap y') =
      (schemeStackMap y).vcomp (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)) :
    IsIso (RelativeDmCotangentDescent hY' hY hS hS (schemeStackMap y') (schemeStackMap y)
      (schemeStackMap e.hom) (𝟙 _) (eqToIso w) A B).val := by
  have rightId {T : Scheme.{u}} (t : T ⟶ S) :
      (schemeStackMap t).vcomp (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) =
        schemeStackMap t := by
    rw [← schemeStackMap_id_eq, ← schemeStackMap_comp_eq, Category.comp_id]
  have unitSquare {T : Scheme.{u}} (t : T ⟶ S) :
      (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor).vcomp (schemeStackMap t) =
        (schemeStackMap t).vcomp (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) := by
    rw [rightId, ← schemeStackMap_id_eq, ← schemeStackMap_comp_eq, Category.id_comp]
  have baseId : (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor).vcomp
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) =
        Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor := by
    rw [← schemeStackMap_id_eq, ← schemeStackMap_comp_eq, Category.id_comp]
  have hi : (schemeStackMap e.hom).vcomp (schemeStackMap e.inv) =
      Pseudofunctor.StrongTrans.id (schemeStack Y).toSchPseudofunctor := by
    rw [← schemeStackMap_comp_eq, e.hom_inv_id, schemeStackMap_id_eq]
  have ih : (schemeStackMap e.inv).vcomp (schemeStackMap e.hom) =
      Pseudofunctor.StrongTrans.id (schemeStack Y').toSchPseudofunctor := by
    rw [← schemeStackMap_comp_eq, e.inv_hom_id, schemeStackMap_id_eq]
  have wi : (schemeStackMap e.inv).vcomp (schemeStackMap y) =
      (schemeStackMap y').vcomp (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) := by
    rw [rightId, ← schemeStackMap_comp_eq, ← he, e.inv_hom_id_assoc]
  let F := dmStackDerivedPullback (schemeStackMap e.inv) hY hY'
  let G := dmStackDerivedPullback (schemeStackMap e.hom) hY' hY
  let c := (RelativeDmCotangentDescent hY' hY hS hS (schemeStackMap y') (schemeStackMap y)
    (schemeStackMap e.hom) (𝟙 _) (eqToIso w) A B).val
  let d := (RelativeDmCotangentDescent hY hY' hS hS (schemeStackMap y) (schemeStackMap y')
    (schemeStackMap e.inv) (𝟙 _) (eqToIso wi) B A).val
  have : F.IsEquivalence := dmStackDerivedPullback_isEquivalence_of_inverse
    (schemeStackMap e.inv) (schemeStackMap e.hom) ih hi hY hY'
  have : IsIso (F.map c ≫ d) :=
    isIso_relativeDmCotangentDescent_comp hY' hY hY' hS hS hS w wi (unitSquare y') ih baseId
      A B A ((congrArg IsIso
        (relativeDmCotangentDescent_id_eqToIso hY' hS (unitSquare y') A)).mpr
        (Iso.isIso_hom ((dmDerivedPullbackIdentityIso _ hY').app (A.cotangentObject hY' hS))))
  have : IsIso (G.map d ≫ c) :=
    isIso_relativeDmCotangentDescent_comp hY hY' hY hS hS hS wi w (unitSquare y) hi baseId
      B A B ((congrArg IsIso
        (relativeDmCotangentDescent_id_eqToIso hY hS (unitSquare y) B)).mpr
        (Iso.isIso_hom ((dmDerivedPullbackIdentityIso _ hY).app (B.cotangentObject hY hS))))
  have : Mono c := F.mono_of_mono_map (mono_of_mono (F.map c) d)
  have : IsSplitEpi c := IsSplitEpi.mk' ⟨inv (G.map d ≫ c) ≫ G.map d,
    (Category.assoc _ _ _).trans (IsIso.inv_hom_id _)⟩
  exact isIso_of_mono_of_isSplitEpi c

end HodgeAtoms.Stack
