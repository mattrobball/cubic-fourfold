module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation_alg_space_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_pullback_scheme_etale_space_scheme_separated

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- In the well-nigh affine situation of Tag 0DUQ, the pullback algebraic space of a
representable étale morphism along a well-nigh affine chart is represented by a scheme étale
over the chart: pulling back the other well-nigh affine chart gives a finite surjective
cover by a scheme finite over an affine scheme, hence affine by Tag 0DUN (Lemma 106.13.3).
Without the well-nigh affine hypotheses this is false for a general algebraic space étale
over a scheme. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_pullback_scheme_etale_space_scheme"]
theorem wellNighAffine_coarseInduced_etale_pullbackScheme_etaleSpace_scheme
    (W' W : StackInGroupoids.{u})
    (V' V : Scheme.{u}) (hV' : IsAffine V') (hV : IsAffine V)
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep v' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (g : StackInGroupoids.Hom W' W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (R : SpaceRep g v) (hR : HoldsViaSome @Etale R.toBase) :
    ∃ (P : Scheme.{u}) (gP : P ⟶ V) (e : yoneda.obj P ≅ R.space),
      Etale gP ∧ e.hom ≫ R.toBase = yoneda.map gP := by
  have hsep : IsSeparatedHom R.toBase :=
    wellNighAffine_coarseInduced_etale_pullbackScheme_etaleSpace_separated
      W' W V' V hV' hV v' v hv' hv g hg_et R hR
  obtain ⟨P, e0, gP, he0, hgPet, -⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation_algSpaceScheme
      V R.space R.isAlgebraicSpace R.toBase hR hsep
  exact ⟨P, gP, e0, hgPet, he0⟩

end HodgeAtoms.Stack
