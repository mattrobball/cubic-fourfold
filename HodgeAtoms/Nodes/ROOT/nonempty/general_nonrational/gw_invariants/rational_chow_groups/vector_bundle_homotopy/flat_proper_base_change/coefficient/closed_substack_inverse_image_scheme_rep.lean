module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The scheme-theoretic inverse image of a closed substack along a morphism
from a scheme is a closed subscheme of the scheme: the closed immersion has a
space representation over the chart, its representing algebraic space maps to
the chart by a presheaf closed immersion and is therefore a scheme `J` closed
in the chart, and a scheme representation gives a 2-Cartesian square.
Step of `chart_zpart_closed_rep_space_rep`. -/
@[blueprint "closed_substack_inverse_image_scheme_rep"]
theorem closedSubstackInverseImageSchemeRep {B : Scheme.{u}} {X : StackOver B}
    (V : ClosedSubstack X.X) (U : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack U) X.X) :
    ∃ (J : Scheme.{u}) (ιJ : J ⟶ U)
      (rJ : StackInGroupoids.Hom (schemeStack J) V.toStack),
      AlgebraicGeometry.IsClosedImmersion ιJ ∧
      IsTwoCartesian rJ (HodgeAtoms.schemeStackMap ιJ) (V.inclusionOver X).left t := by
  classical
  have hi : IsClosedImmersion (V.inclusionOver X).left := V.isClosedImmersion
  obtain ⟨R, hR⟩ := hi.exists_spaceRep U t
  -- The representing algebraic space is a scheme: pull back along the identity.
  obtain ⟨J, ιJ, e, hιJ, he⟩ :
      ∃ (J : Scheme.{u}) (ιJ : J ⟶ U) (e : yoneda.obj J ≅ R.space),
        AlgebraicGeometry.IsClosedImmersion ιJ ∧ e.hom ≫ R.toBase = yoneda.map ιJ := by
    let hrep := hR.rep
    let Z := hrep.pullback (𝟙 (yoneda.obj U))
    let j := hrep.snd (𝟙 (yoneda.obj U))
    have hpb := hrep.isPullback (𝟙 (yoneda.obj U))
    have hfist : IsIso (hrep.fst (𝟙 (yoneda.obj U))) := hpb.isIso_fst_of_isIso
    exact ⟨Z, j, asIso (hrep.fst (𝟙 (yoneda.obj U))), hR.property_snd (𝟙 (yoneda.obj U)),
      by rw [asIso_hom, hpb.w, Category.comp_id]⟩
  have h₀eq : yoneda.preimage (e.hom ≫ R.toBase) = ιJ := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, he]
  have hsq := spaceRep_isTwoCartesian (V.inclusionOver X).left t R e
  refine ⟨J, ιJ, (HodgeAtoms.Stack.ofPresheafHom e.hom :
      (schemeStack J).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) ≫
    R.bicategoricalEquivalence.hom ≫
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (V.inclusionOver X).left t, hιJ, ?_⟩
  rw [← h₀eq]
  exact hsq

end HodgeAtoms.Stack
