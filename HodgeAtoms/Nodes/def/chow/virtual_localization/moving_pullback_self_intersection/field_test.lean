module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.test_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Lift a field-valued point of a closed substack into an ambient atlas. -/
theorem exists_field_chart_test {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    (j : StackInGroupoids.Hom (schemeStack U) X)
    (he : IsRepresentableWith (HoldsViaSome @Etale) j)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) j)
    (T : ClosedSubstack X) (b : StackFieldPoint T.toStack.toSchPseudofunctor) :
    ∃ (k : Type u) (_ : Field k) (y : Spec (CommRingCat.of k) ⟶ U),
      T.objects.prop _ ((j.app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.obj (schemePt y)) ∧
      ∀ {z : X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of k))⟩},
        Nonempty (z ≅ (j.app _).toFunctor.obj (schemePt y)) →
        ∃ h : IsSpecOfField (Spec (CommRingCat.of k)),
          StackPoints.mk (X := X) ⟨b.S, b.isSpecOfField, b.x.obj⟩ =
            StackPoints.mk ⟨_, h, z⟩ := by
  obtain ⟨V, p, -, hp, hl⟩ := exists_etale_test_lift j he hs b.x.obj
  obtain ⟨s⟩ := nonempty_of_isSpecOfField b.isSpecOfField
  obtain ⟨v, -⟩ := hp.surj s
  let K := V.residueField v
  let S := Spec K
  let f := V.fromSpecResidueField v
  obtain ⟨y, ⟨e⟩⟩ := hl f
  refine ⟨K, inferInstance, y, ?_, ?_⟩
  · have := T.isClosedUnderMapObj
    have := T.isClosedUnderIsomorphisms
    exact (T.objects.prop _).prop_of_iso e.symm (T.objects.map_obj b.x.property (f ≫ p).op.toLoc)
  · rintro z ⟨ez⟩
    have h : IsSpecOfField S := IsSpecOfField.ofSpec K (Field.toIsField _)
    refine ⟨h, StackPoints.mk_eq_of_pullback_iso b.isSpecOfField h h (f ≫ p) (𝟙 S) ?_⟩
    exact e.symm ≪≫ ez.symm ≪≫ ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op S⟩)).app z).symm

end HodgeAtoms.Stack
