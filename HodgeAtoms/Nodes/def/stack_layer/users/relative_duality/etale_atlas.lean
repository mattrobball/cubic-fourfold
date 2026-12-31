module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

/-! # The stack of an algebraic space has an étale atlas

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…dm_stack_qcoh_derived_category.algebraic_space_is_dm.etale_atlas` (stated there over
`Spec ℂ` at universe 0, for a presheaf `V` with the algebraic-space property and its discrete
pseudofunctor).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For every algebraic space `V` there are a scheme `U` and a morphism of stacks
`p : h_U ⟶ V` from the stack of `U` to the stack of `V` that is representable by algebraic
spaces with étale projections and with surjective projections, each read on étale
presentations. -/
@[blueprint "def.stack_layer.users.relative_duality.etale_atlas"]
theorem algebraicSpace_hasEtaleAtlas (V : AlgSpace.{u}) :
    ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace V)),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
  obtain ⟨U, a, ha⟩ := V.property.exists_etaleAtlas
  let p : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace V) :=
    HodgeAtoms.Stack.ofPresheafHom a
  have hp_hom : homOfStrongTrans p = a := by
    ext b x
    rfl
  have hrep : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace V).toSchPseudofunctor),
      ∃ R : SpaceRep p t, HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
    intro T t
    let g : yoneda.obj T ⟶ V.obj := homOfStrongTrans t
    obtain ⟨W, w, fst, hpb⟩ := ha.etale.1 g
    have hpb' : IsPullback fst (yoneda.map w) (homOfStrongTrans p) g := by
      simpa [hp_hom] using hpb
    obtain ⟨R, e, hR⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj U) (Y := V) (m := p) (t := t)
      (IsAlgebraicSpace.yoneda_obj W) hpb'
    let R' : SpaceRep p t := R
    have e' : R'.space = yoneda.obj W := e
    have hR' : R'.toBase = eqToHom e' ≫ yoneda.map w := hR
    let π : EtalePresentation R'.space :=
      { U := W
        a := eqToHom e'.symm
        isEtaleAtlas := EtaleAtlas.of_isIso (eqToHom e'.symm) }
    have hcomp : yoneda.preimage (π.a ≫ R'.toBase) = w := by
      simp [π, hR']
    refine ⟨R', ⟨π, ?_⟩, ⟨π, ?_⟩⟩
    · rw [hcomp]
      exact ha.etale.2 g fst w hpb
    · rw [hcomp]
      exact ha.surjective.2 g fst w hpb
  refine ⟨U, p,
    ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid V.obj T, fun T t => ?_⟩,
    ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid V.obj T, fun T t => ?_⟩⟩
  · obtain ⟨R, hE, -⟩ := hrep T t
    exact ⟨R, hE⟩
  · obtain ⟨R, -, hS⟩ := hrep T t
    exact ⟨R, hS⟩

end HodgeAtoms.Stack
