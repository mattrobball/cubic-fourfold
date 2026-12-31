module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement.relativeDmCotangentCommonRefinement_flatCartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The functor to the categorical pullback of `F` along the identity, induced by the
square with first leg the identity functor and second leg `F`, is an equivalence: its
composite with the first projection is the identity, and the first projection is an
equivalence since the identity is one. -/
theorem isEquivalence_toFunctorToCategoricalPullback_idLeft
    {A B : Type*} [Category A] [Category B]
    (F : A ⥤ B) (e : (𝟭 A) ⋙ F ≅ F ⋙ (𝟭 B)) :
    ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        F (𝟭 B) A).obj
      { fst := 𝟭 A, snd := F, iso := e }).IsEquivalence := by
  haveI : (Limits.CategoricalPullback.π₁ F (𝟭 B)).IsEquivalence := inferInstance
  have key : ∀ Ψ : A ⥤ Limits.CategoricalPullback F (𝟭 B),
      Ψ ⋙ Limits.CategoricalPullback.π₁ F (𝟭 B) = 𝟭 A -> Ψ.IsEquivalence := by
    intro Ψ hΨ
    haveI : (Ψ ⋙ Limits.CategoricalPullback.π₁ F (𝟭 B)).IsEquivalence := by
      rw [hΨ]
      infer_instance
    exact Functor.isEquivalence_of_comp_right Ψ (Limits.CategoricalPullback.π₁ F (𝟭 B))
  apply key
  rfl

/-- Two presentations of the same morphism admit a common identity-square
refinement for which both legs are flat and étale over their chart pullbacks. -/
@[blueprint "relative_dm_cotangent_common_refinement_identity"]
theorem relativeDmCotangentCommonRefinement_identity
    {X S : StackInGroupoids.{u}} {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A B : RelativeDmCotangentPresentation f) :
    let cell :=
      (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
        (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm
    ∃ (C : RelativeDmCotangentPresentation f)
      (P : RelativeDmCotangentPresentationMap
        (X := X) (S := S) (X' := X) (S' := S) A C
        (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cell)
      (Q : RelativeDmCotangentPresentationMap
        (X := X) (S := S) (X' := X) (S' := S) B C
        (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cell),
      AlgebraicGeometry.Flat P.baseMap ∧
        AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.lift P.sourceMap C.chartMap P.chartsComm) ∧
        AlgebraicGeometry.Flat Q.baseMap ∧
        AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.lift Q.sourceMap C.chartMap Q.chartsComm) := by
  -- Specialise the flat-cartesian common refinement at the identity square of
  -- `f`. The identity of `S` is representable, representably flat (it is
  -- representably smooth, and smooth implies flat), and the square is
  -- 2-cartesian fibrewise since the comparison functor to the categorical
  -- pullback along the identity is an equivalence.
  have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
      (𝟙 S.toSchPseudofunctor) := by
    have hs := stackIdentity_isRepresentableWithSmooth S
    rw [isRepresentableWith_iff] at hs ⊢
    refine ⟨hs.1, hs.2.1, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hs.2.2 T t
    refine ⟨R, ?_⟩
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
    haveI := hπ
    exact (holdsViaSome_iff_exists R.toBase).2 ⟨π, inferInstance⟩
  refine relativeDmCotangentCommonRefinement_flatCartesian A B
    (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
    ((Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
      (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor)
        f).symm)
    (stackIdentity_isRepresentable S) (Or.inr hflat) ?_
  intro T
  exact isEquivalence_toFunctorToCategoricalPullback_idLeft _ _

end HodgeAtoms.Stack
