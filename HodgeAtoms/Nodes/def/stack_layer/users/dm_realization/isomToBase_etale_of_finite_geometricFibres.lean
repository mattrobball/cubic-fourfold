module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.isom_etale_presentation_lft
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.isom_group_object
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.chart_locallyQuasiFinite_of_finite_geometricFibres
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.lqf_space_over_field_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.finite_points_of_finite_rational_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic

/-!
# Étale self-isomorphism spaces with finite geometric fibres

For an algebraic stack, an object over `Spec K` (`K` algebraically closed of characteristic
zero), and a representation of its self-isomorphism presheaf, if every geometric fibre of the
structure map to `h_{Spec K}` is finite then that structure map is étale as a presheaf morphism.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Let `X` be an algebraic stack, `K` an algebraically closed field of characteristic zero,
`c` an object of `X` over `Spec K`, and `R₀` a representation of the self-isomorphism presheaf
of `c` by an algebraic space. If the fibre of `Isom_{Spec K}(c, c) ⟶ h_{Spec K}` over every
`t : Spec Ω ⟶ Spec K`, for `Ω` algebraically closed, is finite, then
`Isom_{Spec K}(c, c) ⟶ h_{Spec K}` is étale as a presheaf morphism. -/
@[blueprint "def.stack_layer.users.dm_realization.isomToBase_etale_of_finite_geometricFibres"]
theorem isomToBase_etale_of_finite_geometricFibres {X : StackInGroupoids.{0}}
    (hX : IsAlgebraicStack X)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {c : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) X}
    (R₀ : SpaceRep c c)
    (hfin : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K)),
      Finite {y : R₀.isomSpace.obj (op (Spec (CommRingCat.of Ω))) //
        R₀.isomToBase.app _ y = t}) :
    MorphismProperty.presheaf @Etale R₀.isomToBase := by
  obtain ⟨π₀, hlft⟩ :=
    exists_etalePresentation_isomSpace_locallyOfFiniteType X hX c c R₀
  haveI := hlft
  have hlqf : LocallyQuasiFinite (yoneda.preimage (π₀.a ≫ R₀.isomToBase)) :=
    HodgeAtoms.etalePresentation_locallyQuasiFinite_of_finite_geometricFibres
      R₀.isomToBase π₀ _ (yoneda.map_preimage _).symm
      (fun Ω _ _ t => by
        have htapp : (yoneda.map t).app _ (𝟙 _) = t := by
          simp only [CategoryTheory.yoneda_map_app]
          exact Category.id_comp t
        rw [htapp]
        exact hfin Ω t)
  obtain ⟨G, f, e, he, hf⟩ :=
    exists_scheme_of_etalePresentation_locallyQuasiFinite_to_field K _
      (relativeDiagonalTest_isomSpace_algebraic R₀) R₀.isomToBase π₀ hlft hlqf
  haveI := hf
  obtain ⟨hgrp⟩ := nonempty_grpObj_of_isomSpace_iso R₀ f e he
  haveI := hgrp
  have he_app : ∀ {V : Scheme.{0}} (s : V ⟶ G),
      R₀.isomToBase.app (op V) (e.hom.app (op V) s) = s ≫ f := by
    intro V s
    have h := congrArg (fun φ => φ.app (op V) s) he
    simpa using h
  haveI : Finite {y : R₀.isomSpace.obj (op (Spec (CommRingCat.of K))) //
      R₀.isomToBase.app _ y = 𝟙 _} := hfin K (𝟙 _)
  have hsec : Finite {s : Spec (CommRingCat.of K) ⟶ G // s ≫ f = 𝟙 _} := by
    have equivSec :
        {s : Spec (CommRingCat.of K) ⟶ G // s ≫ f = 𝟙 _} ≃
          {y : R₀.isomSpace.obj (op (Spec (CommRingCat.of K))) //
            R₀.isomToBase.app _ y = 𝟙 _} :=
      Equiv.subtypeEquiv (e.app (op (Spec (CommRingCat.of K)))).toEquiv (fun s => by
        rw [Iso.toEquiv_fun, Iso.app_hom, he_app])
    exact Finite.of_equiv _ equivSec.symm
  have het : Etale f :=
    (etale_of_groupScheme_of_charZero_of_finite_rationalPoints f hsec).1
  have hq : R₀.isomToBase = e.inv ≫ yoneda.map f := by
    rw [← he, Iso.inv_hom_id_assoc]
  rw [hq]
  haveI : (MorphismProperty.presheaf @Etale).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange _).respectsIso
  exact MorphismProperty.RespectsIso.precomp _ e.inv _
    (MorphismProperty.relative_map (P := @Etale) het)

end HodgeAtoms.Stack
