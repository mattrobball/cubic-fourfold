module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Any smooth scheme chart of a smooth Artin stack is smooth over
the base scheme. The chart need not cover the stack. -/
theorem smoothAtlasComposite {S U : Scheme.{u}} {X : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (h : StackInGroupoids.Hom X (schemeStack S))
    (hs : IsSmoothOver ⟨X,h⟩) (t : StackInGroupoids.Hom (schemeStack U) X)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t) :
    IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp h) := by
  obtain ⟨A⟩ := hX.nonempty_smoothAtlas
  have hA := (isSmoothOver_iff_forall_atlas ⟨X,h⟩ hX).mp hs A
  obtain ⟨O, piO, hp', hs'⟩ := SmoothAtlas.atlasPullback_smooth_surj_etale_presentation X A t
  obtain ⟨c, hc⟩ : ∃ c, (O.equiv (op piO.U)).obj
    (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U)))) = c := ⟨_, rfl⟩
  obtain ⟨⟨⟨p⟩⟩, ⟨⟨p'⟩⟩, eW⟩ := c
  have hp : Smooth p := by
    cases O with
    | mk Ospace OisAlgebraicSpace Oequiv OisEquivalence Onaturality =>
      obtain ⟨O', hspace, hswap⟩ :=
        atlas_pair_common_smooth_refinement_chart_projection_swapped_representation
          A.map t ⟨Ospace, OisAlgebraicSpace, Oequiv, OisEquivalence, Onaturality⟩
      cases O' with
      | mk O'space O'isAlgebraicSpace O'equiv O'isEquivalence O'naturality =>
        cases hspace
        let Oreversed : SpaceRep t A.map :=
          ⟨Ospace, O'isAlgebraicSpace, O'equiv, O'isEquivalence, O'naturality⟩
        obtain ⟨-, -, hrep⟩ := ht
        obtain ⟨R, hR⟩ := hrep A.U A.map
        have hO : HoldsViaSome @Smooth Oreversed.toBase :=
          (representation_invariance (Or.inl rfl) R Oreversed).mp hR
        have hEvery : HoldsViaEvery @Smooth Oreversed.toBase :=
          (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
            Oreversed.isAlgebraicSpace Oreversed.toBase).mp hO
        have hpi := hEvery piO
        have hmap : piO.a ≫ Oreversed.toBase = yoneda.map p := by
          apply yonedaEquiv.injective
          have h1 := hswap (op piO.U) (piO.a.app (op piO.U) (𝟙 piO.U))
          rw [hc] at h1
          change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op piO.U)
            ((O'equiv (op piO.U)).obj
            (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U))))).snd = 𝟙 piO.U ≫ p
          rw [← h1]
          exact (Category.id_comp p).symm
        rw [hmap, Functor.preimage_map] at hpi
        exact hpi
  have heq : p' = yoneda.preimage (piO.a ≫ O.toBase) := by
    have hmap : piO.a ≫ O.toBase = yoneda.map p' := by
      apply yonedaEquiv.injective
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op piO.U)
        ((O.equiv (op piO.U)).obj
          (ULift.up (Discrete.mk (piO.a.app (op piO.U) (𝟙 piO.U))))).snd = 𝟙 piO.U ≫ p'
      rw [hc]
      exact (Category.id_comp p').symm
    rw [hmap, Functor.preimage_map]
  rw [← heq] at hp' hs'
  obtain ⟨u,hu⟩ := exists_schemeStackMap_eq_vcomp h t
  obtain ⟨v,hv⟩ := exists_schemeStackMap_eq_vcomp h A.map
  have eq {Y : Scheme.{u}} (f : StackInGroupoids.Hom (schemeStack Y) X)
      (g : Y ⟶ S) (e : schemeStackMap g = f.vcomp h)
      {W : Scheme.{u}} (w : W ⟶ Y) :
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op W)
        ((h.app ⟨op W⟩).toFunctor.obj ((f.app ⟨op W⟩).toFunctor.obj ⟨⟨w⟩⟩)) = w ≫ g := by
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op W)
      (((f.vcomp h).app ⟨op W⟩).toFunctor.obj ⟨⟨w⟩⟩) = _
    rw [← e,schemeStackMap_def]
    rfl
  have : Smooth v := by
    have H := eq A.map v hv (𝟙 _)
    rw [Category.id_comp] at H
    rw [← H]
    exact hA
  have hc' : p' ≫ u = p ≫ v := by
    rw [← eq t u hu, ← eq A.map v hv]
    exact hom_eq (yoneda.obj S) ((h.app ⟨op piO.U⟩).toFunctor.map eW.inv)
  have : Smooth (p' ≫ u) := hc'.symm ▸ inferInstanceAs (Smooth (p ≫ v))
  have : LocallyOfFinitePresentation u :=
    (locallyOfFinitePresentation_iff_comp_of_smooth_of_surjective p' u).2 inferInstance
  rw [← hu,schemeStackMap_def]
  exact schemeMap_isRepresentableWith u (P := @Smooth) (Smooth.of_comp_surjective p' u)

end HodgeAtoms.Stack
