module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.proper_test_atlas
import HodgeAtoms.Nodes.«def».qrr_flow.grr.proper_test_restriction
import HodgeAtoms.Nodes.«def».qrr_flow.grr.proper_test_scheme
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_of_noetherian_affine_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_descends_scheme_stack_map_rep
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothMonomorphismOpenImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteProperQuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack TauCeti.AlgebraicGeometry.Spaces

set_option backward.isDefEq.respectTransparency false

/-- A proper morphism of separated finite-type Deligne-Mumford stacks over the complex
numbers, fully faithful on every fibre category over a scheme test, is a closed immersion
of stacks. -/
theorem isClosedImmersion_of_proper_fullyFaithful {X Z : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Z X) (hi : IsProperMorphismDMStacks hZ hX i)
    (hf : ∀ T : Scheme.{0}, (i.left.app ⟨op T⟩).toFunctor.Full)
    (hm : ∀ T : Scheme.{0}, (i.left.app ⟨op T⟩).toFunctor.Faithful) :
    Stack.IsClosedImmersion i.left := by
  refine stackClosedImmersion_of_noetherianAffineTests i.left ?_ ?_
  · obtain ⟨A, -, hA⟩ := hX.2.2.exists_atlas
    exact ⟨hX.2.2.isAlgebraicStack, A, hA⟩
  · intro U _ _ t
    have hthin : ∀ (T : Scheme.{0}) (t' : StackInGroupoids.Hom (schemeStack T) X.X)
        (b : Scheme.{0}ᵒᵖ), ∀ c d :
        CategoricalPullback (i.left.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor,
        Subsingleton (c ⟶ d) := by
      intro T t' b c d
      refine ⟨fun α β => ?_⟩
      have hsnd : α.snd = β.snd := Discrete.hom_eq
      have : (i.left.app ⟨b⟩).toFunctor.Faithful := hm b.unop
      have hfst : α.fst = β.fst := by
        apply Functor.Faithful.map_injective (F := (i.left.app ⟨b⟩).toFunctor)
        refine (cancel_mono d.iso.hom).1 ?_
        rw [α.w, β.w, hsnd]
      exact CategoricalPullback.hom_ext hfst hsnd
    obtain ⟨R⟩ := spaceRep_of_thin_algebraic i.left hZ.1.isAlgebraicStack
      hX.1.isAlgebraicStack t (hthin U t)
    refine ⟨R, ?_⟩
    -- The representing map is a monomorphism: sections are determined by their
    -- image in the test scheme, by full faithfulness on fibres.
    have hmono : Mono R.toBase := by
      refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ R.toBase ?_
      intro b
      apply (CategoryTheory.mono_iff_injective _).2
      intro x y hxy
      have hsnd : (R.objOf x).snd = (R.objOf y).snd :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).injective (by
          rw [← R.toBase_app, ← R.toBase_app]; exact hxy)
      have : (i.left.app ⟨b⟩).toFunctor.Full := hf b.unop
      have : (i.left.app ⟨b⟩).toFunctor.Faithful := hm b.unop
      let eF : (i.left.app ⟨b⟩).toFunctor.obj (R.objOf x).fst ≅
          (i.left.app ⟨b⟩).toFunctor.obj (R.objOf y).fst :=
        (R.objOf x).iso ≪≫
          eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj hsnd) ≪≫ (R.objOf y).iso.symm
      let eZ := (i.left.app ⟨b⟩).toFunctor.preimageIso eF
      have hmap_eZ : (i.left.app ⟨b⟩).toFunctor.map eZ.hom = eF.hom := by
        simp [eZ]
      obtain ⟨e⟩ : Nonempty (R.objOf x ≅ R.objOf y) := ⟨CategoricalPullback.mkIso eZ
        (eqToIso hsnd) (by
          rw [hmap_eZ]
          simp [eF, Category.assoc, eqToHom_map])⟩
      have hpt : R.pointOf (R.objOf x) = R.pointOf (R.objOf y) :=
        by
          have := R.isEquivalence b
          exact hom_eq R.space (T := b.unop) ((R.equiv b).inv.map e.hom)
      rwa [R.pointOf_objOf, R.pointOf_objOf] at hpt
    have : Mono R.toBase := hmono
    obtain ⟨π,hl⟩ := qrrProperTestAtlas hX hZ i hi U t R
    obtain ⟨B,hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
      ({U,π.U} : Set Scheme.{0})
    have hu := hB U (by simp)
    have hp := hB π.U (by simp)
    have hr := qrrProperTestRestriction U R.space R.isAlgebraicSpace R.toBase π B hu hp hl
    obtain ⟨V,⟨e⟩⟩ := qrrProperTestExtend U R.space R.isAlgebraicSpace R.toBase π B hu hp hr
    let g := yoneda.preimage (e.hom ≫ R.toBase)
    have hg : yoneda.map g = e.hom ≫ R.toBase := yoneda.map_preimage _
    have : Mono (yoneda.map g) := by rw [hg]; infer_instance
    have hm' : Mono g := yoneda.mono_of_mono_map inferInstance
    have hh : AlgebraicGeometry.IsClosedImmersion g :=
      (AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono g).mpr
        ⟨qrrProperTestScheme hX hZ i hi U t R V e, hm'⟩
    apply ((MorphismProperty.relative yoneda (@AlgebraicGeometry.IsClosedImmersion)).cancel_left_of_respectsIso e.hom R.toBase).mp
    rw [← hg]
    exact MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion) hh

end HodgeAtoms
