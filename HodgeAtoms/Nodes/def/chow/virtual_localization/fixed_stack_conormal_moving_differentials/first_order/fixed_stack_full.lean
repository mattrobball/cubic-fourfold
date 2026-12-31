module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.stage_full
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.«def».stack_layer.separated_isom_of_diagonal
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- If `m` is an equivalence and `m ⋙ p` is isomorphic to a fully faithful functor, then `p` is
fully faithful. -/
theorem full_faithful_of_equivalence_comp {A B C : Type*} [Category* A] [Category* B]
    [Category* C] (m : A ⥤ B) (p : B ⥤ C) (q : A ⥤ C) (hm : m.IsEquivalence) (e : m ⋙ p ≅ q)
    (hf : q.Full) (hg : q.Faithful) : p.Full ∧ p.Faithful := by
  have h1 : (m.asEquivalence.functor ⋙ p).Full := Functor.Full.of_iso e.symm
  have h2 : (m.asEquivalence.functor ⋙ p).Faithful := Functor.Faithful.of_iso e.symm
  have i := m.asEquivalence.invFunIdAssoc p
  exact ⟨Functor.Full.of_iso i, Functor.Faithful.of_iso i⟩

/-- Over each scheme, the evaluation functor from the fixed stack of a fixed component to the
ambient stack is full and faithful. -/
theorem EquivariantFixedComponentData.fixedStack_full_faithful {k : Type} [Field k] {r : ℕ}
    (D : EquivariantFixedComponentData k r) (V : Scheme.{0}) :
    letI := (torusReparametrizations_isFiltered D.torus.property).1
    (D.fixedStackPresentation.toOriginalOver.left.app ⟨op V⟩).toFunctor.Full ∧
      (D.fixedStackPresentation.toOriginalOver.left.app ⟨op V⟩).toFunctor.Faithful := by
  letI := (torusReparametrizations_isFiltered D.torus.property).1
  let R := D.fixedStackPresentation
  let s := TorusReparametrizations.ofIsogeny D.isogeny
    ⟨ULift.{0} (Fin r), inferInstance,
      ⟨(splitTorusOverSpecIso k (ULift.{0} (Fin r))).symm⟩⟩ D.isIsogeny
  have hs := D.stabilizes
  have hff : ∀ U : (Over (Spec (CommRingCat.of k)))ᵒᵖ,
      (R.toOriginal.hom.app ⟨U⟩).toFunctor.Full ∧
        (R.toOriginal.hom.app ⟨U⟩).toFunctor.Faithful := by
    intro U
    obtain ⟨e, _⟩ := R.compatible
    have i : ((R.colimit.cocone.leg s).hom.app ⟨U⟩).toFunctor ⋙
        (R.toOriginal.hom.app ⟨U⟩).toFunctor ≅ ((R.stages.forget.leg s).hom.app ⟨U⟩).toFunctor :=
      Cat.Hom.toNatIso ((TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{0,1}
        (⟨U⟩ : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ)).toPrelaxFunctor.map₂Iso
        ((stackUnderlying (Scheme.fppfTopology.over
          (Spec (CommRingCat.of k)))).toPrelaxFunctor.map₂Iso (e s)))
    obtain ⟨hf, hg⟩ := torusFixedStage_sliceFullFaithful D.space.stack D.space.action
      D.space.isDM.1 (fun U a b h P =>
        isSeparatedHom_isomToBase_of_hasSeparatedUnramifiedDiagonal _ D.diagonal a b h P)
      R.stages s U
    exact full_faithful_of_equivalence_comp _ _ _ (hs U) i hf hg
  obtain ⟨iso⟩ := R.toOriginalOver_iso
  obtain ⟨c, _⟩ := StackOver.ofSliceMap_comparison
    R.colimit.stackification.stack.property.1 D.space.stack.property.1
    R.colimit.stackification.stack.property.2 D.space.stack.property.2 R.toOriginal.hom
  have h1 := ofSlice_map_full
    R.colimit.stackification.stack.property.1 D.space.stack.property.1
    R.colimit.stackification.stack.property.2 D.space.stack.property.2 R.toOriginal.hom
    (fun U => (hff U).1) _ c (op V)
  have h2 := ofSlice_map_faithful
    R.colimit.stackification.stack.property.1 D.space.stack.property.1
    R.colimit.stackification.stack.property.2 D.space.stack.property.2 R.toOriginal.hom
    (fun U => (hff U).2) _ c (op V)
  have i := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso ⟨op V⟩)
  exact ⟨Functor.Full.of_iso i, Functor.Faithful.of_iso i⟩

end HodgeAtoms
