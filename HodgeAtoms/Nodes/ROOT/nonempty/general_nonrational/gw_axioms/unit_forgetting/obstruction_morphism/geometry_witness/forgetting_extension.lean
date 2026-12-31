module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgetting_left_leg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.promote_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.slice_extension_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.cone_extension_fibrewise_equiv

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem forgettingCone_extension
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hiF : IsSliceInclusion.{1, 0, 0, 1} F iF)
    (hiG : IsSliceInclusion.{1, 0, 0, 1} G iG)
    (fst : V ⟶ sliceExtension G)
    (g : sliceExtension F ⟶ sliceExtension G) (q : F ⟶ G)
    (hc : IsCoherentSliceComparison rfl rfl q g)
    (e : F.comp catULift.{1} ⟶ U) (π : U ⟶ G.comp catULift.{1})
    (θ : e ≫ π ≅ liftStrongTrans.{1} q)
    (hV : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid (V.obj ⟨T⟩))
    (he : ∀ T : LocallyDiscrete (Over S)ᵒᵖ, (e.app T).toFunctor.IsEquivalence)
    (iU : U ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U))
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U iU)
    (E : sliceExtension U ⟶ V.comp catULift.{1})
    (hE : ∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence)
    (eπ : ∀ T, (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
      (E ≫ liftStrongTrans.{1} fst)).app T ≅ (π ≫ liftStrongTrans.{1} iG).app T)
    (hn : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      U.map f ◁ (eπ b).hom ≫ ((π ≫ liftStrongTrans.{1} iG).naturality f).hom =
        ((iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
          (E ≫ liftStrongTrans.{1} fst)).naturality f).hom ≫
          (eπ a).hom ▷ (((Over.forget S).op.toPseudofunctor.comp
            (sliceExtension G)).comp catULift.{1}).map f) :
    ∃ k : sliceExtension F ⟶ V,
      (∀ T : Scheme.{0}, (k.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (k ≫ fst ≅ g) ∧
      Nonempty (liftStrongTrans.{1} (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
        (𝟙 (sliceExtension F) ≫ k)) ≫
        eqToHom (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V catULift.{1}) ≅
        e ≫ iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft E) := by
  let A := (Over.forget S).op.toPseudofunctor
  let j := iU ≫ A.whiskerLeft E
  obtain ⟨k, hL, hk⟩ := exists_sliceExtension_cone_comparison hV hiF (e ≫ j)
  refine ⟨k, cone_extension_fibrewise_equiv iF hiF iU hiU e he E hE k hL, ?_, ?_⟩
  · obtain ⟨P⟩ := promote_concrete A (M := sliceExtension G)
      (iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} fst))
      (π ≫ liftStrongTrans.{1} iG) eπ hn
    refine forgettingCone_leftLeg hiF hiG k fst g q hc e π θ j hk ⟨?_⟩
    exact (α_ iU (A.whiskerLeft E) (A.whiskerLeft (liftStrongTrans.{1} fst))) ≪≫
      whiskerLeftIso iU (A.whiskerLeftComp E (liftStrongTrans.{1} fst)).symm ≪≫ P
  · obtain ⟨K⟩ := hk
    obtain ⟨w⟩ := nonempty_whiskerLeft_iso A (λ_ k)
    exact ⟨whiskerRightIso (liftStrongTransIso (whiskerLeftIso iF w))
      (eqToHom (pseudofunctor_comp_assoc A V catULift.{1})) ≪≫ K⟩

end HodgeAtoms.Stack
