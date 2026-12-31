module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.coherent_slice_comparison_of_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_slice_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_change_projection

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Lift the slice contraction to the chosen presentations of the two universal
curves. The comparison uses the specified inclusions and insertion over the base. -/
theorem forgettingChosenContraction
    {S : Scheme.{0}}
    {B C B' C' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (q : C ⟶ B) (i : C ⟶ B') (q' : C' ⟶ B')
    (hB : ∀ U : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨U⟩))
    (hC : ∀ U : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨U⟩))
    (hB' : ∀ U : (Over S)ᵒᵖ, IsGroupoid (B'.obj ⟨U⟩))
    (hC' : ∀ U : (Over S)ᵒᵖ, IsGroupoid (C'.obj ⟨U⟩))
    (sB : B.IsStack (Scheme.fppfTopology.over S))
    (sC : C.IsStack (Scheme.fppfTopology.over S))
    (sB' : B'.IsStack (Scheme.fppfTopology.over S))
    (sC' : C'.IsStack (Scheme.fppfTopology.over S))
    (hX : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((TauCeti.Stack.twoFiberProduct q' i).obj ⟨U⟩))
    (hY : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((TauCeti.Stack.twoFiberProduct q q).obj ⟨U⟩))
    (sX : (TauCeti.Stack.twoFiberProduct q' i).IsStack (Scheme.fppfTopology.over S))
    (sY : (TauCeti.Stack.twoFiberProduct q q).IsStack (Scheme.fppfTopology.over S))
    {jB : B ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B)}
    {jC : C ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension C)}
    {jB' : B' ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B')}
    {jC' : C' ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension C')}
    (hjB : IsSliceInclusion.{1, 0, 0, 1} B jB) (hjC : IsSliceInclusion.{1, 0, 0, 1} C jC)
    (hjB' : IsSliceInclusion.{1, 0, 0, 1} B' jB') (hjC' : IsSliceInclusion.{1, 0, 0, 1} C' jC')
    (Q : sliceExtension C ⟶ sliceExtension B) (I : sliceExtension C ⟶ sliceExtension B')
    (Q' : sliceExtension C' ⟶ sliceExtension B')
    (hQ : jC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft Q ≅ q ≫ jB)
    (hQ' : jC' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft Q' ≅ q' ≫ jB')
    (hI : Pseudofunctor.CoGrothendieck.map I ⋙ sliceExtensionTotalComparison B' ≅
      sliceExtensionTotalComparison C ⋙ Pseudofunctor.CoGrothendieck.map i)
    (hbase : ∀ z, (Pseudofunctor.CoGrothendieck.forget B').IsHomLift
      (𝟙 ((sliceExtensionTotalComparison C).obj z).base) (hI.hom.app z))
    (r : TauCeti.Stack.twoFiberProduct q' i ⟶ TauCeti.Stack.twoFiberProduct q q)
    (e : r ≫ TauCeti.Stack.twoFiberProduct.fst q q ≅ TauCeti.Stack.twoFiberProduct.snd q' i) :
    let a := sliceExtensionMap q'
    let b := sliceExtensionMap i
    let c := sliceExtensionMap q
    let x := TauCeti.Stack.twoFiberProduct.lift a b
      (sliceExtensionMap (TauCeti.Stack.twoFiberProduct.fst q' i))
      (sliceExtensionMap (TauCeti.Stack.twoFiberProduct.snd q' i))
      (sliceExtensionMap_twoFiberProduct_commIso q' i hC' hC hB' sC' sC sB' hX sX)
    let y := TauCeti.Stack.twoFiberProduct.lift c c
      (sliceExtensionMap (TauCeti.Stack.twoFiberProduct.fst q q))
      (sliceExtensionMap (TauCeti.Stack.twoFiberProduct.snd q q))
      (sliceExtensionMap_twoFiberProduct_commIso q q hC hC hB sC sC sB hY sY)
    ∃ (eq : Q ≅ c) (ei : I ≅ b) (eq' : Q' ≅ a)
      (R : TauCeti.Stack.twoFiberProduct Q' I ⟶ TauCeti.Stack.twoFiberProduct Q Q),
      let f := TauCeti.Stack.twoFiberProduct.fst a b
      let g := TauCeti.Stack.twoFiberProduct.snd a b
      let p := TauCeti.Stack.twoFiberProduct.fst c c
      let t := TauCeti.Stack.twoFiberProduct.snd c c
      let u := TauCeti.Stack.twoFiberProduct.lift Q' I f g
        (whiskerLeftIso f eq' ≪≫ TauCeti.Stack.twoFiberProduct.iso a b ≪≫ whiskerLeftIso g ei.symm)
      let v := TauCeti.Stack.twoFiberProduct.lift Q Q p t
        (whiskerLeftIso p eq ≪≫ TauCeti.Stack.twoFiberProduct.iso c c ≪≫ whiskerLeftIso t eq.symm)
      Nonempty (R ≫ TauCeti.Stack.twoFiberProduct.fst Q Q ≅ TauCeti.Stack.twoFiberProduct.snd Q' I) ∧
      Nonempty ((x ≫ u) ≫ R ≅ sliceExtensionMap r ≫ (y ≫ v)) := by
  intro a b c x y
  obtain ⟨eq₀⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hjC hjB q
    (sliceExtensionMap q) (sliceMap_isCoherentSliceComparison q)
  obtain ⟨eq₁⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hjC' hjB' q'
    (sliceExtensionMap q') (sliceMap_isCoherentSliceComparison q')
  let eq : Q ≅ c := strongTransIsoOfSliceRestriction hjC (hQ ≪≫ eq₀.symm)
  let eq' : Q' ≅ a := strongTransIsoOfSliceRestriction hjC' (hQ' ≪≫ eq₁.symm)
  obtain ⟨ei⟩ := iso_of_isCoherentSliceComparison rfl rfl (Iso.refl i)
    (coherentSliceComparison_of_total i I hI hbase) (sliceMap_isCoherentSliceComparison i)
  obtain ⟨R₀, ⟨e₀⟩, ⟨h₀⟩⟩ := forgettingSliceTransport q i q' hB hC hB' hC'
    sB sC sB' sC' hX hY sX sY r e
  obtain ⟨R, hR, ⟨h⟩⟩ := forgettingChangeProjection eq ei eq' R₀ e₀
  refine ⟨eq, ei, eq', R, ?_⟩
  intro f g p t u v
  exact ⟨hR, ⟨(α_ x u R) ≪≫ whiskerLeftIso x h ≪≫ (α_ x R₀ v).symm ≪≫
    whiskerRightIso h₀ v ≪≫ (α_ (sliceExtensionMap r) y v)⟩⟩

end HodgeAtoms.Stack
