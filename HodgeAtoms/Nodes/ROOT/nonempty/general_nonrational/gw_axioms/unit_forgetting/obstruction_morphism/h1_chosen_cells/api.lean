module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.coherent_slice_comparison_of_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_slice_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_change_projection

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_chosen_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A specified projection comparison descends along a bicategorical equivalence. -/
theorem forgettingWhiskerProjection {D : Type*} [Bicategory D] {A B C : D}
    (e : Bicategory.Equivalence A B) (p q : B ⟶ C) (h : e.hom ≫ p ≅ e.hom ≫ q) :
    ∃ π : p ≅ q, e.hom ◁ π.hom = h.hom := by
  have : IsIso (e.adj.precomp C).counit := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro f
    rw [Bicategory.Adjunction.precomp_counit_app]
    change IsIso ((α_ e.inv e.hom f).inv ≫ e.counit.hom ▷ f ≫ (λ_ f).hom)
    infer_instance
  let ff := (e.adj.precomp C).fullyFaithfulROfIsIsoCounit
  exact ⟨ff.preimageIso (X := p) (Y := q) h, ff.map_preimage (X := p) (Y := q) h.hom⟩

set_option backward.isDefEq.respectTransparency false in
/-- Lift the slice contraction to the chosen presentations of the two universal
curves. The comparison uses the specified inclusions and insertion over the base. -/
theorem forgettingChosenCells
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
      let z := x ≫ u
      let w := sliceExtensionMap r ≫ (y ≫ v)
      let l := TauCeti.Stack.twoFiberProduct.fst Q Q
      let m := TauCeti.Stack.twoFiberProduct.snd Q' I
      ∃ h : z ≫ R ≅ w, ∀ H : w ≫ l ≅ z ≫ m,
        ∃ π : R ≫ l ≅ m, z ◁ π.hom = (α_ z R l).inv ≫ h.hom ▷ l ≫ H.hom := by
  intro a b c x y
  obtain ⟨eq, ei, eq', R, _, ⟨h⟩⟩ := forgettingChosenContraction q i q' hB hC hB' hC'
    sB sC sB' sC' hX hY sX sY hjB hjC hjB' hjC' Q I Q' hQ hQ' hI hbase r e
  refine ⟨eq, ei, eq', R, ?_⟩
  intro f g p t u v z w l m
  refine ⟨h, ?_⟩
  intro H
  let X := sliceExtensionMap_twoFiberProduct_isTwoCartesian q' i hC' hC hB' sC' sC sB' hX sX
  let hx : ∀ T, (x.app T).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    have h := X.isEquivalence T
    have hc : Pseudofunctor.StrongTrans.isoApp X.comm ⟨T⟩ =
        ⟨X.comm.hom.as.app ⟨T⟩, X.comm.inv.as.app ⟨T⟩,
          congrArg (fun m => m.as.app ⟨T⟩) X.comm.hom_inv_id,
          congrArg (fun m => m.as.app ⟨T⟩) X.comm.inv_hom_id⟩ :=
      Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom X.comm ⟨T⟩)
    rw [hc] at h
    exact h
  let hu : ∀ T, (u.app T).toFunctor.IsEquivalence :=
    twoFiberProduct_lift_app_isEquivalence_of_iso eq' ei
  let hz : ∀ T, (z.app T).toFunctor.IsEquivalence := fun T => by
    change ((x.app T).toFunctor ⋙ (u.app T).toFunctor).IsEquivalence
    infer_instance
  exact forgettingWhiskerProjection (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence z)
    (R ≫ l) m ((α_ z R l).symm ≪≫ whiskerRightIso h l ≪≫ H)

end HodgeAtoms.Stack
