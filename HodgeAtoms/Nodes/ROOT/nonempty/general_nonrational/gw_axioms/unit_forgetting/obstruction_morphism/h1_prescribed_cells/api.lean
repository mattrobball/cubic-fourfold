module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_chosen_cells.api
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

set_option backward.isDefEq.respectTransparency false in
/-- Descend the contraction with prescribed changes of all three presentations.
The projection modification can be chosen with the specified restriction. -/
theorem forgettingPrescribedCells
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
    (Q : sliceExtension C ⟶ sliceExtension B) (I : sliceExtension C ⟶ sliceExtension B')
    (Q' : sliceExtension C' ⟶ sliceExtension B')
    (eq : Q ≅ sliceExtensionMap q) (ei : I ≅ sliceExtensionMap i)
    (eq' : Q' ≅ sliceExtensionMap q')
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
    ∃ (R : TauCeti.Stack.twoFiberProduct Q' I ⟶ TauCeti.Stack.twoFiberProduct Q Q),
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
  obtain ⟨R₀, ⟨e₀⟩, ⟨h₀⟩⟩ := forgettingSliceTransport q i q' hB hC hB' hC'
    sB sC sB' sC' hX hY sX sY r e
  obtain ⟨R, _, ⟨h₁⟩⟩ := forgettingChangeProjection eq ei eq' R₀ e₀
  refine ⟨R, ?_⟩
  intro f g p t u v z w l m
  let h : z ≫ R ≅ w := (α_ x u R) ≪≫ whiskerLeftIso x h₁ ≪≫ (α_ x R₀ v).symm ≪≫
    whiskerRightIso h₀ v ≪≫ (α_ (sliceExtensionMap r) y v)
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
