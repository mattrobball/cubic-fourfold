module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Coarse transport for the common chart: if the two points of the `ν`-source
over a scheme `T` coming from the `N`-chart via `g` and from the `ν`-chart are
isomorphic, then the two coarse maps from `T` (via `α`, the coarse open of `N`
and `c`) and (via `β` and the coarse open of `ν`) agree as presheaf morphisms.
This is the transport step of
`flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key`. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key_transport"]
theorem flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key_transport
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack Y) (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X) (N : normalizationDatum X Z)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (c : (selectedCoarseDenseAffineOpen N.source N.sourceWhole).1 ⟶
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1)
    (hc : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
        (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.vcomp g.left).vcomp
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left)))
    (T : Scheme.{u}) (TN Tν : Scheme.{u}) (pN : T ⟶ TN) (pν : T ⟶ Tν)
    (iN : TN ⟶ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1)
    (iν : Tν ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
    (tS_N : StackInGroupoids.Hom (schemeStack TN) N.sourceWhole.W.toStack)
    (tSν : StackInGroupoids.Hom (schemeStack Tν) ν.sourceWhole.W.toStack)
    (hm4N : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS_N.vcomp (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map iN ≫
          (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1))))
    (hm4ν : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tSν.vcomp (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map iν ≫
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1))))
    (hiso : Nonempty
      ((((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pN))).vcomp tS_N).vcomp ((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.vcomp g.left)).app (.mk (Opposite.op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩ ≅ (((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pν))).vcomp tSν)).app (.mk (Opposite.op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :
      yoneda.map (pN ≫ iN) ≫ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ c.left.hom =
        yoneda.map (pν ≫ iν) ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 := by
  classical
  obtain ⟨hcΓ⟩ := hc
  obtain ⟨hm4NΓ⟩ := hm4N
  obtain ⟨hm4νΓ⟩ := hm4ν
  obtain ⟨e⟩ := hiso
  have ptEqOfHom : ∀ {P : Scheme.{u}ᵒᵖ ⥤ Type u} {T : Scheme.{u}}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj
        (.mk (Opposite.op T))}, (x ⟶ y) → pt P x = pt P y :=
    fun h => CategoryTheory.Discrete.eq_of_hom h
  have hptiso := ptEqOfHom
    (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left).app
      (.mk (Opposite.op T)) |>.toFunctor.mapIso e).hom
  have hR := ptEqOfHom ((hm4νΓ.app (.mk (Opposite.op T))).toNatTrans.app ⟨⟨pν⟩⟩)
  have hN := ptEqOfHom ((hm4NΓ.app (.mk (Opposite.op T))).toNatTrans.app ⟨⟨pN⟩⟩)
  have hC := ptEqOfHom ((hcΓ.app (.mk (Opposite.op T))).toNatTrans.app
    ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pN)).vcomp tS_N).app
      (.mk (Opposite.op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩))
  apply CategoryTheory.yonedaEquiv.injective
  rw [CategoryTheory.yonedaEquiv_apply, CategoryTheory.yonedaEquiv_apply]
  have hLapp : (yoneda.map (pN ≫ iN) ≫ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ c.left.hom).app (Opposite.op T) (𝟙 T) =
      c.left.hom.app (Opposite.op T) ((selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1.app (Opposite.op T) (pN ≫ iN)) := by
    simp
  have hRapp : (yoneda.map (pν ≫ iν) ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).app (Opposite.op T) (𝟙 T) =
      (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app (Opposite.op T) (pν ≫ iν) := by
    simp
  rw [hLapp, hRapp]
  calc c.left.hom.app (Opposite.op T) ((selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1.app (Opposite.op T) (pN ≫ iN))
      = c.left.hom.app (Opposite.op T)
          (pt _ (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map iN ≫ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1)).app (.mk (Opposite.op T))).toFunctor.obj ⟨⟨pN⟩⟩)) := rfl
    _ = pt _ (((((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pN))).vcomp tS_N).vcomp ((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.vcomp g.left)).vcomp (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left).app (.mk (Opposite.op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
        exact (congrArg (c.left.hom.app (Opposite.op T)) hN.symm).trans hC
    _ = pt _ (((((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pν))).vcomp tSν)).vcomp (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left).app (.mk (Opposite.op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := hptiso
    _ = (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app (Opposite.op T) (pν ≫ iν) :=
        hR.trans rfl

end HodgeAtoms.Stack
