module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- One typed argument for the two parallel chart-scheme equalities in
`flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key`: if the
pullbacks of rational functions along two routes from a scheme `M` to an
affine scheme `E` agree as ring homomorphisms between the local rings at
the generic points (from the local ring at the generic point of `E` to the
local ring at the generic point of `M`; these generic stalks are fields
only under integrality), then for every dominant map from a field spectrum
to `M` the two composite scheme maps agree. This is uniqueness of the
generic-stalk pullback along dominant morphisms, applied once over
abstract chart schemes. -/
@[blueprint "coarse_key_function_field_comp_eq"]
theorem coarseKey_comp_eq_of_functionFieldMap_comp_eq (Ω : Scheme.{u}) [AlgebraicGeometry.IsIntegral Ω]
    {M TN' U0' E : Scheme.{u}} [IsAffine E]
    [IrreducibleSpace M] [IrreducibleSpace TN'] [IrreducibleSpace U0']
    [IrreducibleSpace E]
    (ηm : Spec (CommRingCat.of Ω.functionField) ⟶ M) [IsDominant ηm]
    (p : M ⟶ TN') [IsDominant p] (q : M ⟶ U0') [IsDominant q]
    (f : TN' ⟶ E) [IsDominant f] (e : U0' ⟶ E) [IsDominant e]
    (hE : (AlgebraicGeometry.Scheme.Hom.functionFieldMap p).hom.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap q).hom.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap e).hom) :
    (ηm ≫ p) ≫ f = (ηm ≫ q) ≫ e := by
  have hffhom : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        ((ηm ≫ p) ≫ f)).hom =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        ((ηm ≫ q) ≫ e)).hom := by
    have e1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          ((ηm ≫ p) ≫ f)).hom =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap ηm).hom.comp
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap p).hom.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom) := by
      have h1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
            ((ηm ≫ p) ≫ f)).hom =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ηm ≫ p)).hom.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom :=
        congrArg CommRingCat.Hom.hom
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp (ηm ≫ p) f)
      have h2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ηm ≫ p)).hom =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap ηm).hom.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap p).hom :=
        congrArg CommRingCat.Hom.hom
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp ηm p)
      rw [h1, h2, RingHom.comp_assoc]
    have e2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          ((ηm ≫ q) ≫ e)).hom =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap ηm).hom.comp
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap q).hom.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap e).hom) := by
      have h1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
            ((ηm ≫ q) ≫ e)).hom =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ηm ≫ q)).hom.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap e).hom :=
        congrArg CommRingCat.Hom.hom
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp (ηm ≫ q) e)
      have h2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ηm ≫ q)).hom =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap ηm).hom.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap q).hom :=
        congrArg CommRingCat.Hom.hom
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp ηm q)
      rw [h1, h2, RingHom.comp_assoc]
    rw [e1, e2, hE]
  have hff : AlgebraicGeometry.Scheme.Hom.functionFieldMap ((ηm ≫ p) ≫ f) =
      AlgebraicGeometry.Scheme.Hom.functionFieldMap ((ηm ≫ q) ≫ e) := by
    ext x
    exact DFunLike.congr_fun hffhom x
  have h1 := (AlgebraicGeometry.Scheme.Hom.eq_functionFieldMap_iff ((ηm ≫ p) ≫ f)
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap ((ηm ≫ q) ≫ e))).mp hff.symm
  have h2 := (AlgebraicGeometry.Scheme.Hom.eq_functionFieldMap_iff ((ηm ≫ q) ≫ e)
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap ((ηm ≫ q) ≫ e))).mp rfl
  exact AlgebraicGeometry.ext_of_isDominant _ (h1.symm.trans h2)

end HodgeAtoms.Stack
