module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change_slice_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
/-- The slice structure map of an object mapping into a slice inclusion is the base map. -/
theorem stableMapTransfer_sliceToBase_point
    {S : Scheme.{0}}
    {Cs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iC : Cs ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Cs)}
    (hiC : IsSliceInclusion.{1, 0, 0, 1} Cs iC)
    (T : Over S) (a : (sliceExtension Cs).obj ⟨op T.left⟩) (y : Cs.obj ⟨op T⟩)
    (e : a ⟶ (iC.app ⟨op T⟩).toFunctor.obj y) :
    ((sliceToBase Cs).app ⟨op T.left⟩).toFunctor.obj a =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op T.left⟩ from ⟨⟨T.hom⟩⟩) := by
  have h1 := Discrete.eq_of_hom (((sliceToBase Cs).app ⟨op T.left⟩).toFunctor.map e)
  have h2 := congrArg (fun F => ((sliceToBase Cs).app ⟨op T.left⟩).toFunctor.obj (F.obj y))
    (hiC.choose T)
  exact (ULift.ext (Discrete.ext h1)).trans h2

/-- The base map of the second projection at a comparison object is the structure map of the
test scheme, up to heterogeneous equalities of the source map and comparison equivalence. -/
theorem stableMapTransfer_base_point
    {S : Scheme.{0}}
    {C₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₁ P₂ B' : SchPseudofunctor.{0}}
    (hP : P₁ = P₂) (p : P₁ ⟶ B')
    (q : sliceExtension C₀ ⟶ B')
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀))
    (eAbs : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (p₂ : P₂ ⟶ B')
    (e₂ : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p₂ q).comp catULift.{1})
    (hp : HEq p₂ p) (he : HEq e₂ eAbs)
    (iC : C₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension C₀))
    (π₀ : U₀ ⟶ C₀.comp catULift.{1})
    (hiC : IsSliceInclusion.{1, 0, 0, 1} C₀ iC)
    (ep : ∀ T, (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
      (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))).app T ≅
        (π₀ ≫ liftStrongTrans.{1} iC).app T)
    (T : Over S) (x : U₀.obj ⟨op T⟩) :
    ((((sliceToBase C₀).app ⟨op T.left⟩).toFunctor.obj
      (((TauCeti.Stack.twoFiberProduct.snd p₂ q).app ⟨op T.left⟩).toFunctor.obj
        ((e₂.app ⟨op T.left⟩).toFunctor.obj
          ((iU.app ⟨op T⟩).toFunctor.obj x))))).down.as =
      T.hom := by
  cases hP
  cases eq_of_heq hp
  cases eq_of_heq he
  let a : (sliceExtension C₀).obj ⟨op T.left⟩ :=
    ((TauCeti.Stack.twoFiberProduct.snd p q).app ⟨op T.left⟩).toFunctor.obj
      ((eAbs.app ⟨op T.left⟩).toFunctor.obj ((iU.app ⟨op T⟩).toFunctor.obj x))
  let y : C₀.obj ⟨op T⟩ := (π₀.app ⟨op T⟩).toFunctor.obj x
  let e : a ⟶ (iC.app ⟨op T⟩).toFunctor.obj y :=
    ((ep ⟨op T⟩).hom.toNatTrans.app x).down
  have h := stableMapTransfer_sliceToBase_point hiC T a y e
  exact congrArg (fun z => z.down.as) h

end HodgeAtoms.Stack
