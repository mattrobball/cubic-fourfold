module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.def.SchemeModuleStalkFlatOfFlat
import HodgeAtoms.Nodes.def.SchemeModuleFlatOfStalkFlat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
import Mathlib.RingTheory.Flat.Stability

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- Pullback of a flat module sheaf along a scheme morphism is flat. -/
@[blueprint "scheme_module_pullback_flat_terms"]
theorem schemeModulePullbackFlatTerms {X Y : Scheme.{u}} (f : X ⟶ Y) :
    letI : MonoidalPreadditive Y.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    letI : MonoidalPreadditive X.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    ∀ (M : Y.Modules), _root_.Flat.{u} Y.sheaf M →
      _root_.Flat.{u} X.sheaf ((pullback f).obj M) := by
  intro M hM
  let _ : MonoidalPreadditive Y.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  let _ : MonoidalPreadditive X.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  change exactFunctor X.Modules X.Modules (tensorLeft ((pullback f).obj M))
  -- Left tensor preserves finite colimits for every module sheaf.
  have hColim : PreservesFiniteColimits (tensorLeft ((pullback f).obj M)) := by
    infer_instance
  -- Stalks of the pullback are base changes of flat stalks, hence flat, hence the
  -- pullback sheaf is flat.
  have hPull : _root_.Flat.{u} X.sheaf ((pullback f).obj M) :=
    schemeModuleFlatOfStalkFlat ((pullback f).obj M) fun x => by
      set_option backward.isDefEq.respectTransparency false in
      let _ : Module.Flat (↑(TopCat.Presheaf.stalk Y.sheaf.obj (f.base x)))
          (↑(TopCat.Presheaf.stalk M.val.presheaf (f.base x))) :=
        schemeModuleStalkFlatOfFlat M hM (f.base x)
      set_option backward.isDefEq.respectTransparency false in
      let _ : Algebra (↑(TopCat.Presheaf.stalk Y.sheaf.obj (f.base x)))
          (↑(TopCat.Presheaf.stalk X.sheaf.obj x)) :=
        TauCeti.SheafOfModules.stalkAlgebra f.toRingCatSheafHom x
      set_option backward.isDefEq.respectTransparency false in
      let _ : (_root_.SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
        (pullbackPushforwardAdjunction f).isRightAdjoint
      set_option backward.isDefEq.respectTransparency false in
      exact Module.Flat.of_linearEquiv
        (TauCeti.SheafOfModules.pullbackStalkEquiv f.toRingCatSheafHom M x).symm
  have hLim : PreservesFiniteLimits (tensorLeft ((pullback f).obj M)) := by
    have hFlat : exactFunctor X.Modules X.Modules (tensorLeft ((pullback f).obj M)) := by
      change _root_.Flat.{u} X.sheaf ((pullback f).obj M)
      exact hPull
    exact ((exactFunctor_iff _).1 hFlat).1
  exact (exactFunctor_iff (C := X.Modules) (D := X.Modules)
    (tensorLeft ((pullback f).obj M))).2 ⟨hLim, hColim⟩

end AlgebraicGeometry.Scheme.Modules
