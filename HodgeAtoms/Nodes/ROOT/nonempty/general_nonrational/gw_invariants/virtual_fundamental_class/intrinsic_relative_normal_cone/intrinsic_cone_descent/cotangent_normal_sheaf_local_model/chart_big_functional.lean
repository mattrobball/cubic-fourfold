module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Big.Unit
import TauCeti.AlgebraicGeometry.Sites.Big.FullyFaithful
import Mathlib.CategoryTheory.HomCongr

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Linear functionals after base change are exactly big-site linear maps to the
unit. On every further test this correspondence is pullback of the functional. -/
@[blueprint "HodgeAtoms.Stack.chartBigFunctional"]
theorem chartBigFunctional {U V : Scheme.{0}} (g : V ⟶ U) (N : U.Modules) :
    ∃ e : ((Scheme.Modules.pullback g).obj N ⟶ 𝟙_ V.Modules) ≃
        ((PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback g).hom).obj
          N.bigPresheaf ⟶ (SheafOfModules.unit (Scheme.bigRingCatSheaf V)).val),
      ∀ (ℓ : (Scheme.Modules.pullback g).obj N ⟶ 𝟙_ V.Modules) (W : Over V)
          (s : Γ((Scheme.Modules.pullback (W.hom ≫ g)).obj N, ⊤)),
        (e ℓ).app (op W) s =
          ((Scheme.Modules.pullbackComp W.hom g).inv.app N ≫
            (Scheme.Modules.pullback W.hom).map ℓ ≫
            (Scheme.Modules.pullbackObjUnitIso W.hom).hom).app ⊤ s := by
  let u := (SheafOfModules.forget (Scheme.bigRingCatSheaf V)).mapIso (Scheme.bigSheafUnitIso V)
  refine ⟨(Scheme.bigPresheafFunctorFullyFaithful V).homEquiv.trans
    (Iso.homCongr (Scheme.Modules.bigPresheafPullbackIso g N).symm u), ?_⟩
  intro ℓ W s
  change (Scheme.bigSheafUnitIso V).hom.val.app (op W)
    (((Scheme.bigPresheafFunctor V).map ℓ).app (op W)
      ((Scheme.Modules.bigPresheafPullbackIso g N).hom.app (op W) s)) = _
  rw [Scheme.bigSheafUnitIso_hom_val_app_apply, Scheme.bigPresheafFunctor_map_app_apply,
    Scheme.Modules.bigPresheafPullbackIso_hom_app_apply]
  rfl

end HodgeAtoms.Stack
