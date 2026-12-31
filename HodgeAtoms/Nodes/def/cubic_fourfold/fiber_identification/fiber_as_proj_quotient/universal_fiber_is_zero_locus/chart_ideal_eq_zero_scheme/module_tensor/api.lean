module

public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor
import all HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite

universe u

namespace HodgeAtoms

/-- The section map of the module tensor sends a pair of sections to the image of their
pure tensor under the sheafification unit, followed by the inverse tensor identification. -/
theorem moduleTensor_apply (X : Scheme.{u}) (F G : X.Modules) (U : X.Opens)
    (s : Γ(F, U)) (t : Γ(G, U)) :
    («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
      X F G).2 U s t =
      Scheme.Modules.Hom.app (TauCeti.SheafOfModules.tensorProductIso X.sheaf F G).inv U
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ G.val)).app (op U))
          (TensorProduct.tmul Γ(X, U) s t)) := by
  have hobj : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (F.val ⊗ G.val) =
      TauCeti.SheafOfModules.tensorProduct X.sheaf F G := by
    have e := TauCeti.SheafOfModules.tensorProduct_val X.sheaf F G
    revert e
    generalize TauCeti.SheafOfModules.tensorProduct X.sheaf F G = T
    obtain ⟨_, _⟩ := T
    intro e
    cases e
    rfl
  have key : ∀ e : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        (F.val ⊗ G.val) = TauCeti.SheafOfModules.tensorProduct X.sheaf F G,
      Scheme.Modules.Hom.app (eqToHom e) U
          ((((PresheafOfModules.sheafificationAdjunction
              (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ G.val)).app (op U))
            (TensorProduct.tmul Γ(X, U) s t)) =
        Scheme.Modules.Hom.app (TauCeti.SheafOfModules.tensorProductIso X.sheaf F G).inv U
          ((((PresheafOfModules.sheafificationAdjunction
              (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ G.val)).app (op U))
            (TensorProduct.tmul Γ(X, U) s t)) := by
    intro e
    cases e
    rfl
  have h2 : («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
      X F G).2 U s t =
      Scheme.Modules.Hom.app (eqToHom hobj) U
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ G.val)).app (op U))
          (TensorProduct.tmul Γ(X, U) s t)) :=
    rfl
  exact h2.trans (key hobj)

/-- The project tensor object `module_tensor X F G` is isomorphic to Tau Ceti's monoidal
tensor product `F ⊗ G`, by an isomorphism sending the section map applied to sections
`x, y` to `x ⊗ y` under `tmulRight`. -/
theorem moduleTensor_tmulRight_iso (X : Scheme.{u}) (F G : X.Modules) :
    ∃ e : («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        X F G).1 ≅ F ⊗ G,
      ∀ (U : X.Opens) (x : Γ(F, U)) (y : Γ(G, U)),
        e.hom.app U
            ((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
              X F G).2 U x y) =
          Scheme.Modules.tmulRight F y x := by
  refine ⟨TauCeti.SheafOfModules.tensorProductIso X.sheaf F G ≪≫
      (F.tensorUnderlyingIso G).symm, fun U x y => ?_⟩
  rw [moduleTensor_apply]
  show Scheme.Modules.Hom.app (F.tensorUnderlyingIso G).inv U
      ((((PresheafOfModules.sheafificationAdjunction
          (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ G.val)).app (op U))
        (TensorProduct.tmul Γ(X, U) x y)) =
    Scheme.Modules.tmulRight F y x
  have hH := AlgebraicGeometry.Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight F y x
  trans Scheme.Modules.Hom.app (F.tensorUnderlyingIso G).inv U
      (Scheme.Modules.Hom.app (F.tensorUnderlyingIso G).hom U
        (Scheme.Modules.tmulRight F y x))
  · conv_rhs => rw [hH]
    rfl
  · rw [← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app (φ := (F.tensorUnderlyingIso G).hom)
        (ψ := (F.tensorUnderlyingIso G).inv)]
    exact congrArg (fun φ => Scheme.Modules.Hom.app φ U
      (Scheme.Modules.tmulRight F y x)) (Iso.hom_inv_id (F.tensorUnderlyingIso G))

end HodgeAtoms
