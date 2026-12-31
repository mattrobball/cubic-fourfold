module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_data
import TauCeti.CategoryTheory.Monoidal.Closed.Unit
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
variable {W : StackInGroupoids.{u}} {hW : IsDeligneMumford W}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule W}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW r Q)

open MonoidalCategory MonoidalClosed in
theorem verticalEvaluation_apply {T : Scheme.{u}} (V : FiniteLocallyFreeSheaf T)
    (s : Γ(V.obj, ⊤)) (θ : Γ(V.dual.obj, ⊤)) :
    (verticalEvaluation V s).app ⊤ θ =
      Scheme.Modules.Hom.app ((ρ_ V.obj).inv ≫
        MonoidalClosed.uncurry (A := V.obj) (X := 𝟙_ T.Modules)
          (Y := 𝟙_ T.Modules) ((Scheme.Modules.unitHomEquivTop V.dual.obj).symm θ)) ⊤ s := by
  have pairing {C : Type (u+1)} [Category.{u} C] [MonoidalCategory C] [MonoidalClosed C]
      {A : C} (a : 𝟙_ C ⟶ A) (t : 𝟙_ C ⟶ (ihom A).obj (𝟙_ C)) :
      t ≫ (pre a).app (𝟙_ C) ≫ (unitIsoSelf (X := 𝟙_ C)).hom =
        a ≫ (ρ_ A).inv ≫ MonoidalClosed.uncurry t := by
    rw [← Category.assoc, unitIsoSelf_hom, leftUnitor_inv_naturality_assoc,
      ← MonoidalClosed.uncurry_eq, uncurry_pre_app, unitors_inv_equal,
      rightUnitor_inv_naturality_assoc]
  have h := congrArg (Scheme.Modules.unitHomEquivTop (SheafOfModules.unit T.ringCatSheaf))
    (pairing (C := T.Modules) (A := V.obj) ((Scheme.Modules.unitHomEquivTop V.obj).symm s)
      ((Scheme.Modules.unitHomEquivTop V.dual.obj).symm θ))
  let q := (ρ_ V.obj).inv ≫ MonoidalClosed.uncurry (A := V.obj) (X := 𝟙_ T.Modules)
    (Y := 𝟙_ T.Modules) ((Scheme.Modules.unitHomEquivTop V.dual.obj).symm θ)
  have hθ := Scheme.Modules.unitHomEquivTop_comp V.dual.obj
    ((Scheme.Modules.unitHomEquivTop V.dual.obj).symm θ) (verticalEvaluation V s)
  have hs := Scheme.Modules.unitHomEquivTop_comp V.obj
    ((Scheme.Modules.unitHomEquivTop V.obj).symm s) q
  rw [Equiv.apply_symm_apply] at hθ hs
  exact hθ.symm.trans (h.trans hs)

end HodgeAtoms.Stack
