module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import StacksFrontier.CategoryTheory.Sites.Cohomology.CompactObjects.ExtensionByZeroUnitAtTerminal

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- A map out of the structure sheaf is determined by the image of `1` on the whole space. -/
theorem unitHom_ext_one {Y : Scheme.{u}} {N : Y.Modules} (f g : 𝟙_ Y.Modules ⟶ N)
    (h : f.val.app (op ⊤) (1 : Γ(Y, ⊤)) = g.val.app (op ⊤) (1 : Γ(Y, ⊤))) : f = g :=
  (Stacks.Sites.ExtensionByZero.unitHomEquivOfTerminal (Opens.grothendieckTopology Y) Y.ringCatSheaf ⊤
    Limits.isTerminalTop N).injective h

/-- An endomorphism of the structure sheaf followed by a map multiplies the image of `1`. -/
theorem unitHom_comp_one {Y : Scheme.{u}} {N : Y.Modules} (d : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules)
    (f : 𝟙_ Y.Modules ⟶ N) :
    (d ≫ f).val.app (op ⊤) (1 : Γ(Y, ⊤)) =
      (show Γ(Y, ⊤) from d.val.app (op ⊤) (1 : Γ(Y, ⊤))) • f.val.app (op ⊤) (1 : Γ(Y, ⊤)) := by
  have h := (f.val.app (op ⊤)).hom.map_smul (show Γ(Y, ⊤) from d.val.app (op ⊤) (1 : Γ(Y, ⊤))) (1 : Γ(Y, ⊤))
  refine Eq.trans ?_ h
  exact congrArg (f.val.app (op ⊤)).hom (mul_one (show Γ(Y, ⊤) from d.val.app (op ⊤) (1 : Γ(Y, ⊤)))).symm

/-- The image of `1` under a sum of maps. -/
theorem unitHom_sum_one {Y : Scheme.{u}} {N : Y.Modules} {ι : Type*} (s : Finset ι)
    (f : ι → (𝟙_ Y.Modules ⟶ N)) :
    (∑ j ∈ s, f j).val.app (op ⊤) (1 : Γ(Y, ⊤)) = ∑ j ∈ s, (f j).val.app (op ⊤) (1 : Γ(Y, ⊤)) := by
  let F : (𝟙_ Y.Modules ⟶ N) →+ N.val.obj (op ⊤) :=
    { toFun := fun f => f.val.app (op ⊤) (1 : Γ(Y, ⊤))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum F f s

/-- The wedge of sections given by a square matrix of functions is the determinant times the wedge. -/
theorem exteriorPowerMk_sum_smul {Y : Scheme.{u}} (N : Y.Modules) (c : ℕ)
    (g : Matrix (Fin c) (Fin c) Γ(Y, ⊤)) (s₀ s : Fin c → N.val.obj (op ⊤))
    (h : ∀ j, s j = ∑ l, g j l • s₀ l) :
    SheafOfModules.exteriorPowerMk N (R := Y.sheaf) (op ⊤) s =
      g.det • SheafOfModules.exteriorPowerMk N (R := Y.sheaf) (op ⊤) s₀ := by
  obtain rfl : s = fun j => ∑ l, g j l • s₀ l := funext h
  let V := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) N.val (op ⊤)
  let P := (PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) c).obj N.val
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P
  let ω := (SheafOfModules.exteriorPowerIso (R := Y.sheaf) c N).inv
  have h1 : ModuleCat.exteriorPower.mk (M := V) (n := c) (fun j => ∑ l, g j l • s₀ l) =
      g.det • ModuleCat.exteriorPower.mk (M := V) (n := c) s₀ :=
    AlternatingMap.map_sum_smul (R := Γ(Y, ⊤)) (exteriorPower.ιMulti Γ(Y, ⊤) c (M := V)) g s₀
  have h2 := (η.app (op ⊤)).hom.map_smul g.det (ModuleCat.exteriorPower.mk (M := V) (n := c) s₀)
  have h3 := (ω.val.app (op ⊤)).hom.map_smul g.det
    ((η.app (op ⊤)).hom (ModuleCat.exteriorPower.mk (M := V) (n := c) s₀))
  refine (SheafOfModules.exteriorPowerMk_def (R := Y.sheaf) N (op ⊤) _).trans
    (Eq.trans ?_ (congrArg (g.det • ·) (SheafOfModules.exteriorPowerMk_def (R := Y.sheaf) N (op ⊤) s₀).symm))
  exact (congrArg (fun z => (ω.val.app (op ⊤)).hom ((η.app (op ⊤)).hom z)) h1).trans
    ((congrArg (ω.val.app (op ⊤)).hom h2).trans h3)

end HodgeAtoms
