module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RelationsKernel
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.LocallyFreeSite
import StacksFrontier.AlgebraicGeometry.Spaces.ChartIdealPowerFactorIso

public section

open CategoryTheory Opposite
open Stacks.SheafOfModules (res freeToOver coordsOver coordsOver_bijective
  app_freeToOver_eq_sum_smul_coordsOver isIso_of_bijective_val_app)

namespace HodgeAtoms.Stack

universe u v w

/-- Section bases on the slices of a cover give finite local frames even
when their sizes vary between members of the cover. -/
theorem finiteLocalFrames_of_sectionBases
    {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (M : SheafOfModules.{u} R) {I : Type v} (X : I → C) (hX : J.CoversTop X)
    (h : ∀ i, ∃ (n : ℕ) (s : Fin n → M.val.obj (op (X i))),
      ∀ (V : C) (f : V ⟶ X i), Function.Bijective
        (fun a : Fin n → R.obj.obj (op V) => ∑ j, a j • res M f (s j))) :
    ∃ q : M.LocalGeneratorsData.{v}, q.IsLocallyFreeData ∧ q.IsFiniteType := by
  classical
  choose n s hs using h
  suffices hM : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M by
    obtain ⟨data⟩ := hM
    exact data
  apply Stacks.Modules.isFiniteLocallyFree_of_free_iso_family
    (M := M) (A := fun i => ULift.{u} (Fin (n i))) (fun i => inferInstance) X hX
  intro i
  let t : ULift.{u} (Fin (n i)) → M.val.obj (op (X i)) := fun a => s i a.down
  have hi : IsIso (freeToOver M t) := by
    apply isIso_of_bijective_val_app
    rintro ⟨V⟩
    let e := Equiv.arrowCongr (Equiv.ulift : ULift.{u} (Fin (n i)) ≃ Fin (n i))
      (Equiv.refl (R.obj.obj (op V.left)))
    have hb := ((hs i V.left V.hom).comp e.bijective).comp
      (coordsOver_bijective (R := R) (ι := ULift.{u} (Fin (n i))) V)
    have he : (fun x => (freeToOver M t).val.app (op V) x) =
        ((fun a : Fin (n i) → R.obj.obj (op V.left) =>
          ∑ j, a j • res M V.hom (s i j)) ∘ e) ∘
          coordsOver (R := R) (ι := ULift.{u} (Fin (n i))) V := by
      funext x
      rw [app_freeToOver_eq_sum_smul_coordsOver]
      dsimp only [Function.comp_apply]
      exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)
    exact (congrArg Function.Bijective he).mpr hb
  exact asIso (freeToOver M t)

end HodgeAtoms.Stack
