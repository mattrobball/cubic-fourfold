module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- A `G`-action on `Y` restricts to any open subscheme `U` that is invariant in the
sense that the action preimage of `U` contains the projection preimage of `U`: the
restricted action is equivariant for the open inclusion. -/
theorem modObjRestrict_invariantOpen {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (Y : Over S) [ModObj G Y] (U : Y.left.Opens)
    (hU : (snd G Y).left ⁻¹ᵁ U ≤ (ModObj.smul (M := G) (X := Y)).left ⁻¹ᵁ U) :
    ∃ (act' : ModObj G (Over.mk (U.ι ≫ Y.hom)))
      (iY : Over.mk (U.ι ≫ Y.hom) ⟶ Y),
      iY.left = U.ι ∧
      (letI := act'; IsModHom G iY) ∧
      act'.smul ≫ iY = (G ◁ iY) ≫ ModObj.smul (M := G) (X := Y) := by
  classical
  let Y' : Over S := Over.mk (U.ι ≫ Y.hom)
  let iY : Y' ⟶ Y := Over.homMk U.ι rfl
  haveI : Mono iY := Over.mono_of_mono_left iY
  have hrange : Set.range ⇑((G ◁ iY).left ≫ (ModObj.smul (M := G) (X := Y)).left) ⊆
      Set.range ⇑U.ι := by
    intro z hz
    obtain ⟨t, rfl⟩ := hz
    have hsnd : (snd G Y).left ((G ◁ iY).left t) =
        iY.left ((snd G Y').left t) := by
      have h := congrFun (congrArg (fun φ : (G ⊗ Y').left ⟶ Y.left => ⇑φ)
        (congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd G iY))) t
      exact h
    have htU : (snd G Y).left ((G ◁ iY).left t) ∈ U := by
      rw [hsnd]
      show ((snd G Y').left t).val ∈ U
      exact ((snd G Y').left t).property
    have hmem : (ModObj.smul (M := G) (X := Y)).left ((G ◁ iY).left t) ∈ U :=
      hU htU
    refine ⟨⟨_, hmem⟩, ?_⟩
    simp [Scheme.Opens.ι_apply]
  let liftOver : G ⊗ Y' ⟶ Y' := Over.homMk
    (IsOpenImmersion.lift U.ι ((G ◁ iY).left ≫ (ModObj.smul (M := G) (X := Y)).left) hrange)
    (by
      show IsOpenImmersion.lift U.ι ((G ◁ iY).left ≫ (ModObj.smul (M := G) (X := Y)).left)
          hrange ≫ (U.ι ≫ Y.hom) = (G ⊗ Y').hom
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, (ModObj.smul (M := G) (X := Y)).w]
      exact (G ◁ iY).w)
  have hfac : liftOver ≫ iY = (G ◁ iY) ≫ ModObj.smul (M := G) (X := Y) := by
    ext1
    show IsOpenImmersion.lift U.ι ((G ◁ iY).left ≫ (ModObj.smul (M := G) (X := Y)).left)
        hrange ≫ U.ι = (G ◁ iY).left ≫ (ModObj.smul (M := G) (X := Y)).left
    exact IsOpenImmersion.lift_fac _ _ hrange
  let act' : ModObj G Y' := ClosedPointAction.openActionFromFactorization iY liftOver hfac
  refine ⟨act', iY, rfl, ?_, hfac⟩
  letI := act'
  exact ⟨hfac⟩

end HodgeAtoms
