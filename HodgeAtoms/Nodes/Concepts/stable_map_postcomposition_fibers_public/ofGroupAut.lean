module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.TargetPresheafAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
public import Mathlib.CategoryTheory.Center.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}






end TargetPresheafAction

/-- An abstract group acting on `Y` over `S` by automorphisms induces a constant
`TargetPresheafAction`. -/
def TargetPresheafAction.ofGroupAut {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {G : Type r} [Group G] (σ : G →* Aut Y)
    (hσ : ∀ g : G, (σ g).asIso.hom ≫ sY = sY) :
    TargetPresheafAction sY ((Functor.const (Over S)ᵒᵖ).obj (GrpCat.of G)) := by
  let actionOverS : Action (Over S) G :=
    { V := Over.mk sY
      ρ :=
        { toFun := fun g => ⟨Over.homMk (σ g).asIso.hom (hσ g)⟩
          map_one' := by
            apply End.ext
            apply Over.OverMorphism.ext
            simp
          map_mul' := by
            intro g₁ g₂
            apply End.ext
            apply Over.OverMorphism.ext
            simp [map_mul] } }
  let action (U : Over S) : {A : Action (Over U.left) G //
      A.V = Over.mk (pullback.snd sY U.hom)} :=
    ⟨((Over.pullback U.hom).mapAction G).obj actionOverS, rfl⟩
  have hrepr (U : Over S) (g : G) :
      Over.Hom.left ((action U).val.ρ g).asHom =
        pullback.map sY U.hom sY U.hom (σ g).asIso.hom (𝟙 U.left) (𝟙 S)
          (by simp [hσ g]) (by simp) := by
    rfl
  have hreprAut (U : Over S) (g : G) :
      Over.Hom.left (actionAutOn (action U).val (action U).property g).asIso.hom =
        Over.Hom.left ((action U).val.ρ g).asHom := by
    cases (action U).property
    dsimp [actionAutOn]
    rw [Action.ρAut_apply_asIso_hom]
  refine ⟨action, ?_⟩
  intro U' U a g
  simp only [hreprAut, hrepr, Functor.const_obj_map]
  ext <;> simp [pullback.map_comp]


section ActionConstructions































end ActionConstructions

end HodgeAtoms
