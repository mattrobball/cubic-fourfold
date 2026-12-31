module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.overMapLocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapFiberFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

universe u v w w' x x'

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor


/-! ### Total-category and slice-extension base change along `r : W ⟶ T` -/











/-- Lift any morphism in the target strict fibre between images of objects over the same
`V ⟶ W` back to the pulled-back strict fibre. -/
def sliceOverMapLiftHom {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) (V : C)
    {a b : letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
      (totalProj (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'})).Fiber V}
    (hg : SliceExtension.g a = SliceExtension.g b)
    (ψ : (sliceOverMapFiberFunctor r F hLoc V).obj a ⟶
      (sliceOverMapFiberFunctor r F hLoc V).obj b) :
    a ⟶ b := by
  letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
  let a₀ := a
  let b₀ := b
  rcases a with ⟨⟨⟨A₀, rA, fA⟩, xA⟩, hA⟩
  rcases b with ⟨⟨⟨B₀, rB, fB⟩, xB⟩, hB⟩
  change A₀ = V at hA
  change B₀ = V at hB
  subst hA
  subst hB
  rcases ψ with ⟨⟨bψ, fψ⟩, hψ⟩
  have hfg : fA = fB := hg
  have hleft : bψ.left = 𝟙 B₀ := by
    let φ : ((sliceOverMapFiberFunctor r F hLoc B₀).obj a₀).1 ⟶
        ((sliceOverMapFiberFunctor r F hLoc B₀).obj b₀).1 := ⟨bψ, fψ⟩
    letI : (totalProj (Pseudofunctor.shrinkHoms F :
        LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'})).IsHomLift (𝟙 B₀) φ := hψ
    have h1 := IsHomLift.fac' (totalProj (Pseudofunctor.shrinkHoms F :
        LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'})) (𝟙 B₀) φ
    change bψ.left = eqToHom rfl ≫ 𝟙 B₀ ≫ eqToHom rfl at h1
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h1
  let baseW : (⟨B₀, rA, fA⟩ : Over W) ⟶ ⟨B₀, rB, fB⟩ :=
    Over.homMk bψ.left (by rw [hleft, Category.id_comp]; exact hfg.symm)
  have hMapBase : (Over.map r).map baseW = bψ := by
    apply Over.OverMorphism.ext
    rfl
  let fibW : xA ⟶
      ((Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'}).map baseW.op.toLoc).toFunctor.obj xB :=
    fψ ≫ eqToHom (congrArg
      (fun u : (Over.map r).obj ⟨B₀, rA, fA⟩ ⟶ (Over.map r).obj ⟨B₀, rB, fB⟩ =>
        ((Pseudofunctor.shrinkHoms F :
          LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}).map u.op.toLoc).toFunctor.obj xB)
      hMapBase.symm)
  let mor : (⟨⟨B₀, rA, fA⟩, xA⟩ : (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'}).CoGrothendieck) ⟶ ⟨⟨B₀, rB, fB⟩, xB⟩ :=
    ⟨baseW, fibW⟩
  refine ⟨mor, ?_⟩
  have hMap : (totalProj (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
      LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'})).map mor = 𝟙 B₀ := hleft
  rw [← hMap]
  exact Functor.IsHomLift.map mor










section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
