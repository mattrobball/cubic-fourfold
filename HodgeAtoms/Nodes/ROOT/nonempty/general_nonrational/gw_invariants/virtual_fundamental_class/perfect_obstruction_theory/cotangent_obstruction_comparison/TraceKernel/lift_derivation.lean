module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_boundary
public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

open Stacks.AlgebraicGeometry (RingedSite RingedToposHom)
open Stacks.Deformation.ToposThickening.RingedToposExtensionProblem
open Stacks.Sheaves.ToposPushforward (inverseImageCommRingFunctor)
universe u v w z

open Stacks.Deformation

open Stacks.Sites.FreeAlgebra Stacks.Sites.Conormal
open Stacks.Deformation.AlgebraExtension
open Stacks.SheafOfModules (presentation presentationConormalSequence)

set_option backward.isDefEq.respectTransparency false
/-- The differential of a polynomial lift with values in the pushout
depends only on its value in the extension. On the square-zero ideal it
is the inclusion of the coefficient module. -/
theorem traceKernel_lift_derivation
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J CommRingCat.{u}] [J.WEqualsLocallyBijective CommRingCat.{u}]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} {a : A ⟶ B}
    {G : SheafOfModules.{u} (ringCatSheaf B)} (E : AlgebraExtension a G) :
    let Z := underlyingPresheaf J E.extension
    let α := Functor.whiskerRight E.reduction.hom (forget CommRingCat.{u})
    let _ : Presheaf.IsLocallySurjective J α :=
      (Presheaf.isLocallySurjective_iff_whisker_forget J _).mp E.locallySurjective
    let _ := Stacks.SheafOfModules.isLocallySurjective_presentation_of_isLocallySurjective J A B a Z α
    let T := presentationConormalSequence.{u,u,u,u} J A B a Z α
    let β : GeneratorLift α E := ⟨𝟙 _, Category.id_comp _⟩
    ∀ {X : SheafOfModules.{u} (ringCatSheaf B)}
      (i : G ⟶ X) (b : T.X₂ ⟶ X), T.f ≫ b = β.conormalHom ≫ i →
    let d := fun (U : Cᵒᵖ) (y : (freeAlgebraSheaf J A Z).obj.obj U) =>
      b.val.app U (GeneratorLift.dTensor (a := a) (α := α) U y)
    ∃ D : ∀ U : Cᵒᵖ, E.extension.obj.obj U → X.val.obj U,
      (∀ U y, D U (β.hom.hom.app U y) = d U y) ∧
      (∀ U m, D U (E.incl (U := U) m) = i.val.app U m) := by
  intro Z α hα hZ T β X i b hb d
  let V := freeAlgebraSheafVariable J A Z
  have hv (U : Cᵒᵖ) (x : E.extension.obj.obj U) : β.hom.hom.app U (V.app U x) = x :=
    congrArg (fun t => t.app U x) β.variable_hom
  have hk (U : Cᵒᵖ) (y : (freeAlgebraSheaf J A Z).obj.obj U) (m : G.val.obj U)
      (h : β.hom.hom.app U y = E.incl (U := U) m) : d U y = i.val.app U m := by
    have hy : (presentation J A B a Z α).hom.app U y = 0 := by
      rw [← β.hom_reduction]
      exact (congrArg (E.reduction.hom.app U) h).trans (E.reduction_incl m)
    let g : kernelIdeal (presentation J A B a Z α).hom U := ⟨y, hy⟩
    have he := congrArg (fun t => t.val.app U (GeneratorLift.relClass U g)) hb
    change b.val.app U (T.f.val.app U _) = i.val.app U (β.conormalHom.val.app U _) at he
    have hr : β.restriction U g = m :=
      E.incl_injective ((β.incl_restriction U g).trans h)
    exact (congrArg (b.val.app U) (GeneratorLift.f_relClass U g).symm).trans
      (he.trans (congrArg (i.val.app U) ((β.conormalHom_relClass U g).trans hr)))
  refine ⟨fun U x => d U (V.app U x), ?_, fun U m => hk U _ m (hv U _)⟩
  intro U y
  let z := V.app U (β.hom.hom.app U y)
  have he : d U (z - y) = i.val.app U 0 := hk U _ 0 (by
    rw [map_sub, show β.hom.hom.app U z = β.hom.hom.app U y from hv U _, sub_self, E.incl_zero])
  have hd : d U (z - y) + d U y = d U z := by
    dsimp only [d, GeneratorLift.dTensor]
    rw [← map_add, ← tensorDifferential_add, sub_add_cancel]
  rw [he, map_zero, zero_add] at hd
  exact hd.symm

end HodgeAtoms.Stack
