module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.lift_derivation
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
open PresheafOfModulesOfCommRing
/-- The differential in the conormal pushout is a derivation of the extension
over its base ring, inducing the coefficient inclusion on the kernel. -/
theorem traceKernel_extension_derivation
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
    let N := (SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map E.reduction)).obj X
    ∃ D : Derivation' N.val E.algebraMap.hom,
      (∀ U y, D.d (β.hom.hom.app U y) = d U y) ∧
      (∀ U m, D.d (E.incl (U := U) m) = i.val.app U m) := by
  intro Z α hα hZ T β X i b hb d N
  obtain ⟨D, hD, hI⟩ := traceKernel_lift_derivation E i b hb
  have sur (U : Cᵒᵖ) : Function.Surjective (β.hom.hom.app U) := fun x =>
    ⟨(freeAlgebraSheafVariable J A Z).app U x,
      congrArg (fun t => t.app U x) β.variable_hom⟩
  have hadd (U : Cᵒᵖ) (x y : E.extension.obj.obj U) : D U (x + y) = D U x + D U y := by
    obtain ⟨x, rfl⟩ := sur U x
    obtain ⟨y, rfl⟩ := sur U y
    rw [← map_add, hD, hD, hD]
    dsimp only [GeneratorLift.dTensor]
    rw [tensorDifferential_add, map_add]
  refine ⟨{ d := fun {U} => { toFun := D U, map_add' := hadd U, map_zero' := ?_ }
            d_mul := ?_, d_map := ?_, d_app := ?_ }, hD, hI⟩
  · have hh := hadd U 0 0
    rw [add_zero] at hh
    exact add_left_cancel ((add_zero _).trans hh).symm
  · intro U x y
    obtain ⟨x, rfl⟩ := sur U x
    obtain ⟨y, rfl⟩ := sur U y
    change D U (_ * _) = (E.reduction.hom.app U (β.hom.hom.app U x)) •
      D U (β.hom.hom.app U y) + (E.reduction.hom.app U (β.hom.hom.app U y)) •
      D U (β.hom.hom.app U x)
    have he (t) : E.reduction.hom.app U (β.hom.hom.app U t) =
        (presentation J A B a Z α).hom.app U t :=
      congrArg (fun k => k.hom.app U t) β.hom_reduction
    rw [← map_mul, he, he, hD, hD, hD]
    dsimp only [GeneratorLift.dTensor]
    erw [tensorDifferential_mul, map_add, map_smul, map_smul]
  · intro U W g x
    obtain ⟨x, rfl⟩ := sur U x
    change D W (E.extension.obj.map g (β.hom.hom.app U x)) =
      X.val.map g (D U (β.hom.hom.app U x))
    have he : E.extension.obj.map g (β.hom.hom.app U x) =
        β.hom.hom.app W ((freeAlgebraSheaf J A Z).obj.map g x) :=
      congrArg (fun k => k x) (β.hom.hom.naturality g).symm
    rw [he, hD, hD]
    dsimp only [GeneratorLift.dTensor]
    erw [tensorDifferential_map]
    exact congrArg (fun k => k (GeneratorLift.dTensor (a := a) (α := α) U x)) (b.val.naturality g)
  · intro U a₀
    have he : E.algebraMap.hom.app U a₀ =
        β.hom.hom.app U ((freeAlgebraSheafCoefficientMap J A Z).hom.app U a₀) :=
      congrArg (fun k => k.hom.app U a₀) β.coefficientMap_hom.symm
    change D U (E.algebraMap.hom.app U a₀) = 0
    rw [he, hD]
    dsimp only [GeneratorLift.dTensor]
    erw [tensorDifferential_coefficient, map_zero]

end HodgeAtoms.Stack
