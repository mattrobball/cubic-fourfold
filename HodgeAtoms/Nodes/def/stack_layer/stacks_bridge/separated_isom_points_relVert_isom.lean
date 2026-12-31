module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeDiagonalIsomSpace
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationAxioms

public section

open CategoryTheory Opposite AlgebraicGeometry
open _root_.Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre

namespace HodgeAtoms.Stack.StacksBridge

universe u w

attribute [local instance] CategoryTheory.uliftCategory

/-- For a scheme-valued point `y = (x₁, x₂, α)` of `𝒳 ×_𝒴 𝒳` over `U`, with `𝒴` having
faithful structure functor, the base change of the relative diagonal of `f : 𝒳 ⟶ 𝒴` along
`y` is represented by an algebraic space `F` isomorphic to the Isom space
`Isom_𝒳(x₁, x₂)` (Stacks 04YP). -/
@[blueprint "def.stack_layer.stacks_bridge.separated_isom_points.exists_isomSpace_iso_and_equivalenceOver_of_point"]
theorem exists_isomSpace_iso_and_equivalenceOver_of_point (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {𝒳B 𝒴B : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS}
    (f : 𝒳B ⟶ 𝒴B) (hq : 𝒴B.val.val.p.Faithful) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
      (Stacks.AlgebraicGeometry.Stack.twoFibreProduct B S hS 𝒴B.val 𝒳B.val 𝒳B.val
        f.hom.hom f.hom.hom).val.obj)
    (hy : y ⋙ (Stacks.AlgebraicGeometry.Stack.twoFibreProduct B S hS 𝒴B.val 𝒳B.val 𝒳B.val
        f.hom.hom f.hom.hom).val.p = Over.map U.hom) :
    ∃ (F : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u)
      (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property F),
      Nonempty (F ≅ Stacks.AlgebraicGeometry.Stack.isomSpace B S hS 𝒳B.val U
          (Stacks.CategoryTheory.Functor.sliceValue 𝒳B.val.val.p U (Y₁' y) (h1' hy))
          (Stacks.CategoryTheory.Functor.sliceValue 𝒳B.val.val.p U (Y₂' y) (h2' hy))) ∧
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom) 𝒳B.val.val.p
          (Stacks.AlgebraicGeometry.Stack.twoFibreProduct B S hS 𝒴B.val 𝒳B.val 𝒳B.val
            f.hom.hom f.hom.hom).val.p y
          (Stacks.AlgebraicGeometry.Stack.relativeDiagonalBasedFunctor B S hS 𝒳B.val 𝒴B.val
            f.hom.hom).toFunctor)
        (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p) := by
  haveI : 𝒴B.val.val.p.Faithful := hq
  haveI : 𝒳B.val.val.p.IsFibered := 𝒳B.val.isFiberedInGroupoids.isFibered
  have _ := isIso_relVertHomInclusion_of_faithful 𝒴B.val.isFiberedInGroupoids
    𝒳B.val.isFiberedInGroupoids hy f.hom.hom.w
  let F := relVertHomPresheaf 𝒴B.val.isFiberedInGroupoids
    𝒳B.val.isFiberedInGroupoids hy f.hom.hom.w
  let iI : F ≅ Stacks.AlgebraicGeometry.Stack.isomSpace B S hS 𝒳B.val U
      (Stacks.CategoryTheory.Functor.sliceValue 𝒳B.val.val.p U (Y₁' y) (h1' hy))
      (Stacks.CategoryTheory.Functor.sliceValue 𝒳B.val.val.p U (Y₂' y) (h2' hy)) :=
    asIso (relVertHomInclusion 𝒴B.val.isFiberedInGroupoids
      𝒳B.val.isFiberedInGroupoids hy f.hom.hom.w) ≪≫
      Stacks.CategoryTheory.Functor.vertHomPresheafIsoIsomPresheafOfFunctors 𝒳B.val.val.p
        𝒳B.val.isFiberedInGroupoids U (Y₁' y) (Y₂' y) (h1' hy) (h2' hy)
  have hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property F :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B U.left.obj U.left.property iI
      (Stacks.AlgebraicGeometry.Stack.isAlgebraicSpace_isomSpace B S hS 𝒳B.val 𝒳B.property U _ _)
  have hE := (nonempty_equivalenceOver_fst_iff 𝒴B.val.isFiberedInGroupoids
    𝒳B.val.isFiberedInGroupoids hy f.hom.hom.w F).mpr ⟨Iso.refl _⟩
  exact ⟨F, hF, ⟨iI⟩, hE⟩

/-- Any algebraic space representing the base change of a relative diagonal along a
scheme-valued point `y = (x₁, x₂, α)` of `𝒳 ×_𝒴 𝒳` over `U`, with `𝒴` having faithful
structure functor, is isomorphic to the Isom space `Isom_𝒳(x₁, x₂)` (Stacks 04YP). -/
@[blueprint "def.stack_layer.stacks_bridge.separated_isom_points.iso_isomSpace_of_equivalenceOver_point"]
theorem iso_isomSpace_of_equivalenceOver_point (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {𝒳B 𝒴B : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS}
    (f : 𝒳B ⟶ 𝒴B) (hq : 𝒴B.val.val.p.Faithful) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
      (Stacks.AlgebraicGeometry.Stack.twoFibreProduct B S hS 𝒴B.val 𝒳B.val 𝒳B.val
        f.hom.hom f.hom.hom).val.obj)
    (hy : y ⋙ (Stacks.AlgebraicGeometry.Stack.twoFibreProduct B S hS 𝒴B.val 𝒳B.val 𝒳B.val
        f.hom.hom f.hom.hom).val.p = Over.map U.hom)
    (F : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u)
    (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property F)
    (hE : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom) 𝒳B.val.val.p
        (Stacks.AlgebraicGeometry.Stack.twoFibreProduct B S hS 𝒴B.val 𝒳B.val 𝒳B.val
          f.hom.hom f.hom.hom).val.p y
        (Stacks.AlgebraicGeometry.Stack.relativeDiagonalBasedFunctor B S hS 𝒳B.val 𝒴B.val
          f.hom.hom).toFunctor)
      (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p)) :
    Nonempty (F ≅ Stacks.AlgebraicGeometry.Stack.isomSpace B S hS 𝒳B.val U
      (Stacks.CategoryTheory.Functor.sliceValue 𝒳B.val.val.p U (Y₁' y) (h1' hy))
      (Stacks.CategoryTheory.Functor.sliceValue 𝒳B.val.val.p U (Y₂' y) (h2' hy))) := by
  haveI : 𝒴B.val.val.p.Faithful := hq
  haveI : 𝒳B.val.val.p.IsFibered := 𝒳B.val.isFiberedInGroupoids.isFibered
  obtain ⟨e⟩ := (nonempty_equivalenceOver_fst_iff 𝒴B.val.isFiberedInGroupoids
    𝒳B.val.isFiberedInGroupoids hy f.hom.hom.w F).mp hE
  have _ := isIso_relVertHomInclusion_of_faithful 𝒴B.val.isFiberedInGroupoids
    𝒳B.val.isFiberedInGroupoids hy f.hom.hom.w
  exact ⟨(((CategoryTheory.Functor.whiskeringRight _ _ _).obj
      uliftFunctor.{u, u}).preimageIso e).symm ≪≫
    asIso (relVertHomInclusion 𝒴B.val.isFiberedInGroupoids
      𝒳B.val.isFiberedInGroupoids hy f.hom.hom.w) ≪≫
    Stacks.CategoryTheory.Functor.vertHomPresheafIsoIsomPresheafOfFunctors 𝒳B.val.val.p
      𝒳B.val.isFiberedInGroupoids U (Y₁' y) (Y₂' y) (h1' hy) (h2' hy)⟩

end HodgeAtoms.Stack.StacksBridge
