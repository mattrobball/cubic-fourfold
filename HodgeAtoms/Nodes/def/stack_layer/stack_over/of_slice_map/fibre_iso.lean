module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Two objects of a slice extension over `T` which are isomorphic have the same structure map. -/
theorem eq_of_inclFibre_iso {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {T : Scheme.{u}} {g g' : T ⟶ S}
    {x : F.obj ⟨op (Over.mk g)⟩} {y : F.obj ⟨op (Over.mk g')⟩}
    (e : (inclFibre (F := F) T g).obj x ≅ (inclFibre (F := F) T g').obj y) : g = g' := by
  have h : (totalProj F).IsHomLift (𝟙 T) e.hom.1 := e.hom.2
  have h1 := IsHomLift.fac' (totalProj F) (𝟙 T) e.hom.1
  have h2 : e.hom.1.base.left = 𝟙 T := by
    refine h1.trans ?_
    change eqToHom _ ≫ 𝟙 T ≫ eqToHom _ = 𝟙 T
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have h3 := Over.w e.hom.1.base
  change e.hom.1.base.left ≫ g' = g at h3
  rw [h2] at h3
  exact h3.symm.trans (Category.id_comp g')

/-- A map of ambient extensions compatible with a map `α` of slice stacks sends `(g, x)` to an
object isomorphic to `(g, α x)`. -/
theorem nonempty_inclFibre_iso_of_comparison {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H)
    (f : StackOver.Hom (StackOver.ofSlice F hFG hFS) (StackOver.ofSlice H hHG hHS))
    (e : Pseudofunctor.CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison H ≅
      sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α)
    (he : ∀ x, (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (e.hom.app x))
    (T : Scheme.{u}) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    Nonempty ((f.left.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := F) T g).obj x) ≅
      (inclFibre (F := H) T g).obj ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) := by
  let X : Pseudofunctor.CoGrothendieck (sliceExtension F) := ⟨T, (inclFibre (F := F) T g).obj x⟩
  let y : (totalProj H).Fiber T :=
    (f.left.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := F) T g).obj x)
  let z : (totalProj H).Fiber T :=
    (inclFibre (F := H) T g).obj ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)
  let m : y.1 ⟶ z.1 := e.hom.app X
  have hm : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 (Over.mk g)) m := he X
  have hdom : y.1.base = Over.mk g :=
    IsHomLift.domain_eq (Pseudofunctor.CoGrothendieck.forget H) (𝟙 (Over.mk g)) m
  have h1 := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget H) (𝟙 (Over.mk g)) m
  have h2 : m.base = eqToHom hdom := by
    refine h1.trans ?_
    change eqToHom _ ≫ 𝟙 (Over.mk g) ≫ eqToHom _ = eqToHom hdom
    simp
  have h3 : (totalProj H).IsHomLift (𝟙 T) m := by
    refine IsHomLift.of_fac (totalProj H) (𝟙 T) m y.2 z.2 ?_
    change 𝟙 T = eqToHom y.2.symm ≫ m.base.left ≫ eqToHom z.2
    rw [h2, Over.eqToHom_left]
    exact (show ∀ {a b c d : Scheme.{u}} (p : a = b) (q : b = c) (r : c = d) (s : a = d),
        eqToHom s = eqToHom p ≫ eqToHom q ≫ eqToHom r by
      intro a b c d p q r s
      subst p q r
      simp) _ _ _ rfl
  let μ : y ⟶ z := ⟨m, h3⟩
  have : IsGroupoid ((totalProj H).Fiber T) := sliceExtension_isGroupoid hHG T
  have : IsIso μ := IsGroupoid.all_isIso μ
  have i : y ≅ z := asIso μ
  exact ⟨i⟩

end HodgeAtoms.Stack
