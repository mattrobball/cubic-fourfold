module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- An isomorphism of the underlying marked families transfers
base compatibility to a factor through another slice extension. -/
theorem sliceFactorOver {S : Scheme.{0}} {M : StackOver S}
    {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (hg : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S))
    (j : F ⟶ K) (a : H ⟶ K)
    (ψ : M.X.toSchPseudofunctor ⟶ sliceExtension F)
    (θ : M.X.toSchPseudofunctor ⟶ sliceExtension H)
    (e : ψ ≫ sliceExtensionMap j ≅ θ ≫ sliceExtensionMap a)
    (h : ∀ (U : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op U⟩),
      SliceExtension.g ((θ.app ⟨op U⟩).toFunctor.obj x) = M.str x) :
    ∃ f : StackOver.Hom M (StackOver.ofSlice F hg hs), f.left = ψ ∧
      ∀ U : Scheme.{0}, Nonempty
        ((f.left.app ⟨op U⟩).toFunctor ⋙ ((sliceExtensionMap j).app ⟨op U⟩).toFunctor ≅
         (θ.app ⟨op U⟩).toFunctor ⋙ ((sliceExtensionMap a).app ⟨op U⟩).toFunctor) := by
  have hw (U : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op U⟩) :
      (StackOver.ofSlice F hg hs).str ((ψ.app ⟨op U⟩).toFunctor.obj x) = M.str x := by
    change SliceExtension.g ((ψ.app ⟨op U⟩).toFunctor.obj x) = _
    rw [← sliceExtensionMap_app_g j,← h U x,← sliceExtensionMap_app_g a]
    exact SliceExtension.g_eq_of_hom ((e.hom.as.app ⟨op U⟩).toNatTrans.app x)
  exact ⟨StackOver.Hom.mk' ψ hw,rfl,fun U =>
    ⟨Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op U⟩)⟩⟩

end HodgeAtoms.Stack
