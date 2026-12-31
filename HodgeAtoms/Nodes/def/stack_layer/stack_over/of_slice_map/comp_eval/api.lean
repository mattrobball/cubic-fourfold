module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-! # Evaluation of `StackOver.ofSliceMapComp` under `sliceExtensionTotalComparison` -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- Under `sliceExtensionTotalComparison`, the vertical component of `StackOver.ofSliceMapComp`
at an object `x` agrees with `eSlice.hom.app ((sliceExtensionTotalComparison F).obj x)` after
conjugating by the canonical `StackOver.ofSliceMapComparison` isomorphisms. -/
theorem StackOver.ofSliceMapComp_totalComparison
    {S : Scheme.{u}}
    {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hKG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (hKS : K.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (β : H ⟶ K) (δ : F ⟶ K)
    (eSlice : Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β ≅
      Pseudofunctor.CoGrothendieck.map δ)
    (heSlice : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget K).map (eSlice.hom.app x) = 𝟙 x.base)
    (x : (sliceExtension F).CoGrothendieck) :
    let fα := (StackOver.ofSliceMap hFG hHG hFS hHS α).left
    let fβ := (StackOver.ofSliceMap hHG hKG hHS hKS β).left
    let fδ := (StackOver.ofSliceMap hFG hKG hFS hKS δ).left
    let θ := StackOver.ofSliceMapComp hFG hHG hKG hFS hHS hKS α β δ eSlice heSlice
    let θx : (fβ.app ⟨op x.base⟩).toFunctor.obj ((fα.app ⟨op x.base⟩).toFunctor.obj x.fiber) ⟶
        (fδ.app ⟨op x.base⟩).toFunctor.obj x.fiber :=
      (θ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber
    (sliceExtensionTotalComparison K).map
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension K) x.base).map θx) =
      (StackOver.ofSliceMapComparison hHG hKG hHS hKS β).hom.app
          ((Pseudofunctor.CoGrothendieck.map fα).obj x) ≫
        (Pseudofunctor.CoGrothendieck.map β).map
          ((StackOver.ofSliceMapComparison hFG hHG hFS hHS α).hom.app x) ≫
        eSlice.hom.app ((sliceExtensionTotalComparison F).obj x) ≫
        (StackOver.ofSliceMapComparison hFG hKG hFS hKS δ).inv.app x := by
  intro fα fβ fδ θ θx
  have hL : (sliceExtensionTotalComparison K).map
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension K) x.base).map θx) = θx.1 :=
    sliceExtensionTotalComparison_map_vertical K θx
  rw [hL]
  change eSlice.hom.app x.fiber.1 =
    𝟙 _ ≫ (Pseudofunctor.CoGrothendieck.map β).map (𝟙 _) ≫ eSlice.hom.app x.fiber.1 ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
