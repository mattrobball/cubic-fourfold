module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension (sliceExtension)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

section FullOnTotal

universe v w w' u₁

variable {C : Type u₁} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- A strong transformation with full fibre functors induces a full functor on total
categories. No faithfulness is needed. -/
private theorem coGrothendieck_map_full_of_app_full (α : F ⟶ G)
    (hα : ∀ a, (α.app a).toFunctor.Full) : (CoGrothendieck.map α).Full where
  map_surjective {a b} ψ := by
    have := hα ⟨op a.base⟩
    obtain ⟨φ, hφ⟩ := (α.app ⟨op a.base⟩).toFunctor.map_surjective
      (ψ.fiber ≫ (α.naturality ψ.base.op.toLoc).inv.toNatTrans.app b.fiber)
    refine ⟨⟨ψ.base, φ⟩, CoGrothendieck.Hom.ext _ _ rfl ?_⟩
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine (congrArg (· ≫ (α.naturality ψ.base.op.toLoc).hom.toNatTrans.app b.fiber) hφ).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (ψ.fiber ≫ ·) (Cat.Hom.inv_hom_id_toNatTrans_app (α.naturality _) _)).trans
      (Category.comp_id _)

/-- If the functor on total categories induced by a strong transformation is full, then so is
each of its fibre functors. -/
private theorem app_full_of_coGrothendieck_map_full (α : F ⟶ G)
    (hα : (CoGrothendieck.map α).Full) (T : C) : (α.app ⟨op T⟩).toFunctor.Full where
  map_surjective {x y} ψ := by
    obtain ⟨m, hm⟩ := hα.map_surjective
      (show (CoGrothendieck.map α).obj ((CoGrothendieck.ι F T).obj x) ⟶
          (CoGrothendieck.map α).obj ((CoGrothendieck.ι F T).obj y) from
        (CoGrothendieck.ι G T).map ψ)
    have hbase : m.base = 𝟙 T := congrArg CoGrothendieck.Hom.base hm
    have : (CoGrothendieck.forget F).IsHomLift (𝟙 T) m :=
      hbase ▸ IsHomLift.map (CoGrothendieck.forget F) m
    obtain ⟨φ, hφ⟩ := (Functor.Fiber.inducedFunctor (CoGrothendieck.comp_const F T)).map_surjective
      (show (Functor.Fiber.inducedFunctor (CoGrothendieck.comp_const F T)).obj x ⟶
          (Functor.Fiber.inducedFunctor (CoGrothendieck.comp_const F T)).obj y from
        Functor.Fiber.homMk (CoGrothendieck.forget F) T m)
    have hφm : (CoGrothendieck.ι F T).map φ = m :=
      congrArg Functor.Fiber.fiberInclusion.map hφ
    have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := G) T
    refine ⟨φ, (CoGrothendieck.ι G T).map_injective ?_⟩
    rw [← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hφm]
    exact hm

end FullOnTotal

/-- An extension of a map of slice stacks, compatible with it on total categories, has full
fibre functors when the given map does. -/
@[blueprint "torus_fixed_refinement_open_closed_of_slice_map_full"]
theorem StackOver.ofSlice_map_full {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (hα : ∀ U : (Over S)ᵒᵖ, (α.app ⟨U⟩).toFunctor.Full)
    (f : StackOver.Hom (StackOver.ofSlice F hFG hFS) (StackOver.ofSlice H hHG hHS))
    (e : Pseudofunctor.CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison H ≅
      sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α)
    (he : ∀ x, (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (e.hom.app x))
    (b : Scheme.{u}ᵒᵖ) :
    (f.left.app ⟨b⟩).toFunctor.Full := by
  let g : sliceExtension F ⟶ sliceExtension H := f.left
  have hF : (sliceExtensionTotalComparison F).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence F
  have hH : (sliceExtensionTotalComparison H).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence H
  have hαT : (CoGrothendieck.map α).Full :=
    coGrothendieck_map_full_of_app_full α fun a => hα a.as
  have hg : (CoGrothendieck.map g).Full :=
    Functor.Full.of_comp_faithful_iso (G := sliceExtensionTotalComparison H)
      (H := sliceExtensionTotalComparison F ⋙ CoGrothendieck.map α) e
  exact app_full_of_coGrothendieck_map_full g hg b.unop

end HodgeAtoms.Stack
