module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack_hom_t
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartMorphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Projecting the universal section, including transport over the base,
postcomposes the chart morphism by the induced scheme map. -/
theorem projected_bundleChartMorphism {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r s : ℕ} {E F : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    (W : AlgebraicVectorBundleTotalSpaceZeroSection X hX s F)
    (p : E.carrier ⟶ F.carrier)
    {S : Scheme.{u}} (v : V.total.toSchPseudofunctor.obj ⟨op S⟩)
    (w : W.total.toSchPseudofunctor.obj ⟨op S⟩)
    (e : (W.proj.app ⟨op S⟩).toFunctor.obj w = (V.proj.app ⟨op S⟩).toFunctor.obj v)
    (h : W.universal.1 (op ⟨S, w⟩) =
      (F.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((ι X.toSchPseudofunctor S).map (eqToHom e)).op
        (p.val.app _ (V.universal.1 (op ⟨S, v⟩))))
    {x : X.toSchPseudofunctor.CoGrothendieck}
    (a : (map V.proj).obj ⟨S, v⟩ ⟶ x) :
    (bundleChartMorphism W (y := ⟨S, w⟩) ((ι X.toSchPseudofunctor S).map (eqToHom e) ≫ a)).left =
      (bundleChartMorphism V (y := ⟨S, v⟩) a).left ≫
        ((totalSpaceScheme x.base).map (stackFiniteLocallyFree_pullbackHom p x)).left := by
  let m := (ι X.toSchPseudofunctor S).map (eqToHom e)
  let φ := bundleChartMorphism V (y := ⟨S, v⟩) a
  let ψ := φ ≫ (MorphismProperty.Over.forget _ _ x.base).map
    ((totalSpaceScheme x.base).map (stackFiniteLocallyFree_pullbackHom p x))
  have hv := (bundleChartMorphism_eq_iff V (y := ⟨S, v⟩) a φ).mp rfl
  have hs : p.val.app _ (V.universal.1 (op ⟨S, v⟩)) = bundleChartSection F a ψ :=
    (congrArg (fun s => p.val.app _ s) hv).trans (carrierMap_bundleChartSection p a φ)
  have hw := (bundleChartMorphism_eq_iff W (y := ⟨S, w⟩) (m ≫ a) _).mpr
    (h.trans ((congrArg ((F.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map m.op)
      hs).trans (map_bundleChartSection F m a ψ)))
  exact (congrArg Over.Hom.left hw).trans (Category.id_comp ψ.left)

end HodgeAtoms.Stack
