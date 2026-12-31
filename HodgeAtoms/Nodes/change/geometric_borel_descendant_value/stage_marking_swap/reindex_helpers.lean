module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u r

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

/-- On objects, relabelling markings commutes with the action map of a marked-map coherent
action. -/
theorem markedMapCoherentAction_obj_map_reindex
    (A₀ : TargetPresheafAction sY 𝒢) (n : ℕ)
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hPost : ∀ (U : Over S) (g : 𝒢.obj (op U)) (X : MarkedMapObject sY U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A₀ n U g).obj X))
    (σ : Equiv.Perm (Fin n))
    (hReindex : ∀ (S' : LocallyDiscrete (Over S)ᵒᵖ) (η : (markedMapSlicePseudofunctor sY n).obj S'),
      P.prop S' η → P.prop S' ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {a b : LocallyDiscrete (Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))}
    (f : a ⟶ b)
    (X : ((restrictMarkedMapCoherentAction A₀ n P hPost).action.obj a)) :
    (((restrictMarkedMapCoherentAction A₀ n P hPost).action.map f).toFunctor.obj
        (((markedMapReindexSliceApp sY n P σ hReindex ⟨a.as.base⟩).toCatHom).toFunctor.obj X)) =
      (((markedMapReindexSliceApp sY n P σ hReindex ⟨b.as.base⟩).toCatHom).toFunctor.obj
        (((restrictMarkedMapCoherentAction A₀ n P hPost).action.map f).toFunctor.obj X)) := rfl

/-- The morphism map of the action pseudofunctor applied to an arrow of the full subcategory is
the combined pullback-and-postcomposition functor applied to the underlying arrow. -/
theorem markedMapCoherentAction_map_hom
    (A₀ : TargetPresheafAction sY 𝒢) (n : ℕ)
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hPost : ∀ (U : Over S) (g : 𝒢.obj (op U)) (X : MarkedMapObject sY U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A₀ n U g).obj X))
    {a b : LocallyDiscrete (Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))}
    (f : a ⟶ b)
    {X Y' : ((restrictMarkedMapCoherentAction A₀ n P hPost).action.obj a)}
    (φ : X ⟶ Y') :
    (((restrictMarkedMapCoherentAction A₀ n P hPost).action.map f).toFunctor.map φ).hom =
      (markedMapActPull A₀ n f.as).map φ.hom := rfl

/-- The curve morphism of the marking relabelling functor is the same as that of the original
arrow. -/
theorem markedMapReindexSliceApp_toCatHom_map_curve_hom
    (n : ℕ) (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin n))
    (hReindex : ∀ (S' : LocallyDiscrete (Over S)ᵒᵖ) (η : (markedMapSlicePseudofunctor sY n).obj S'),
      P.prop S' η → P.prop S' ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (U : LocallyDiscrete (Over S)ᵒᵖ)
    {X Y' : P.fullsubcategory.obj U} (ψ : X ⟶ Y') :
    ((((markedMapReindexSliceApp sY n P σ hReindex U).toCatHom).toFunctor.map ψ)).hom.iso.hom.hom.curve.hom =
      ψ.hom.iso.hom.hom.curve.hom := by
  exact markedMapReindexSliceApp_map_curve_hom sY n P σ hReindex U ψ

end HodgeAtoms.Stack
