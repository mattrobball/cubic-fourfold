module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Basic
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.homotopy_fiber_of_morphism
public import HodgeAtoms.Nodes.Concepts.nonempty_homotopy_fiber_of_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The absolute obstruction theory obtained from a relative perfect obstruction theory
on `g : M → B` for `f = g.vcomp h` with `h : B → S`. The presentation `pF` of `f` is an input;
`hf ▸ pF` is the same presentation transported to the composite, and `trans` is the
cotangent-transitivity construction for it, so `L_{M/S}` is the cotangent object of `hf ▸ pF`.

`homotopyFiber` is the homotopy fiber of `E_rel → L_{M/B} → Lg^*L_{B/S}[1]`. The map `morphism`
is the induced map: with `rel.morphism` and the identity on `Lg^*L_{B/S}[1]` it is a morphism
from the triangle `E_abs → E_rel → Lg^*L_{B/S}[1] → E_abs[1]` to the transitivity triangle
`L_{M/S} → L_{M/B} → Lg^*L_{B/S}[1] → L_{M/S}[1]` (`comm_changeBase` and `comm_out` are its two
squares that are not automatic). It is an isomorphism on `H⁰` and an epimorphism on `H⁻¹`. -/
@[blueprint "stable_map_absolute_obstruction_theory"]
structure StableMapAbsoluteObstructionTheory
    {X B S : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (f : StackInGroupoids.Hom X S) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF : RelativeDmCotangentPresentation f)
    (trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF)) where
  homotopyFiber : HomotopyFiberOfMorphism (rel.morphism ≫ trans.transitivity)
  morphism : homotopyFiber.fiber ⟶
    (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS
  comm_changeBase : morphism ≫
      relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS =
    homotopyFiber.inclusion ≫ rel.morphism
  comm_out : homotopyFiber.out ≫ (shiftFunctor _ (1 : ℤ)).map morphism = trans.middle
  isoH0 : IsIso ((DerivedCategory.homologyFunctor _ 0).map morphism)
  epiHMinus1 : Epi ((DerivedCategory.homologyFunctor _ (-1)).map morphism)

/-- The homotopy-fiber data of the absolute obstruction theory, with two of the three
coherence squares: the homotopy fiber of `rel.morphism ≫ trans.transitivity`, the induced
morphism to the cotangent object of `hf ▸ pF`, and its two `comm` squares (`comm_changeBase`
and `comm_out`).

Everything except the two homology claims `StableMapAbsoluteObstructionTheory.isoH0` and
`StableMapAbsoluteObstructionTheory.epiHMinus1`. To finish a `StableMapAbsoluteObstructionTheory`,
unpack this and prove those two for the `morphism` returned here. -/
theorem stableMapAbsoluteObstructionTheory_fiberData
    {X B S : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (f : StackInGroupoids.Hom X S) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF : RelativeDmCotangentPresentation f)
    (trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF)) :
    ∃ (hfbr : HomotopyFiberOfMorphism (rel.morphism ≫ trans.transitivity))
      (morphism : hfbr.fiber ⟶
        (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS),
      morphism ≫ relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS =
        hfbr.inclusion ≫ rel.morphism ∧
      hfbr.out ≫ (shiftFunctor _ (1 : ℤ)).map morphism = trans.middle := by
  obtain ⟨hfbr⟩ := nonemptyHomotopyFiberOfMorphism (rel.morphism ≫ trans.transitivity)
  obtain ⟨a, ha₁, ha₂⟩ := CategoryTheory.Pretriangulated.complete_distinguished_triangle_morphism₁
    _ _ hfbr.distinguished
    (CategoryTheory.Pretriangulated.inv_rot_of_distTriang _ trans.distinguished)
    rel.morphism (𝟙 (trans.pullback⟦(1 : ℤ)⟧))
    (by simp [CategoryTheory.Category.comp_id])
  have ha₁' : hfbr.inclusion ≫ rel.morphism = a ≫
      (-trans.boundary⟦-1⟧' ≫
        (shiftEquiv _ (1 : ℤ)).unitIso.inv.app (rel.presentation.cotangentObject hX hB)) := ha₁
  have ha₂' : hfbr.out ≫ a⟦1⟧' = 𝟙 (trans.pullback⟦(1 : ℤ)⟧) ≫
      (CategoryTheory.Pretriangulated.Triangle.mk trans.transitivity trans.middle trans.boundary).invRotate.mor₃ := ha₂
  have hmor₃ : (CategoryTheory.Pretriangulated.Triangle.mk trans.transitivity trans.middle trans.boundary).invRotate.mor₃ =
      trans.middle ≫ (shiftEquiv _ (1 : ℤ)).counitIso.inv.app
        (((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)⟦(1 : ℤ)⟧) := rfl
  refine ⟨hfbr, a ≫ (shiftEquiv _ (1 : ℤ)).unitIso.inv.app _, ?_, ?_⟩
  · -- comm_changeBase
    set L := (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS
    have hnat := NatIso.naturality_2
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ)))
      (relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS)
    change (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).hom.app L ≫
        relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS ≫
        (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).inv.app
          (rel.presentation.cotangentObject hX hB) =
      (shiftFunctor _ (-1 : ℤ)).map
        ((shiftFunctor _ (1 : ℤ)).map
          (relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS)) at hnat
    have h1 : (shiftEquiv _ (1 : ℤ)).unitIso.inv.app L =
        (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).hom.app L := rfl
    have h2 : (shiftEquiv _ (1 : ℤ)).unitIso.inv.app
        (rel.presentation.cotangentObject hX hB) =
        (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).hom.app
          (rel.presentation.cotangentObject hX hB) := rfl
    have hu : (shiftEquiv _ (1 : ℤ)).unitIso.inv.app L ≫
        relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS =
      (shiftFunctor _ (-1 : ℤ)).map
        ((shiftFunctor _ (1 : ℤ)).map
          (relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS)) ≫
        (shiftEquiv _ (1 : ℤ)).unitIso.inv.app (rel.presentation.cotangentObject hX hB) := by
      have hii : (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).inv.app
            (rel.presentation.cotangentObject hX hB) ≫
          (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).hom.app
            (rel.presentation.cotangentObject hX hB) = 𝟙 _ :=
        Iso.inv_hom_id_app _ _
      have h' : ((shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).hom.app L ≫
          relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS ≫
          (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).inv.app
            (rel.presentation.cotangentObject hX hB)) ≫
          (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).hom.app
            (rel.presentation.cotangentObject hX hB) =
        ((shiftFunctor _ (-1 : ℤ)).map
          ((shiftFunctor _ (1 : ℤ)).map
            (relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS))) ≫
          (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).hom.app
            (rel.presentation.cotangentObject hX hB) := by rw [hnat]
      simp only [Category.assoc, hii, Functor.id_obj, Category.comp_id] at h'
      rw [← h2] at h'
      rw [h1]
      exact h'
    have hbound : -trans.boundary⟦-1⟧' =
        (shiftFunctor _ (-1 : ℤ)).map
          ((shiftFunctor _ (1 : ℤ)).map
            (relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS)) := by
      rw [trans.boundary_eq]
      simp only [Functor.map_neg, neg_neg]
    calc (a ≫ (shiftEquiv _ (1 : ℤ)).unitIso.inv.app _) ≫
          relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS
        = a ≫ ((shiftEquiv _ (1 : ℤ)).unitIso.inv.app L ≫
            relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS) :=
          Category.assoc _ _ _
      _ = a ≫ ((shiftFunctor _ (-1 : ℤ)).map ((shiftFunctor _ (1 : ℤ)).map
            (relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS)) ≫
            (shiftEquiv _ (1 : ℤ)).unitIso.inv.app
              (rel.presentation.cotangentObject hX hB)) :=
          congrArg (fun m => a ≫ m) hu
      _ = hfbr.inclusion ≫ rel.morphism := by
          convert ha₁'.symm using 2
          · rfl
          · rfl
          · simp [trans.boundary_eq]
  · -- comm_out
    have key : (shiftEquiv _ (1 : ℤ)).counitIso.inv.app
        (((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)⟦(1 : ℤ)⟧) ≫
        (shiftFunctor _ (1 : ℤ)).map ((shiftEquiv _ (1 : ℤ)).unitIso.inv.app
          ((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)) =
        𝟙 (((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)⟦(1 : ℤ)⟧) := by
      have h1 : (shiftEquiv _ (1 : ℤ)).unitIso.inv.app
          ((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS) =
          (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel (1 : ℤ))).hom.app
            ((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS) := rfl
      have hu1 : (shiftFunctor _ (1 : ℤ)).map
            ((shiftEquiv _ (1 : ℤ)).unitIso.inv.app
              ((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)) =
          (shiftFunctorCompIsoId _ (-1 : ℤ) (1 : ℤ) (neg_add_cancel (1 : ℤ))).hom.app
            (((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)⟦(1 : ℤ)⟧) := by
        rw [h1, ← shift_shiftFunctorCompIsoId_add_neg_cancel_hom_app]
      have h2 : (shiftEquiv _ (1 : ℤ)).counitIso.inv.app
          (((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)⟦(1 : ℤ)⟧) =
          (shiftFunctorCompIsoId _ (-1 : ℤ) (1 : ℤ) (neg_add_cancel (1 : ℤ))).inv.app
            (((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)⟦(1 : ℤ)⟧) := rfl
      rw [h2, hu1]
      exact Iso.inv_hom_id_app _ _
    rw [Functor.map_comp, ← Category.assoc, ha₂', Category.id_comp, hmor₃, Category.assoc, key, Category.comp_id]

end HodgeAtoms.Stack
