module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import StacksFrontier.AlgebraicGeometry.Spaces.ChangeOfBigSiteAlgebraSheaf
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.exists_functor.api
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverDiagonalFunctoriality
public import StacksFrontier.CategoryTheory.FiberedCategory.DiscreteTwoFibreProduct
import StacksFrontier.CategoryTheory.FiberedCategory.PresheafElementsEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_sigma_restrict_helpers
/-!
# Comparison automorphism aligning two canonical equivalences

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin`:
restrict the larger-site equivalence to the common small site `B` (full functor-level
equality after `toCatFiberedInGroupoidsToObj`, arrows included, from `hy'eq`/`hy0eq`),
compare it there with `E0`, and lift the resulting automorphism of the restriction of `F`
to `σ : F ≅ F` over `q` by `existsUnique_hom_of_spaceRestriction` at `B` (hom and inverse).
Alignment is stated on the components extracted by
`E.inv.functor.obj` at a point of `F`, read after `toCatFiberedInGroupoidsToObj`.
-/
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

private theorem fibrePinSigmaRestrictGStage3bMap
    (Ua : Scheme.{u}) (𝒳 : StackOver (⊤_ Scheme.{u}))
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u}))
    (T : Scheme.{u}) (hT : B.Contains T)
        (y0 : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
        (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
      (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
      (hT' : B'.Contains T)
      (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
          (I : Stacks.CategoryTheory.TwoFibreProductOver
        (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)) ⥤
      Stacks.CategoryTheory.TwoFibreProductOver
        (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
            (inclTot𝒳 : (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj ⥤
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
    (incl𝒳 : StacksBridge.ToBigFppfObj B (⊤_ Scheme.{u}) hSB 𝒳 ⥤
      StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳)
        (hinclTot𝒳comp : inclTot𝒳 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =
      StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳 ⋙ incl𝒳)
        (hincl𝒳fiber : ∀ {a b} (f : a ⟶ b), (incl𝒳.map f).fiber ≍ f.fiber)
    (inclTot𝒰 : (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj ⥤
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj)
    (hpt : Stacks.AlgebraicGeometry.inclusionOver hBB' T hT ⋙ y' = y0 ⋙ inclTot𝒳)
    (hcomm : inclTot𝒰 ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver) =
      Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver) ⋙ inclTot𝒳)
    (hI_x : ∀ P, (I.obj P).x = (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj P.x)
    (hI_y : ∀ P, (I.obj P).y = inclTot𝒰.obj P.y)
        (hI_iso_hom : ∀ P, (I.obj P).iso.hom =
      eqToHom (congrArg y'.obj (hI_x P)) ≫ eqToHom (Functor.congr_obj hpt P.x) ≫
        inclTot𝒳.map P.iso.hom ≫ eqToHom (show inclTot𝒳.obj ((Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)).obj P.y) = (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (inclTot𝒰.obj P.y) from by show (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver) ⋙ inclTot𝒳).obj P.y = (inclTot𝒰 ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj P.y; rw [hcomm]) ≫
        eqToHom ((congrArg (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (hI_y P)).symm))
    (P : Stacks.CategoryTheory.TwoFibreProductOver
        (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
    : (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
        (eqToHom (congrArg y'.obj (hI_x P)) ≫ eqToHom (Functor.congr_obj hpt P.x) ≫
          inclTot𝒳.map P.iso.hom ≫ eqToHom (show inclTot𝒳.obj ((Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)).obj P.y) = (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (inclTot𝒰.obj P.y) from by show (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver) ⋙ inclTot𝒳).obj P.y = (inclTot𝒰 ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj P.y; rw [hcomm]) ≫
          eqToHom ((congrArg (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (hI_y P)).symm))
        = eqToHom (congrArg (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
            (congrArg y'.obj (hI_x P))) ≫
          eqToHom (congrArg (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
            (Functor.congr_obj hpt P.x)) ≫
          eqToHom (Functor.congr_obj hinclTot𝒳comp (y0.obj P.x)) ≫
          incl𝒳.map ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map P.iso.hom) ≫
          eqToHom (Functor.congr_obj hinclTot𝒳comp
            ((Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)).obj P.y)).symm ≫
          eqToHom (congrArg (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
            (show inclTot𝒳.obj ((Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)).obj P.y) = (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (inclTot𝒰.obj P.y) from by show (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver) ⋙ inclTot𝒳).obj P.y = (inclTot𝒰 ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj P.y; rw [hcomm])) ≫
          eqToHom (congrArg (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
            (congrArg (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (hI_y P)).symm) := by
    have hmid2 : (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
        (inclTot𝒳.map P.iso.hom) =
        eqToHom (Functor.congr_obj hinclTot𝒳comp (y0.obj P.x)) ≫
          incl𝒳.map ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map P.iso.hom) ≫
          eqToHom (Functor.congr_obj hinclTot𝒳comp
            ((Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)).obj P.y)).symm := by
      rw [← Functor.comp_map, Functor.congr_hom hinclTot𝒳comp P.iso.hom]
      simp only [Functor.comp_map]
    simp only [Functor.map_comp, eqToHom_map, hmid2, Category.assoc]

@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin_sigma_restrict_stage3b"]
theorem fibrePinSigmaRestrictGStage3b
    (Ua : Scheme.{u}) (𝒳 : StackOver (⊤_ Scheme.{u}))
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u}))
    (T : Scheme.{u}) (hT : B.Contains T)
        (y0 : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
        (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
      (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
      (hT' : B'.Contains T)
      (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
          (I : Stacks.CategoryTheory.TwoFibreProductOver
        (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)) ⥤
      Stacks.CategoryTheory.TwoFibreProductOver
        (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
            (inclTot𝒳 : (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj ⥤
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
    (incl𝒳 : StacksBridge.ToBigFppfObj B (⊤_ Scheme.{u}) hSB 𝒳 ⥤
      StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳)
        (hinclTot𝒳comp : inclTot𝒳 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =
      StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳 ⋙ incl𝒳)
        (hincl𝒳fiber : ∀ {a b} (f : a ⟶ b), (incl𝒳.map f).fiber ≍ f.fiber)
    (inclTot𝒰 : (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj ⥤
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj)
    (hpt : Stacks.AlgebraicGeometry.inclusionOver hBB' T hT ⋙ y' = y0 ⋙ inclTot𝒳)
    (hcomm : inclTot𝒰 ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver) =
      Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver) ⋙ inclTot𝒳)
    (hI_x : ∀ P, (I.obj P).x = (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj P.x)
    (hI_y : ∀ P, (I.obj P).y = inclTot𝒰.obj P.y)
        (hI_iso_hom : ∀ P, (I.obj P).iso.hom =
      eqToHom (congrArg y'.obj (hI_x P)) ≫ eqToHom (Functor.congr_obj hpt P.x) ≫
        inclTot𝒳.map P.iso.hom ≫ eqToHom (show inclTot𝒳.obj ((Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)).obj P.y) = (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (inclTot𝒰.obj P.y) from by show (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver) ⋙ inclTot𝒳).obj P.y = (inclTot𝒰 ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj P.y; rw [hcomm]) ≫
        eqToHom ((congrArg (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (hI_y P)).symm))
    : ∀ P, HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
          (I.obj P).iso.hom).fiber
        ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map P.iso.hom).fiber := by

  classical
  -- Fibre preservation by the inclusion `I`: isomorphism component.
  have hIiso : ∀ P, HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
        (I.obj P).iso.hom).fiber
      ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map P.iso.hom).fiber := by
    intro P
    rw [hI_iso_hom P]
    rw [fibrePinSigmaRestrictGStage3bMap Ua 𝒳 pOver B hSB T hT y0 B' hSB' hBB' hT' y' I
      inclTot𝒳 incl𝒳 hinclTot𝒳comp hincl𝒳fiber inclTot𝒰 hpt hcomm hI_x hI_y hI_iso_hom P]
    exact (heq_fiber_eqToHom3_comp_comp_eqToHom3 _ _ _ _ _ _ _).trans (hincl𝒳fiber _)
  exact hIiso

end HodgeAtoms.Stack