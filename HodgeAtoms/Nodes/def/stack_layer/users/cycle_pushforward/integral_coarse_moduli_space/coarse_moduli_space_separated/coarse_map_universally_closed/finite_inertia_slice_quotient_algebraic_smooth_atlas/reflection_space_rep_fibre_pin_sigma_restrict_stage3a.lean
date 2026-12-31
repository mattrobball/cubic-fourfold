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

@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin_sigma_restrict_stage3a"]
theorem fibrePinSigmaRestrictGStage3a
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
    (inclTot𝒰 : (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj ⥤
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj)
    (incl𝒰 : StacksBridge.ToBigFppfObj B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⥤
      StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua))))
            (hinclTot𝒰comp : inclTot𝒰 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) =
      StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ incl𝒰)
        (hfiber𝒰 : ∀ a, (incl𝒰.obj a).fiber ≍ a.fiber)
                    (hI_y : ∀ P, (I.obj P).y = inclTot𝒰.obj P.y)
    : ∀ P, HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj (I.obj P).y).fiber
        ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj P.y).fiber := by

  classical
  have heq_fiber_of_obj_eq : ∀ {x y : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB'
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))}, x = y → HEq x.fiber y.fiber := by
    intro x y h
    cases h
    exact HEq.rfl
  -- Fibre preservation by the inclusion `I`: first component.
  have hIy : ∀ P, HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj (I.obj P).y).fiber
      ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj P.y).fiber := by
    intro P
    have hEq : (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj (I.obj P).y =
        incl𝒰.obj ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj P.y) :=
      (congrArg (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj (hI_y P)).trans
        (Functor.congr_obj hinclTot𝒰comp P.y)
    have h1 : HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj (I.obj P).y).fiber
        (incl𝒰.obj ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj P.y)).fiber :=
      heq_fiber_of_obj_eq hEq
    exact h1.trans (hfiber𝒰 _)
  exact hIy

end HodgeAtoms.Stack