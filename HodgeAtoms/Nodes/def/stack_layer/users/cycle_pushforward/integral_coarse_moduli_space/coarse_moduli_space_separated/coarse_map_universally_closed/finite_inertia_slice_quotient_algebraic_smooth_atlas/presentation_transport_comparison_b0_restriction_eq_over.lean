module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_comparison_b0_yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_comparison_b0_restriction_eq_over_vertical
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_comparison_b0_restriction_eq_over_transport
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import StacksFrontier.CategoryTheory.FibredOneMorphism
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverPointIso
import StacksFrontier.CategoryTheory.TwoFibreProductOverRetarget
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
import StacksFrontier.CategoryTheory.FiberedCategory.ElementsSection
import StacksFrontier.AlgebraicGeometry.Stacks.RepresentabilityPostcomp

/-!
# EquivalenceOver for the B0-restriction of a SpaceRep

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_comparison_b0`:
after transporting along the compatibility data, the restriction of `S.space` to `B0` over
`U'` through `S.toSource` is equivalent over the big fppf site of `U'` to the 2-fibre product
of the restriction of `pOver` with the point functor `y`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- After compatibility transport, the `B0`-restriction of `S.space` through `toSource` is
`EquivalenceOver`-equivalent to the CFG 2-fibre product of `pOver` with `y`, where `y`
projects to the big site of the terminal scheme as postcomposition with `U' -> terminal`
(as a functor) and agrees objectwise with the point functor of `a𝒳` over `U'`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_comparison_b0_restriction_eq_over"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0_restrictionEqOver
    (U' Ua T : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u})) (hU' : B0.Contains U')
    (hUa0 : B0.Contains Ua) (hT0 : B0.Contains T)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (a𝒳 : (schemeStack U').toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ha𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ U'),
      𝒳.str ((a𝒳.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ U')) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from U')
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      𝒳.str ((t.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from T)
    (S : SpaceRep a0 t)
    (πS : EtalePresentation S.space)
    (hπS : B0.Contains πS.U)
    (y : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.obj)
    (_hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
    (_hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj
        (y.obj W) =
      (StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
        (Limits.terminal.from U') a𝒳 ha𝒳).obj W)
    (eT : T ≅ Ua)
    (αa : @Iso _ Pseudofunctor.StrongTrans.homCategory a𝒳 a0)
    (αt : (t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅
      (pOver.left.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ Ua)) from ⟨⟨eT.hom⟩⟩)) :
    Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU'
          (Limits.terminal.from U')).hom)
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p
        y
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)))
      (Stacks.CategoryTheory.presheafOfCategories
        ((StacksBridge.spaceRestriction B0 U' hU' S.space S.toSource).toFunctor ⋙
          typeToCat)).p) := by
  classical
  -- Extend the identity-point isomorphism (yoneda child) and transport `S` (transport child).
  obtain ⟨β⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0_yoneda
      T Ua 𝒳 pOver t ht𝒳 eT αt
  obtain ⟨R, φ, hφ⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0_restrictionEqOver_transport
      U' Ua T 𝒳 a0 a𝒳 pOver t S eT αa β
  -- The vertical isomorphism from `y` to the point functor of `a𝒳` (vertical child).
  obtain ⟨θ, hθ⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0_restrictionEqOver_vertical
      U' B0 hS0 hU' 𝒳 a𝒳 ha𝒳 y _hy _hylink
  let _ := hUa0
  let _ := hT0
  let _ := hπS
  -- The isomorphism of representing spaces induces an isomorphism of the restrictions to `B0`.
  have hfφ : φ.inv ≫ R.toBase = S.toSource := by
    rw [← hφ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let hrestr : (StacksBridge.spaceRestriction B0 U' hU' R.space R.toBase).toFunctor ≅
      (StacksBridge.spaceRestriction B0 U' hU' S.space S.toSource).toFunctor := {
    hom := StacksBridge.spaceRestrictionMap φ.hom hφ
    inv := StacksBridge.spaceRestrictionMap φ.inv hfφ
    hom_inv_id := by
      rw [StacksBridge.spaceRestrictionMap_comp φ.hom φ.inv hφ hfφ
        (by rw [Iso.hom_inv_id, Category.id_comp])]
      convert StacksBridge.spaceRestrictionMap_id (B := B0) (hS := hU') (q := R.toBase)
        (Category.id_comp _) using 2
      exact Iso.hom_inv_id φ
    inv_hom_id := by
      rw [StacksBridge.spaceRestrictionMap_comp φ.inv φ.hom hfφ hφ
        (by rw [Iso.inv_hom_id, Category.id_comp])]
      convert StacksBridge.spaceRestrictionMap_id (B := B0) (hS := hU') (q := S.toSource)
        (Category.id_comp _) using 2
      exact Iso.inv_hom_id φ }
  -- The point-functor equivalence for `R` (mixed bridge), transported to `y`.
  obtain ⟨Ecore⟩ := StacksBridge.mrNonemptyEquivalenceOver_mixed (B := B0)
    (S := ⊤_ Scheme.{u}) (hS := hS0)
    (𝒳 := schemeOverStack (Over.mk (Limits.terminal.from Ua))) (𝒴 := 𝒳) (p := pOver)
    (U := Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')) (τ := a𝒳) (R := R) ha𝒳
  let Gt𝒳 := StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳
  let Gt𝒰 := StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0
    (schemeOverStack (Over.mk (Limits.terminal.from Ua)))
  have hGp𝒳 : Gt𝒳 ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
      (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p :=
    StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B0 (⊤_ Scheme.{u}) hS0 𝒳
  have hGp𝒰 : Gt𝒰 ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) =
      (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p :=
    StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B0 (⊤_ Scheme.{u}) hS0 _
  have hp𝒳t := StacksBridge.toBigFppfProj_isFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳
  have hp𝒰t := StacksBridge.toBigFppfProj_isFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
    (schemeOverStack (Over.mk (Limits.terminal.from Ua)))
  have hp𝒰val : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p) := by
    rw [StacksBridge.toCatFiberedInGroupoids_val]
    exact hp𝒰t
  let y' := y ⋙ Gt𝒳
  have hy' : y' ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
      Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom := by
    show (y ⋙ Gt𝒳) ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 = _
    rw [Functor.assoc, hGp𝒳, _hy]
  have hFtract : (Gt𝒰 ⋙ StacksBridge.toBigFppfFunctor B0 (⊤_ Scheme.{u}) hS0 pOver) ⋙
        StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
      (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p := by
    rw [Functor.assoc, StacksBridge.toBigFppfFunctor_comp_proj, hGp𝒰]
  have hf1 : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.TwoFibreProductOver.fst
        (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
        (Gt𝒰 ⋙ StacksBridge.toBigFppfFunctor B0 (⊤_ Scheme.{u}) hS0 pOver))) :=
    Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap _ _ _ y' _
      hp𝒰val hp𝒳t hy' hFtract
  have hf2 : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.TwoFibreProductOver.fst
        (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
        (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua))))
        (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
        (StacksBridge.toBigFppfFunctor B0 (⊤_ Scheme.{u}) hS0 pOver))) :=
    Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap _ _ _ y' _
      hp𝒰t hp𝒳t hy' (StacksBridge.toBigFppfFunctor_comp_proj B0 (⊤_ Scheme.{u}) hS0 pOver)
  haveI : Gt𝒰.IsEquivalence := inferInstance
  have hsrc : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst
        (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
        (Gt𝒰 ⋙ StacksBridge.toBigFppfFunctor B0 (⊤_ Scheme.{u}) hS0 pOver))
      (Stacks.CategoryTheory.TwoFibreProductOver.fst
        (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
        (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua))))
        (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
        (StacksBridge.toBigFppfFunctor B0 (⊤_ Scheme.{u}) hS0 pOver)) :=
    Stacks.StacksRepresentableCFG.equivalenceOverOfIsEquivalence hf1 hf2
      (Stacks.CategoryTheory.TwoFibreProductOver.precomposeSnd y' (StacksBridge.toBigFppfFunctor B0 (⊤_ Scheme.{u}) hS0 pOver)
        Gt𝒰 hGp𝒰)
      (Stacks.CategoryTheory.TwoFibreProductOver.precomposeSnd_comp_fst y' _ Gt𝒰 hGp𝒰)
      (Stacks.CategoryTheory.TwoFibreProductOver.isEquivalence_precomposeSnd
        (Stacks.AlgebraicGeometry.Stack.overMap_isFiberedInGroupoids _) hp𝒰val hp𝒰t hGp𝒰
        (StacksBridge.toBigFppfFunctor_comp_proj B0 (⊤_ Scheme.{u}) hS0 pOver))
  have hFG : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver) ⋙ Gt𝒳) =
      Gt𝒰 ⋙ StacksBridge.toBigFppfFunctor B0 (⊤_ Scheme.{u}) hS0 pOver :=
    StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj B0 (⊤_ Scheme.{u}) hS0 pOver
  have hmid : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst
        (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver) ⋙ Gt𝒳))
      (Stacks.CategoryTheory.TwoFibreProductOver.fst
        (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳) y'
        (Gt𝒰 ⋙ StacksBridge.toBigFppfFunctor B0 (⊤_ Scheme.{u}) hS0 pOver)) := by
    rw [hFG]
    exact Stacks.StacksRepresentableCFG.EquivalenceOver.refl _
  exact ⟨(Stacks.CategoryTheory.TwoFibreProductOver.mapBaseFstEquivalenceOver (G := y)
      (F := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)) hGp𝒳).trans
    (hmid.trans (hsrc.trans ((Stacks.CategoryTheory.TwoFibreProductOver.mapFstIsoEquivalenceOver θ hθ).trans
      (Ecore.trans (Stacks.CategoryTheory.PresheafOfCategories.equivalenceOverOfIso hrestr)))))⟩

end HodgeAtoms.Stack
