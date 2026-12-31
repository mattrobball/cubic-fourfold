module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.dm_from_finite_stabilizers
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.stability_iff_finite_automorphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_frame_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocalizationAwayPolynomial

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- Over `ℂ`, the stack of genus-zero stable maps of class `β` is Deligne-Mumford: the
hyperplane-rigidified charts give an étale atlas. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.component_deligne_mumford"]
theorem stableMapComponent_deligneMumford (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    let stable := stableMapObjectProperty Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
    ∀ (hG : ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
      (hs : K.IsStack (Scheme.fppfTopology.over Base)),
      let X := StackOver.ofSlice K hG hs
      dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X := by
  intro F degree stable both K hG hs X
  -- Work over the projective embedding defining the polarization, including degree zero.
  obtain ⟨P⟩ := Y.projective.nonempty_presentation
  let N := P.ambientDimension
  let j : Y.over ⟶ (standardProjectiveO1 N).1 :=
    Over.homMk (P.immersion ≫ (standardProjectiveComparison N).inv) (by
      rw [Category.assoc, standardProjectiveComparison_inv_toBase]
      exact P.immersion_toBase)
  have : IsClosedImmersion P.immersion := P.isClosedImmersion
  have : IsClosedImmersion j.left := inferInstanceAs
    (IsClosedImmersion (P.immersion ≫ (standardProjectiveComparison N).inv))
  let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
  let := ComplexPoint.secondCountableTopology Y.over
  let Ttop := TopCat.of (ComplexPoint Y.over)
  let d : ℤ := ((Ttop.singularKronecker ℤ 2
    ((cochainModelComparison ℤ Ttop 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
    (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
  by_cases hempty : d < 0 ∨ d = 0 ∧ n ≤ 2
  · exact (HilbertGraph.homologicalDegreeComponent_emptyCase.{u_1} Y n β hG hs N j hempty).2.2.2.1
  have hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
    -- A finite-type frame space gives a finite-type stack via its quotient by GL.
    have transfer (r : ℕ) (B : CSch)
        [ModObj (TauCeti.GeneralLinear.groupScheme ℂ r).X B]
        [LocallyOfFiniteType B.hom] [QuasiCompact B.hom]
        (Θ : K.StrongTrans (quotientSlice (TauCeti.GeneralLinear.groupScheme ℂ r).X B))
        (hΘ : ∀ U : CSch, (Θ.app ⟨op U⟩).toFunctor.IsEquivalence) :
        dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
      let G := (TauCeti.GeneralLinear.groupScheme ℂ r).X
      have : IsAffineHom G.hom := by
        dsimp only [G]
        rw [TauCeti.GeneralLinear.groupScheme_X_hom]
        infer_instance
      have : Smooth G.hom := by
        dsimp only [G]
        rw [TauCeti.GeneralLinear.groupScheme_X_hom]
        have := Stacks.AlgebraicGeometry.smooth_Spec_map_algebraMap_of_isLocalization_away_mvPolynomial ℂ
          (Matrix.det (Matrix.mvPolynomialX (Fin r) (Fin r) ℂ))
          (TauCeti.GeneralLinear.CoordinateRing ℂ r)
        infer_instance
      let hQ : ∀ U : CSchᵒᵖ, IsGroupoid ((quotientSlice G B).obj ⟨U⟩) :=
        fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G B U.unop))
      let e := StackOver.ofSliceMap hG hQ hs (quotientSlice_isStack G B) Θ
      have he := StackOver.ofSliceMap_isFiberwiseEquiv hG hQ hs (quotientSlice_isStack G B) Θ hΘ
      exact (equivalence_invariance e he).1.mpr (quotientStackByGroupScheme_finiteType G B)
    have hnn : 0 ≤ d := le_of_not_gt (fun h => hempty (Or.inl h))
    have hdeg : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hnn
    have hstable : 3 ≤ 3 * d.toNat + n := by
      by_cases hz : d = 0
      · have : ¬ n ≤ 2 := fun hn => hempty (Or.inr ⟨hz, hn⟩)
        omega
      · omega
    obtain ⟨hH, pol, fine, e, act, _, _, _, _, hlft, hqc, _, a, _, Θ, hΘ, _⟩ :=
      HilbertGraph.homologicalDegreeComponent_frameCase.{u_1} Y n β N j d.toNat hdeg hstable
    exact @transfer (3 * d.toNat + n - 1) _ a hlft hqc Θ hΘ
  obtain ⟨hA, A, _, hlft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hft
  have hL := (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff X).mpr ⟨hA, A, hlft⟩
  refine (dm_from_finite_stabilizers X hA hL ?_).1
  intro k _ _ _ x _
  -- Stability bounds automorphisms after restriction to any geometric point. Apply this at
  -- the identity of Spec k, and cancel the pullback by its unit isomorphism.
  have hobj (g : Spec (.of k) ⟶ Base) (ξ : MarkedMapObject Y.structureMap g n)
      (hξ : PrestableMap.IsStableMap ξ.of.obj) : Finite (Aut ξ) := by
    have h (g' : Spec (.of k) ⟶ Base) (he : 𝟙 _ ≫ g = g') :
        Finite (Aut ((markedMapPull Y.structureMap n
          (Over.homMk (𝟙 _) he : Over.mk g' ⟶ Over.mk g)).obj ξ)) := by
      subst g'
      exact ((stable_iff_finite_aut Y.structureMap n).2 _ g ξ).mp hξ k (𝟙 _)
    have : Finite (Aut ((markedMapPull Y.structureMap n (𝟙 (Over.mk g))).obj ξ)) :=
      h g (Category.id_comp g)
    let e := (markedMapPullId Y.structureMap n (Over.mk g)).app ξ
    exact Finite.of_equiv (Aut ((markedMapPull Y.structureMap n (𝟙 (Over.mk g))).obj ξ))
      (Aut.isoEquiv.trans ((Iso.isoCongr e e).trans Aut.isoEquiv.symm))
  refine StackOver.ofSlice_finite_aut hG hs (Spec (.of k)) ?_ x
  intro g ξ
  have hf := CategoryTheory.ObjectProperty.fullyFaithfulι (both.prop ⟨op (Over.mk g)⟩)
  have hfin : Finite (Aut ξ.obj) := hobj g ξ.obj (stableMapObjectProperty_prop_iff.mp
    (markedStableMapDegreeObjectProperty_prop_iff.mp ξ.property).2)
  exact @Finite.of_equiv _ (Aut ξ.obj) hfin
    (Aut.isoEquiv.trans ((hf.isoEquiv (X := ξ) (Y := ξ)).symm.trans Aut.isoEquiv.symm))

end HodgeAtoms.Stack
