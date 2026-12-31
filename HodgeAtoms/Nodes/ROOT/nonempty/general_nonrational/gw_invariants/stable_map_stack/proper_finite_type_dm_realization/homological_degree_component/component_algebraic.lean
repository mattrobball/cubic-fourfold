module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_frame_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocalizationAwayPolynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.finite.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.finite_diagonal.api

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- The stack of stable maps of a fixed homology class is algebraic, of finite type, with quasi-compact and quasi-separated diagonal. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_algebraic"]
theorem homologicalDegreeComponent_algebraic (Y : SmoothProjectiveComplexVariety) (n : ℕ)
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
      IsAlgebraicStack X.X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X ∧
      dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X.X := by
  intro F degree stable both K hG hs X
  -- Work over the projective embedding defining the polarization, including degree zero.
  obtain ⟨P⟩ := Y.projective.nonempty_presentation
  let N := P.ambientDimension
  let j : Y.over ⟶ (standardProjectiveO1 N).1 :=
    Over.homMk (P.immersion ≫ (standardProjectiveComparison N).inv) (by
      rw [Category.assoc, standardProjectiveComparison_inv_toBase]
      exact P.immersion_toBase)
  have : AlgebraicGeometry.IsClosedImmersion P.immersion := P.isClosedImmersion
  have : AlgebraicGeometry.IsClosedImmersion j.left := inferInstanceAs
    (AlgebraicGeometry.IsClosedImmersion (P.immersion ≫ (standardProjectiveComparison N).inv))
  let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
  let := ComplexPoint.secondCountableTopology Y.over
  let Ttop := TopCat.of (ComplexPoint Y.over)
  let d : ℤ := ((Ttop.singularKronecker ℤ 2
    ((cochainModelComparison ℤ Ttop 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
    (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
  have diag := qcqsDiagonal_of_finiteIsom X.X (stableMapComponent_finiteDiagonal.{u_1} Y n β hG hs)
  suffices hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X from
    ⟨((dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hft).1, hft, diag⟩
  by_cases hempty : d < 0 ∨ d = 0 ∧ n ≤ 2
  · exact finiteTypeStack_of_proper X
      (homologicalDegreeComponent_emptyCase.{u_1} Y n β hG hs N j hempty).2.2.2.2.2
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

end HodgeAtoms.HilbertGraph
