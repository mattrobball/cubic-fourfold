module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.RelativeDimension
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase

import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeDimensionChart
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.Topology.Dimension.Krull

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.StacksBridge

namespace HodgeAtoms.Stack

universe u

/-- The restriction to a big fppf site of a proper algebraic space over the spectrum of a
field which has an étale atlas by a scheme of dimension one has relative
dimension at most one. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.space_scheme.rel_dim_le_one"]
theorem normalizationGenericFibre_space_scheme_rel_dim_le_one
    (L : CommRingCat.{u}) [Field L]
    (P : SchemePresheaf.{u}) (hP : IsAlgebraicSpace P)
    (q : P ⟶ yoneda.obj (Spec L)) (hq : IsProperHom q)
    (U : Scheme.{u})
    (p : yoneda.obj U ⟶ P) (hp : Spaces.EtaleAtlas p)
    (hUdim : topologicalKrullDim U = 1)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec L))
    (hU : B.Contains U) :
    Stacks.AlgebraicGeometry.Space.HasRelativeDimensionLE 1 B (Spec L) hS
      (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec L) hS
        (spaceRestriction B (Spec L) hS P q).toFunctor) := by
  let S := Spec L
  let T := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let F := (spaceRestriction B S hS P q).toFunctor
  let f := Stacks.AlgebraicGeometry.Space.toYonedaId B S hS F
  let π : EtalePresentation P := ⟨U, p, hp⟩
  have hF := isAlgebraicSpace_spaceRestriction B S hS P hP q π hU
  obtain ⟨V, s, e, _, hV⟩ := exists_chart_spaceRestriction B S hS P q π hU
  let a : yoneda.obj V ⟶ F := yonedaEquiv.symm s
  -- Restrict the given atlas, so the source chart still has dimension one.
  have ha := hV _ π.isEtaleAtlas.etale
  have hsur := (Stacks.AlgebraicGeometry.Space.surjective_iff_surjective_pointsMap B S hS F hF V a).mp
    (hV _ π.isEtaleAtlas.surjective)
  intro x
  obtain ⟨y, rfl⟩ := hsur x
  let v := Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS V y
  let W : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))
  let h : V ⟶ W := yoneda.preimage (a ≫ f)
  have hc : yoneda.map h ≫ 𝟙 (yoneda.obj W) = a ≫ f :=
    (Category.comp_id _).trans (yoneda.map_preimage _)
  let g := T.map h
  have hbound : Stacks.topologicalKrullDimAt (g.fiber (g v)) (g.asFiber v) ≤ 1 := by
    calc
      _ ≤ topologicalKrullDim (g.fiber (g v)) :=
        Stacks.topologicalKrullDimAt_le_topologicalKrullDim _
      _ = topologicalKrullDim (g ⁻¹' {g v}) :=
        IsHomeomorph.topologicalKrullDim_eq _ (g.fiberHomeo (g v)).isHomeomorph
      _ ≤ topologicalKrullDim (T.obj V) := topologicalKrullDim_subspace_le _ _
      _ = topologicalKrullDim U :=
        IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph
      _ = 1 := hUdim
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
    (Stacks.topologicalKrullDimAt_ne_bot (g.asFiber v))
  have hdle : d ≤ (1 : ℕ∞) := WithBot.coe_le_coe.mp (hd.le.trans hbound)
  have hdne : d ≠ ⊤ := (lt_of_le_of_lt hdle (by simp)).ne
  refine ⟨d.toNat, by simpa using ENat.toNat_le_toNat hdle (by simp), ?_⟩
  have hdim := (Stacks.AlgebraicGeometry.Space.hasRelativeDimensionAt_pointsMap_iff B S hS d f V W a (𝟙 _) h ha
    (Stacks.AlgebraicGeometry.Space.presheaf_etale_id B S hS W) hc v).mpr hd.symm
  rw [ENat.coe_toNat hdne]
  simpa only [v, Equiv.symm_apply_apply] using hdim

end HodgeAtoms.Stack
