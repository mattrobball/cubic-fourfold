module
public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.cycle_fiber_iso
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.point_form
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_x
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereSimplicialHomology
import Mathlib.Algebra.Lie.Prod
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Sheaves.Abelian
import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- The fiber of the universal smooth cubic has the standard geometric properties, and its
ambient projection is a closed immersion compatible with the complex structure map. -/
theorem cubicFiberGeometry
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))) :
    let X := cubicFiberX b
    letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    let i := pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left ≫
      pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom
        «def.parameter_space_of_cubics».2.1.ι ≫ universalAmbientProjection
    (i ≫ (standardProjectiveO1 5).1.hom = X.hom) ∧ IsClosedImmersion i ∧
      AlgebraicGeometry.IsIntegral X.left ∧ IsLocallyNoetherian X.left ∧ IsProjective X.hom ∧
      LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) ∧ Smooth X.hom ∧
      SmoothOfRelativeDimension 4 X.hom := by
  obtain ⟨F, hF, hhom, hb⟩ := exists_cubicFormPoint_of_parameterPoint b
  obtain ⟨_, _, _, _, _, _, hSmoothIff, _⟩ :=
    «def.cubic_fourfold.fiber_identification» F hF hhom
  have hsmooth := (hSmoothIff _ hb).2 ⟨b.left, rfl⟩
  obtain ⟨_, i, hi, _, hClosed, hIntegral, hNoetherian, hProjective, _, hFiniteType,
    hSmooth, hDimension⟩ := cubicCycleFiberIso F hF hhom hsmooth b hb
  have hProjection := hi.trans (cubicFiberEmbedding_left b)
  exact ⟨hProjection ▸ Over.w i, hProjection ▸ hClosed, hIntegral, hNoetherian, hProjective, hFiniteType,
    hSmooth, hDimension⟩







end HodgeAtoms
