module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.AlexandrovDiscrete

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

@[blueprint "HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle_pushforward_zero_of_pointFactor"]
theorem imageCycle_pushforward_zero_of_pointFactor
    {K : Type*} [Field K] {V W : Scheme}
    (g : V ⟶ W) [IsProper g]
    (f : (Pline[S[K]]).left ⟶ V) (z : S[K] ⟶ W)
    (hconst : f ≫ g = ProjectiveSpace.toBase (Fin 2) S[K] ≫ z) :
    letI : IsNoetherian (Pline[S[K]]).left :=
      Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S[K])
    (⟨AlgebraicGeometry.AlgebraicCycle.map g (fun x : V => Order.height x)
      (fun y : W => Order.height y) (imageCycle f).1,
      properCycleMap_support g (Category.comp_id g) (imageCycle f)⟩ : oneCycleGroup W) = 0 := by
  let : IsNoetherian (Pline[S[K]]).left :=
    Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S[K])
  apply Subtype.ext
  ext w
  change (∑ᶠ y ∈ g ⁻¹' {w}, (imageCycle f).1 y *
    (AlgebraicCycle.mapCoeff g Order.height Order.height y : ℤ)) = 0
  by_contra hw
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_finsum_mem_ne_zero hw
  have hg : g.residueDegree y ≠ 0 := by
    intro h
    simp [AlgebraicCycle.mapCoeff, h] at hy
  have hcy : (imageCycle f).1 y ≠ 0 := left_ne_zero_of_mul hy
  rw [imageCycle_apply] at hcy
  obtain ⟨x, ⟨hxy, _, hx, _⟩, hfx⟩ := exists_ne_zero_of_finsum_mem_ne_zero hcy
  have hf : f.residueDegree x ≠ 0 := fun h => hfx (by simp [h])
  have hc : (f ≫ g).residueDegree x ≠ 0 := by
    rw [Scheme.Hom.residueDegree_comp, hxy]
    exact mul_ne_zero hg hf
  -- Only the projection of the line is a morphism over K. No structure map on V or W is needed.
  let π : (Pline[S[K]]).left ⟶ S[K] := ProjectiveSpace.toBase (Fin 2) S[K]
  rw [hconst, Scheme.Hom.residueDegree_comp] at hc
  have hπ : π.residueDegree x ≠ 0 := right_ne_zero_of_mul hc
  let : (Pline[S[K]]).left.Over S[K] := ⟨π⟩
  let : S[K].Over S[K] := ⟨𝟙 _⟩
  let : LocallyOfFiniteType ((Pline[S[K]]).left ↘ S[K]) :=
    inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S[K]))
  let : LocallyOfFiniteType (S[K] ↘ S[K]) := inferInstanceAs (LocallyOfFiniteType (𝟙 S[K]))
  let : π.IsOver S[K] := ⟨Category.comp_id π⟩
  have he := TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero K π hπ
  have hz : Order.height (π x) = 0 :=
    Order.height_eq_zero.mpr fun a _ => le_of_eq (Subsingleton.elim _ a)
  exact zero_ne_one (hz.symm.trans (he.trans hx))

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
