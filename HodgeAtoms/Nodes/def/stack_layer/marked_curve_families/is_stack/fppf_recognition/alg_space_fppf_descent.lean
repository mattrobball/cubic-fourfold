module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.alg_space_fppf_descent_refined_cover
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.alg_space_fppf_descent_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.alg_space_fppf_descent_flat_atlas
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.alg_space_fppf_descent_charts

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- Fppf descent of algebraic spaces (Stacks Project, Tag 04SK), in the generic
presheaf form: a presheaf over `T` that is an fppf sheaf and whose pullbacks along
the members of an fppf covering family of `T` are algebraic spaces is itself an
algebraic space. -/
@[blueprint "marked_curve_family_fppf_recognition.alg_space_fppf_descent"]
theorem isAlgebraicSpace_of_fppf_pullbacks {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (π : X ⟶ yoneda.obj T)
    (h : ∀ i, IsAlgebraicSpace (pullback π (yoneda.map (f i)))) :
    IsAlgebraicSpace X := by
  obtain ⟨ι', V, φ, hφ, hsurj, halg⟩ :=
    exists_fppfCover_algebraicSpacePullbacks f hcover X hX π h
  have hΔ : RepresentableDiagonal X :=
    representableDiagonal_of_fppfCover_algebraicSpacePullbacks φ (fun i => (hφ i).1)
      (fun i => (hφ i).2) hsurj X hX π halg
  obtain ⟨W, b, hbF, hbL, hbS⟩ :=
    exists_flatCharts_of_fppfCover_algebraicSpacePullbacks φ (fun i => (hφ i).1)
      (fun i => (hφ i).2) hsurj X π halg
  obtain ⟨V0, a0, ha0⟩ :=
    exists_etaleAtlas_of_flatCharts_representableDiagonal hX hΔ b hbF hbL hbS
  exact ⟨hX, hΔ, V0, a0, ha0⟩

end HodgeAtoms.Stack
