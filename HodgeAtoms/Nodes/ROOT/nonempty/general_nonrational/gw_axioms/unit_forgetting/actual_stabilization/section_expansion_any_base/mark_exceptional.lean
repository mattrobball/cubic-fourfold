module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.Data.Set.Card
import Mathlib.Topology.NoetherianSpace
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.projective_line_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_attachment
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Over a smooth point a projective-line fibre of a contraction is a rational
component attached at exactly one point. -/
theorem marked_exceptional_component {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [IsNoetherian X] (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [PrestableFamily f] [PrestableFamily g] (r : X ⟶ Y) (hr : r ≫ g = f)
    (d : Spec (.of K) ⟶ Y) (hd : d ≫ g = 𝟙 _)
    (l : projectiveLine K ⟶ X) (hl : IsPullback l (projectiveLine K ↘ Spec (.of K)) r d)
    (hs : d (IsLocalRing.closedPoint K) ∈ g.smoothLocus)
    (hp : IsClosed ({d (IsLocalRing.closedPoint K)} : Set Y))
    (hi : IsIso (pullback.snd r
      (Scheme.Opens.ι (⟨{d (IsLocalRing.closedPoint K)}ᶜ, hp.isOpen_compl⟩ : Y.Opens)))) :
    let E := r ⁻¹' ({d (IsLocalRing.closedPoint K)} : Set Y)
    ∃ hE : E ∈ irreducibleComponents X,
      let e := X.irreducibleComponentι E hE
      (∃ u : X.irreducibleComponent E hE ≅ projectiveLine K,
        u.hom ≫ (projectiveLine K ↘ Spec (.of K)) = e ≫ f) ∧
      e ≫ r = e ≫ f ≫ d ∧
      (E ∩ ⋃ Z : {Z : Set X // Z ∈ irreducibleComponents X ∧ Z ≠ E}, Z.1).ncard = 1 := by
  have : IsReduced X := isReduced_of_prestableFamily_field K f
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton (f := f)
  have : IsClosedImmersion d := d.isClosedImmersion_of_comp_eq_id hd
  have : IsSeparated (r ≫ g) := by rw [hr]; infer_instance
  have : IsSeparated r := IsSeparated.of_comp r g
  have hx := (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily f).1
  have hy := (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily g).1
  have : Nontrivial Y := TauCeti.nontrivial_of_topologicalKrullDim_pos (by rw [hy]; exact zero_lt_one)
  obtain ⟨hE, hu, he⟩ := projectiveLine_fibre_component hx r g d hd l hl
  refine ⟨hE, ?_, ?_, attachment_ncard_one_of_smooth r g _ hp hs hi hE rfl⟩
  · rw [← hr]
    exact hu
  · rw [← hr, Category.assoc r]
    exact he

end HodgeAtoms.Stack
