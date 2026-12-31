module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import Mathlib.AlgebraicGeometry.AffineScheme

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- From the point-indexed affine nodal scheme chart property of a morphism of stacks,
extract a finite family of charts covering an affine test scheme: finitely many affine
chart bases étale over the test scheme, jointly surjective. -/
theorem exists_finite_affine_nodal_chart_cover {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (hf : hasAffineNodalSchemeCharts f)
    {T : Scheme.{u}} [IsAffine T]
    (a : StackInGroupoids.Hom (schemeStack T) S) :
    ∃ (F : Finset T) (U : T → NodalSchemeChart f) (r : ∀ x : T, (U x).base ⟶ T),
      (∀ x : T, IsAffine (U x).base) ∧
      (∀ x : T, Etale (r x)) ∧
      (∀ x : T, ∃ y : (U x).base, r x y = x) ∧
      (∀ x : T, Nonempty (Cell(schemeStack (U x).base, S; (schemeStackMap (r x)).vcomp a,
        (U x).toBase))) ∧
      (∀ x : T, ∃ j : T, j ∈ F ∧ ∃ y : (U j).base, r j y = x) := by
  classical
  have h : ∀ x : T, ∃ (U : NodalSchemeChart f) (r : U.base ⟶ T),
      IsAffine U.base ∧ Etale r ∧ (∃ y : U.base, r y = x) ∧
      Nonempty (Cell(schemeStack U.base, S; (schemeStackMap r).vcomp a, U.toBase)) :=
    fun x => (hasAffineNodalSchemeCharts_iff f).mp hf T a x
  choose U r hAff hEt hy hCell using h
  have hUo : ∀ x : T, IsOpen (Set.range ⇑(r x)) := by
    intro x
    have hopen := Stacks.AlgebraicGeometry.isOpenMap_of_etale (r x) (hEt x)
    have himg : IsOpen ((r x) '' Set.univ) := hopen Set.univ isOpen_univ
    rwa [Set.image_univ] at himg
  have hsU : Set.univ ⊆ ⋃ x : T, Set.range ⇑(r x) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Set.mem_range.mpr ⟨(hy x).choose, (hy x).choose_spec⟩⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : T => Set.range ⇑(r x)) hUo hsU
  refine ⟨F, U, r, hAff, hEt, fun x => ⟨(hy x).choose, (hy x).choose_spec⟩, hCell,
    fun x => ?_⟩
  have hx : x ∈ ⋃ j ∈ F, Set.range ⇑(r j) := hF (Set.mem_univ x)
  obtain ⟨j, hjF, hjx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨y, hy⟩ := Set.mem_range.mp hjx
  exact ⟨j, hjF, ⟨y, hy⟩⟩

end HodgeAtoms.Stack
