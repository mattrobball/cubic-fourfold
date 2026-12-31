module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists

/-! # The open and closed substack on an open and closed set of points -/

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

/-- An open and closed set `Z` of points of a separated Deligne–Mumford stack `N` of finite type is the set of
points of an open and closed substack: an object of `N` over `T` comes from the substack exactly when all its
points lie in `Z`. -/
theorem exists_clopen_substack_of_points {B : Scheme.{u}} {N : StackOver B} (hN : IsSeparatedDMFiniteType N)
    (Z : Set (StackPoints N.X)) (hZ : IsClopen Z) :
    ∃ (S : StackOver B) (_ : IsSeparatedDMFiniteType S) (σ : StackOver.Hom S N),
      IsClosedImmersion σ.left ∧
      representableOpenImmersion N.X.toSchPseudofunctor S.X.toSchPseudofunctor σ.left ∧
      ∀ (T : Scheme.{u}) (x : N.X.toSchPseudofunctor.obj ⟨op T⟩),
        (∃ y : S.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty ((σ.left.app ⟨op T⟩).toFunctor.obj y ≅ x)) ↔
          ∀ t : T, StackPoints.ofObj x t ∈ Z := by
  let P : N.X.toSchPseudofunctor.ObjectProperty :=
    { prop := fun T x => ∀ t : T.as.unop, StackPoints.ofObj (T := T.as.unop) x t ∈ Z }
  have hiso : P.IsClosedUnderIsomorphisms :=
    ⟨fun T => ⟨fun e hx t => (ofObj_eq_of_iso (T := T.as.unop) e t) ▸ hx t⟩⟩
  have hmap : P.IsClosedUnderMapObj :=
    ⟨fun {_ _ x} hx f t => by
      have h := ofObj_map (X := N.X) f.as.unop x t
      exact h.symm ▸ hx (f.as.unop t)⟩
  obtain ⟨hs, hc, ho⟩ := exists_isStack_isClosedImmersion_of_clopen_loci P (fun T x => by
    have hcont : @Continuous T (StackPoints N.X) _ (StackPoints.instTopologicalSpace N.X) (StackPoints.ofObj x) :=
      ofObj_continuous (X := N.X) x
    refine ⟨⟨_, hZ.isOpen.preimage hcont⟩, hZ.isClosed.preimage hcont, fun V g => ?_⟩
    exact forall_congr' fun v => by
      rw [show StackPoints.ofObj ((N.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) v =
        StackPoints.ofObj x (g v) from ofObj_map g x v]
      rfl)
  let W : ClosedSubstack N.X := ⟨P, hiso, hmap, hs, hc⟩
  refine ⟨W.toStackOver N, isSeparatedDMFiniteType_closedSubstack N hN W, W.inclusionOver N, hc, ho,
    fun T x => ⟨?_, fun h => ⟨⟨x, h⟩, ⟨Iso.refl _⟩⟩⟩⟩
  rintro ⟨y, ⟨e⟩⟩ t
  exact (ofObj_eq_of_iso e t) ▸ y.property t

end HodgeAtoms.Stack
