module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Transport the second Cartesian square and all sections to the
specified apex of the first square of a common curve presentation. -/
theorem bigJFixed_single_apex {V W U U' M M' Q : StackInGroupoids.{0}}
    {π : St U ⟶ St M} {π' : St U' ⟶ St M'} {x : St Q ⟶ St M} {x' : St Q ⟶ St M'}
    {p : St V ⟶ St Q} {l : St V ⟶ St U} {p₀ : St W ⟶ St Q} {l₀ : St W ⟶ St U}
    {r₀ : St W ⟶ St U'}
    (sl : TwoCartesianSquareAt π x l p) (sl₀ : TwoCartesianSquareAt π x l₀ p₀)
    (sr₀ : TwoCartesianSquareAt π' x' r₀ p₀) :
    ∃ (a : St V ⟶ St W) (_ : a ≫ l₀ ≅ l),
      Nonempty (TwoCartesianSquareAt π' x' (a ≫ r₀) p) ∧
      ∀ (s : St Q ⟶ St W) (_ : 𝟙 (St Q) ≅ s ≫ p₀),
        ∃ (t : St Q ⟶ St V) (_ : 𝟙 (St Q) ≅ t ≫ p), Nonempty (t ≫ a ≅ s) := by
  obtain ⟨a,ha,⟨i,hi⟩,j,hj⟩ := exists_apex_equivalence_both_edges
    (A := V) (A' := W) (B := U) (C := Q) (D := M)
    (isTwoCartesian_of_squareAt sl) (isTwoCartesian_of_squareAt sl₀)
  obtain ⟨ip⟩ := nonempty_iso_of_modification_isIso i hi
  obtain ⟨il⟩ := nonempty_iso_of_modification_isIso j hj
  have h (b : LocallyDiscrete Scheme.{0}ᵒᵖ) : (a.app b).toFunctor.IsEquivalence := ha b.as
  refine ⟨a,il,?_,?_⟩
  · have hs := twoCartesianSquareAt_of_fiberwiseEquiv_comp (U₁ := V) (U₂ := W) (M := Q) p p₀ a h ip
    have hc := isTwoCartesian_paste_left (A := W) (B := U') (C := Q) (D := M')
      (A' := V) (C' := Q) (bottom' := x') (isTwoCartesian_of_squareAt sr₀)
      (isTwoCartesian_of_squareAt hs) rfl (Category.id_comp (obj := StackInGroupoids.{0}) x').symm
    obtain ⟨_,hq⟩ := exists_twoCartesianCell hc
    obtain ⟨sq,he,hf,hg,_⟩ := hq.exists_square
    exact ⟨TwoCartesianSquareAt.mk sq he hf hg⟩
  · intro s d
    let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence a
    let t := s ≫ E.inv
    let u : t ≫ a ≅ s := (α_ s E.inv a) ≪≫ whiskerLeftIso s E.counit ≪≫ (ρ_ s)
    exact ⟨t,d ≪≫ whiskerRightIso u.symm p₀ ≪≫ (α_ t a p₀) ≪≫ whiskerLeftIso t ip,⟨u⟩⟩
end HodgeAtoms.Stack
