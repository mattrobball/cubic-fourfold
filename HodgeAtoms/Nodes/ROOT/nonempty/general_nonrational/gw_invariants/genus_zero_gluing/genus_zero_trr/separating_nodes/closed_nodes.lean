module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.common_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.cut_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.sides
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.splittings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_match
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.boundary_exists.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api

/-! # The nodes with a given distribution of the marks -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The point of the universal curve is a node of a gluing with the numbering `e` of the marks. -/
local notation "Node(" Y "," β "," i₁ "," i₂ "," e "," V "," p ")" =>
  ∃ (δ₁ δ₂ : H₂(Y)) (Q : StackOver S₀) (x : StackOver.Hom Q M(Y,_,δ₁)) (y : StackOver.Hom Q M(Y,_,δ₂))
    (g : StackOver.Hom Q M(Y,_,β)) (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (ν : StackInGroupoids.Hom Q.X (StableMapMarkedCotangentPresentation.U V)),
    G.IsNode V ν ∧ p ∈ Set.range (stackPointsMap ν)

/-- **The nodes with a given distribution of the marks form a closed set** in the universal curve. -/
theorem isClosed_nodes {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    (e : OneNodeMarks i₁ i₂ ≃ Fin k) {hM : IsDeligneMumford M(Y,k,β).X}
    (V : StableMapMarkedCotangentPresentation Y k β hM) (hU : IsSeparatedDMFiniteType U(V,M(Y,k,β))) :
    @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology V.U) {p | Node(Y,β,i₁,i₂,e,V,p)} := by
  let D := {δ | δ ∈ projectiveEffectiveCurveHomology Y.over ∧ β - δ ∈ projectiveEffectiveCurveHomology Y.over}
  have fin : D.Finite := effective_splittings_finite Y β
  have hC (δ : H₂(Y)) : Nonempty (OneNodeCut Y δ (β - δ) β i₁ i₂ e) :=
    oneNodeCut_exists Y δ (β - δ) β (add_sub_cancel δ β) i₁ i₂ e
  let C := fun δ => (hC δ).some
  choose ν hν using fun δ => (C δ).glue.exists_isNode V
  have key : {p | Node(Y,β,i₁,i₂,e,V,p)} = ⋃ δ ∈ D, Set.range (stackPointsMap (ν δ)) := by
    ext p
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨δ₁, δ₂, Q, x, y, g, G, μ, h, q, rfl⟩
      obtain ⟨⟨S, hS, z⟩, rfl⟩ := StackPoints.exists_rep q
      have : Nonempty S := by
        obtain ⟨K, hK, ⟨t⟩⟩ := id hS
        let _ : Field K := hK.toField
        exact ⟨t.inv (IsLocalRing.closedPoint K)⟩
      have hδ : δ₁ + δ₂ = β := G.class_add S z
      obtain rfl : δ₂ = β - δ₁ := eq_sub_of_add_eq' hδ
      have a₁ := (effective_and_stable_of_points Y ⟨stackPointsMap x.left (StackPoints.mk ⟨S, hS, z⟩)⟩).1
      have a₂ := (effective_and_stable_of_points Y ⟨stackPointsMap y.left (StackPoints.mk ⟨S, hS, z⟩)⟩).1
      obtain ⟨q, ⟨t⟩⟩ := (C δ₁).exists_point_of_gluing (hν δ₁) h S z
      refine ⟨δ₁, ⟨a₁, a₂⟩, StackPoints.mk ⟨S, hS, q⟩, ?_⟩
      refine (stackPointsMap_mk (ν δ₁) S hS q).trans (Eq.trans ?_ (stackPointsMap_mk μ S hS z).symm)
      exact StackPoints.mk_eq_of_pullback_iso hS hS hS (𝟙 S) (𝟙 S)
        ((V.U.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso t)
    · rintro ⟨δ, -, h⟩
      exact ⟨δ, β - δ, _, _, _, _, (C δ).glue, ν δ, hν δ, h⟩
  rw [key]
  let _ := dmFiniteTypeProperStacks.pointsTopology V.U
  exact fin.isClosed_biUnion fun δ _ => (C δ).isClosed_range_node hU (hν δ)

/-- **A node distributes the marks in one way.** If a point of the universal curve is a node for two numberings of the
marks, then the marks on the first piece for one numbering are the marks on the first or on the second piece for the
other. -/
theorem nodes_sides_eq {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n₁ n₂ n₁' n₂' k : ℕ} {i₁ : Fin n₁}
    {i₂ : Fin n₂} {i₁' : Fin n₁'} {i₂' : Fin n₂'} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {e' : OneNodeMarks i₁' i₂' ≃ Fin k}
    {hM : IsDeligneMumford M(Y,k,β).X} {V : StableMapMarkedCotangentPresentation Y k β hM} {p : StackPoints V.U}
    (h : Node(Y,β,i₁,i₂,e,V,p)) (h' : Node(Y,β,i₁',i₂',e',V,p)) :
    (Set.range fun u => e (.inl u)) = (Set.range fun u => e' (.inl u)) ∨
      (Set.range fun u => e (.inl u)) = Set.range fun u => e' (.inr u) := by
  obtain ⟨_, _, _, _, _, _, _, ν, n, r⟩ := h
  obtain ⟨_, _, _, _, _, _, _, ν', n', r'⟩ := h'
  obtain ⟨K, _, _, z, z', i⟩ := exists_common_object ν ν' r r'
  exact n.sides_eq n' K z z' i

end HodgeAtoms
