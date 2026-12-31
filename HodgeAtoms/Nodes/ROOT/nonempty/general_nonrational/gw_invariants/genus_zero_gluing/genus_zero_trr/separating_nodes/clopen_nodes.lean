module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.closed_nodes
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.component_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

/-! # The nodes with one of several distributions of the marks are open and closed among all nodes -/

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

/-- Every set of marks is the set of marks on the first piece for some numbering of the marks on two pieces. -/
theorem exists_numbering {k : ℕ} (J : Set (Fin k)) :
    ∃ (n₁ n₂ : ℕ) (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k),
      (∀ u, e (.inl u) ∈ J) ∧ ∀ u, e (.inr u) ∉ J := by
  classical
  let a := (finSuccAboveEquiv (0 : Fin (Nat.card J + 1))).symm.trans (Finite.equivFin J).symm
  let b := (finSuccAboveEquiv (0 : Fin (Nat.card (Jᶜ : Set (Fin k)) + 1))).symm.trans
    (Finite.equivFin (Jᶜ : Set (Fin k))).symm
  exact ⟨_, _, 0, 0, (Equiv.sumCongr a b).trans (Equiv.Set.sumCompl J), fun u => (a u).2, fun u => (b u).2⟩

/-- The marks on the two pieces, if they are given by a set and its complement. -/
theorem range_numbering {X Z : Type} {k : ℕ} (e : X ⊕ Z ≃ Fin k) (J : Set (Fin k)) (h₁ : ∀ u, e (.inl u) ∈ J)
    (h₂ : ∀ u, e (.inr u) ∉ J) : (Set.range fun u => e (.inl u)) = J ∧ (Set.range fun u => e (.inr u)) = Jᶜ := by
  constructor
  · ext z
    refine ⟨fun ⟨u, hu⟩ => hu ▸ h₁ u, fun hz => ?_⟩
    obtain ⟨u | u, rfl⟩ := e.surjective z
    · exact ⟨u, rfl⟩
    · exact absurd hz (h₂ u)
  · ext z
    refine ⟨fun ⟨u, hu⟩ => hu ▸ h₂ u, fun hz => ?_⟩
    obtain ⟨u | u, rfl⟩ := e.surjective z
    · exact absurd (h₁ u) hz
    · exact ⟨u, rfl⟩

/-- **Nodes with given distributions of the marks are open and closed.** Let `N` map to the universal curve such that each
of its points is a node whose marks are distributed by a set and its complement. Then the points of `N` that are nodes for
one of finitely many given numberings form an open and closed set. -/
theorem isClopen_nodes {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {k : ℕ} {hM : IsDeligneMumford M(Y,k,β).X}
    (V : StableMapMarkedCotangentPresentation Y k β hM) (hU : IsSeparatedDMFiniteType U(V,M(Y,k,β)))
    {ι : Type} [Finite ι] {m₁ m₂ : ι → ℕ} {j₁ : ∀ I, Fin (m₁ I)} {j₂ : ∀ I, Fin (m₂ I)}
    (e : ∀ I, OneNodeMarks (j₁ I) (j₂ I) ≃ Fin k) {N : StackInGroupoids.{0}} (i : StackInGroupoids.Hom N V.U)
    (cov : ∀ x : StackPoints N, ∃ J : Set (Fin k), ∀ J' : Set (Fin k), J' = J ∨ J' = Jᶜ →
      ∀ {n₁ n₂ : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k),
      (∀ j, e (.inl j) ∈ J') → (∀ j, e (.inr j) ∉ J') → Node(Y,β,i₁,i₂,e,V,stackPointsMap i x)) :
    @IsClopen _ (StackPoints.instTopologicalSpace N)
      {x | ∃ I, Node(Y,β,(j₁ I),(j₂ I),(e I),V,stackPointsMap i x)} := by
  choose n₁ n₂ i₁ i₂ f hf hf' using fun J : Set (Fin k) => exists_numbering J
  let _ := StackPoints.instTopologicalSpace N
  let _ := StackPoints.instTopologicalSpace V.U
  let q : StackPoints N → StackPoints V.U := stackPointsMap i
  have hi : Continuous q := continuous_stackPointsMap i
  have cl {n₁ n₂ : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} (e : OneNodeMarks i₁ i₂ ≃ Fin k) :
      IsClosed (q ⁻¹' {p : StackPoints V.U | Node(Y,β,i₁,i₂,e,V,p)}) := by
    have h := isClosed_nodes e V hU
    rw [dmFiniteTypeProperStacks_pointsTopology] at h
    exact IsClosed.preimage hi h
  -- the sets that are not one of the given distributions
  let B := {J : Set (Fin k) // ¬ ∃ I, (Set.range fun u => e I (.inl u)) = J ∨ (Set.range fun u => e I (.inl u)) = Jᶜ}
  let G : Set (StackPoints N) := {x | ∃ I, Node(Y,β,(j₁ I),(j₂ I),(e I),V,q x)}
  have good : G = ⋃ I, q ⁻¹' {p : StackPoints V.U | Node(Y,β,(j₁ I),(j₂ I),(e I),V,p)} := by
    ext x
    exact ⟨fun h => Set.mem_iUnion.2 h, fun h => Set.mem_iUnion.1 h⟩
  have bad : Gᶜ = ⋃ J : B, q ⁻¹' {p : StackPoints V.U | Node(Y,β,(i₁ J.1),(i₂ J.1),(f J.1),V,p)} := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨J, hJ⟩ := cov x
      refine ⟨⟨J, fun ⟨I, hI⟩ => hx ⟨I, ?_⟩⟩, hJ J (.inl rfl) (i₁ J) (i₂ J) (f J) (hf J) (hf' J)⟩
      refine hJ _ hI (j₁ I) (j₂ I) (e I) (fun u => ⟨u, rfl⟩) ?_
      rintro u ⟨u', hu⟩
      exact Sum.inl_ne_inr ((e I).injective hu)
    · rintro ⟨⟨J, hJ⟩, h⟩ ⟨I, h'⟩
      obtain ⟨r₁, r₂⟩ := range_numbering (f J) J (hf J) (hf' J)
      refine hJ ⟨I, ?_⟩
      have a := nodes_sides_eq h' h
      rw [r₁, r₂] at a
      exact a
  change IsClopen G
  refine ⟨?_, isClosed_compl_iff.1 ?_⟩
  · rw [good]
    exact isClosed_iUnion_of_finite fun I => cl (e I)
  · rw [bad]
    exact isClosed_iUnion_of_finite fun J : B => cl (f J.1)

end HodgeAtoms
