module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.clopen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.clopen_nodes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.closed_nodes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_lift
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map

/-! # The open and closed substack of the nodes with given distributions of the marks -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The identity of `W`, as an object of the stack of maps to `W`. -/
local notation "idt(" W "," r ")" =>
  (⟨⟨𝟙 W⟩⟩ : (StackOver.X (schemeOverStack (Over.mk r))).toSchPseudofunctor.obj ⟨op W⟩)
/-- The point of the universal curve is a node of a gluing with the numbering `e` of the marks. -/
local notation "Node(" Y "," β "," i₁ "," i₂ "," e "," V "," p ")" =>
  ∃ (δ₁ δ₂ : H₂(Y)) (Q : StackOver S₀) (x : StackOver.Hom Q M(Y,_,δ₁)) (y : StackOver.Hom Q M(Y,_,δ₂))
    (g : StackOver.Hom Q M(Y,_,β)) (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (ν : StackInGroupoids.Hom Q.X (StableMapMarkedCotangentPresentation.U V)),
    G.IsNode V ν ∧ p ∈ Set.range (stackPointsMap ν)
/-- The point `μ` over `W` of the universal curve is the node of a gluing with the numbering `e` of the marks. -/
local notation "NodeAt(" Y "," β "," i₁ "," i₂ "," e "," V "," r "," μ ")" =>
  ∃ (δ₁ δ₂ : H₂(Y)) (x : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,_,δ₁))
    (y : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,_,δ₂)) (g : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,_,β))
    (G : OneNodeCutGluing Y i₁ i₂ e x y g), G.IsNode V μ

/-- **The substack of the nodes with given distributions of the marks.** Let `N` map to the universal curve such that the
geometric points of `N` are the geometric points of the universal curve that are nodes, where each node distributes the marks
by a set and its complement. Then the nodes for one of finitely many given numberings form an open and closed substack. -/
theorem exists_substack_of_nodes {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {k : ℕ}
    {hM : IsDeligneMumford M(Y,k,β).X} (V : StableMapMarkedCotangentPresentation Y k β hM)
    (hU : IsSeparatedDMFiniteType U(V,M(Y,k,β))) {ι : Type} [Finite ι] {m₁ m₂ : ι → ℕ} {j₁ : ∀ I, Fin (m₁ I)}
    {j₂ : ∀ I, Fin (m₂ I)} (e : ∀ I, OneNodeMarks (j₁ I) (j₂ I) ≃ Fin k) {N : StackOver S₀}
    (hN : IsSeparatedDMFiniteType N) (i : StackOver.Hom N U(V,M(Y,k,β)))
    (split : ∀ (K : Type) [Field K] [IsAlgClosed K] (r : Spec (.of K) ⟶ S₀)
      (μ : StackOver.Hom (schemeOverStack (Over.mk r)) U(V,M(Y,k,β))),
      (∃ n, Nonempty (val(i.left,(Spec (.of K)),n) ≅ val(μ.left,(Spec (.of K)),idt((Spec (.of K)),r)))) →
      ∃ J : Set (Fin k), ∀ J' : Set (Fin k), J' = J ∨ J' = Jᶜ → ∀ {n₁ n₂ : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
        (e : OneNodeMarks i₁ i₂ ≃ Fin k), (∀ j, e (.inl j) ∈ J') → (∀ j, e (.inr j) ∉ J') →
        NodeAt(Y,β,i₁,i₂,e,V,r,μ.left))
    (lift : ∀ (K : Type) [Field K] [IsAlgClosed K] (r : Spec (.of K) ⟶ S₀)
      (μ : StackOver.Hom (schemeOverStack (Over.mk r)) U(V,M(Y,k,β))) (I : ι),
      NodeAt(Y,β,(j₁ I),(j₂ I),(e I),V,r,μ.left) →
      ∃ n, Nonempty (val(i.left,(Spec (.of K)),n) ≅ val(μ.left,(Spec (.of K)),idt((Spec (.of K)),r)))) :
    ∃ (S : StackOver S₀) (_ : IsSeparatedDMFiniteType S) (σ : StackOver.Hom S N),
      HodgeAtoms.Stack.IsClosedImmersion σ.left ∧
      representableOpenImmersion N.X.toSchPseudofunctor S.X.toSchPseudofunctor σ.left ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (r : Spec (.of K) ⟶ S₀)
        (μ : StackOver.Hom (schemeOverStack (Over.mk r)) U(V,M(Y,k,β))),
        (∃ y, Nonempty (val(i.left,(Spec (.of K)),val(σ.left,(Spec (.of K)),y)) ≅
          val(μ.left,(Spec (.of K)),idt((Spec (.of K)),r)))) ↔ ∃ I, NodeAt(Y,β,(j₁ I),(j₂ I),(e I),V,r,μ.left) := by
  let Z : Set (StackPoints N.X) := {x | ∃ I, Node(Y,β,(j₁ I),(j₂ I),(e I),V,stackPointsMap i.left x)}
  have hZ : IsClopen Z := isClopen_nodes V hU e i.left fun x => by
    obtain ⟨K, _, _, hK, n, rfl⟩ := x.exists_isAlgClosed_rep
    obtain ⟨r, μ, ⟨t⟩⟩ := exists_schemeOverStack_hom (Q := U(V,M(Y,k,β))) val(i.left,(Spec (.of K)),n)
    obtain ⟨J, hJ⟩ := split K r μ ⟨n, ⟨t.symm⟩⟩
    refine ⟨J, fun J' h n₁ n₂ i₁ i₂ f h₁ h₂ => ?_⟩
    obtain ⟨δ₁, δ₂, x, y, g, G, hG⟩ := hJ J' h i₁ i₂ f h₁ h₂
    exact ⟨δ₁, δ₂, _, x, y, g, G, μ.left, hG, _,
      stackPointsMap_mk_eq_of_iso hK μ.left i.left idt((Spec (.of K)),r) n ⟨t⟩⟩
  obtain ⟨S, hS, σ, cl, op', mem⟩ := exists_clopen_substack_of_points hN Z hZ
  refine ⟨S, hS, σ, cl, op', fun K _ _ r μ => ?_⟩
  have hK : IsSpecOfField (Spec (.of K)) := ⟨.of K, Field.toIsField _, ⟨Iso.refl _⟩⟩
  constructor
  · rintro ⟨y, t⟩
    let n := val(σ.left,(Spec (.of K)),y)
    have pts := stackPointsMap_mk_eq_of_iso hK i.left μ.left n idt((Spec (.of K)),r) t
    obtain ⟨I, hI⟩ : StackPoints.mk ⟨Spec (.of K), hK, n⟩ ∈ Z :=
      StackPoints.ofObj_eq_mk hK n (IsLocalRing.closedPoint K) ▸
        (mem (Spec (.of K)) n).1 ⟨y, ⟨Iso.refl _⟩⟩ (IsLocalRing.closedPoint K)
    obtain ⟨J, hJ⟩ := split K r μ ⟨n, t⟩
    obtain ⟨n₁, n₂, i₁, i₂, f, h₁, h₂⟩ := exists_numbering J
    obtain ⟨r₁, r₂⟩ := range_numbering f J h₁ h₂
    obtain ⟨δ₁, δ₂, x', y', g, G, hG⟩ := hJ J (.inl rfl) i₁ i₂ f h₁ h₂
    have a := nodes_sides_eq hI ⟨δ₁, δ₂, _, x', y', g, G, μ.left, hG, _, pts.symm⟩
    rw [r₁, r₂] at a
    exact ⟨I, hJ _ a _ _ (e I) (fun u => ⟨u, rfl⟩) fun u ⟨u', hu⟩ => Sum.inl_ne_inr ((e I).injective hu)⟩
  · rintro ⟨I, h⟩
    obtain ⟨n, ⟨t⟩⟩ := lift K r μ I h
    obtain ⟨δ₁, δ₂, x, y, g, G, hG⟩ := h
    have hn : StackPoints.mk ⟨Spec (.of K), hK, n⟩ ∈ Z :=
      ⟨I, δ₁, δ₂, _, x, y, g, G, μ.left, hG, _,
        (stackPointsMap_mk_eq_of_iso hK i.left μ.left n idt((Spec (.of K)),r) ⟨t⟩).symm⟩
    obtain ⟨y', ⟨t'⟩⟩ := (mem (Spec (.of K)) n).2 fun z => (StackPoints.ofObj_eq_mk hK n z).symm ▸ hn
    exact ⟨y', ⟨(i.left.app ⟨op (Spec (.of K))⟩).toFunctor.mapIso t' ≪≫ t⟩⟩

end HodgeAtoms
