module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Restriction

import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import TauCeti.AlgebraicTopology.Singular.Subspace
import TauCeti.Algebra.Homology.ModuleCat.Exact
import Mathlib.Order.Zorn
import StacksFrontier.Data.Nat.AntidiagonalFinite
import Mathlib.Data.Finset.Powerset

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

-- A directed union can be built by taking nonempty chain unions. First
-- replace the indexing family by a monotone family on finite subsets.
private theorem chainToDirected {B : Type} (P : Set B → Prop)
    (hc : ∀ {I : Type} [Nonempty I] (V : I → Set B),
      (∀ i j, V i ⊆ V j ∨ V j ⊆ V i) → (∀ i, P (V i)) → P (⋃ i, V i))
    {J : Type} [Nonempty J] (U : J → Set B) (hd : Directed (· ⊆ ·) U)
    (hp : ∀ j, P (U j)) : P (⋃ j, U j) := by
  classical
  have step (s : Finset J) (g : ∀ t ⊂ s, J) :
      ∃ j, (∀ i ∈ s, U i ⊆ U j) ∧ (∀ t h, U (g t h) ⊆ U j) := by
    obtain ⟨a, ha⟩ := hd.finset_le s
    obtain ⟨b, hb⟩ := hd.finite_le
      (fun t : s.ssubsets => g t (Finset.mem_ssubsets.mp t.property))
    obtain ⟨j, haj, hbj⟩ := hd a b
    exact ⟨j, fun i hi => (ha i hi).trans haj, fun t h =>
      (hb ⟨t, Finset.mem_ssubsets.mpr h⟩).trans hbj⟩
  choose G hG using step
  let g := Finset.strongInduction (p := fun _ : Finset J => J) G
  have hg (s : Finset J) : (∀ i ∈ s, U i ⊆ U (g s)) ∧
      (∀ t ⊂ s, U (g t) ⊆ U (g s)) := by
    rw [show g s = G s (fun t _ => g t) from Finset.strongInduction_eq G s]
    exact hG s _
  let W (S : Set J) (t : Finset J) : Set B :=
    ⋃ s : Finset J, ⋃ (_ : (s : Set J) ⊆ S ∪ ↑t), U (g s)
  have mono {S T : Set J} {t u : Finset J} (h : S ∪ (t : Set J) ⊆ T ∪ ↑u) :
      W S t ⊆ W T u := by
    intro x hx
    obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨s, hs.trans h, hx⟩
  let F : Set (Set J) := {S | ∀ t, P (W S t)}
  have h0 : ∅ ∈ F := by
    intro t
    have e : W ∅ t = U (g t) := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp hx
        by_cases he : s = t
        · subst s; exact hx
        exact (hg t).2 s (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun i hi => (hs hi).resolve_left (fun h => h), he⟩) hx
      · exact fun x hx => Set.mem_iUnion₂.mpr ⟨t, fun _ h => Or.inr h, hx⟩
    rw [e]
    exact hp _
  have bound (c : Set (Set J)) (hs : c ⊆ F) (h : IsChain (· ⊆ ·) c) (hn : c.Nonempty) :
      ∃ S ∈ F, ∀ T ∈ c, T ⊆ S := by
    refine ⟨⋃₀ c, ?_, fun _ ht => Set.subset_sUnion_of_mem ht⟩
    intro t
    let := hn.to_subtype
    have e : W (⋃₀ c) t = ⋃ a : c, W a t := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨s, hst, hx⟩ := Set.mem_iUnion₂.mp hx
        have hsub : (↑(s \ t) : Set J) ⊆ ⋃₀ c := by
          intro i hi
          obtain ⟨hi, ht⟩ := Finset.mem_sdiff.mp hi
          exact (hst hi).resolve_right ht
        obtain ⟨a, ha, hsa⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion
          hn h.directedOn (s \ t).finite_toSet hsub
        refine Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Set.mem_iUnion₂.mpr ⟨s, ?_, hx⟩⟩
        intro i hi
        exact Classical.or_iff_not_imp_right.mpr fun ht => hsa (Finset.mem_sdiff.mpr ⟨hi, ht⟩)
      · exact Set.iUnion_subset fun a => mono (Set.union_subset_union_left _
          (Set.subset_sUnion_of_mem a.property))
    rw [e]
    apply hc _ _ (fun a => hs a.property t)
    intro a b
    exact (h.total a.property b.property).imp
      (fun hab => mono (Set.union_subset_union_left _ hab))
      (fun hba => mono (Set.union_subset_union_left _ hba))
  obtain ⟨M, _, hM, hmax⟩ := zorn_subset_nonempty F bound ∅ h0
  have hall : ∀ i, i ∈ M := by
    intro i
    have hi : insert i M ∈ F := by
      intro t
      have he : insert i M ∪ (t : Set J) = M ∪ ↑(insert i t) := by
        ext j
        simp only [Set.mem_union, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_insert]
        tauto
      have hw : W (insert i M) t = W M (insert i t) :=
        Set.Subset.antisymm (mono he.le) (mono he.ge)
      rw [hw]
      exact hM _
    exact hmax hi (Set.subset_insert i M) (Set.mem_insert i M)
  have e : (⋃ j, U j) = W M ∅ := by
    apply Set.Subset.antisymm
    · apply Set.iUnion_subset
      intro j x hx
      exact Set.mem_iUnion₂.mpr ⟨{j}, fun i _ => Or.inl (hall i),
        (hg {j}).1 j (Finset.mem_singleton.mpr rfl) hx⟩
    · intro x hx
      obtain ⟨s, _, hx⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨g s, hx⟩
  rw [e]
  exact hM _

-- Work with ambient cochains throughout. Equality on W means equality
-- after restriction. This lets us extend a difference by a global cycle.
private theorem gluePrimitive {B : Type} [TopologicalSpace B]
    {A E : Type} [AddCommGroup A] [AddCommGroup E]
    {L M : Set B → Type} [∀ S, AddCommGroup (L S)] [∀ S, AddCommGroup (M S)]
    (r : ∀ S, A →+ L S) (s : ∀ S, E →+ M S) (D : A →+ E)
    (down : ∀ {S T : Set B}, S ⊆ T → ∀ a b, r T a = r T b → r S a = r S b)
    (down' : ∀ {S T : Set B}, S ⊆ T → ∀ a b, s T a = s T b → s S a = s S b)
    (comm : ∀ S a b, r S a = r S b → s S (D a) = s S (D b))
    (glue : ∀ {K : Type} [Nonempty K] (W : K → Set B) (a : K → A),
      (∀ i j, W i ⊆ W j ∧ r (W i) (a i) = r (W i) (a j) ∨
        W j ⊆ W i ∧ r (W j) (a j) = r (W j) (a i)) →
      ∃ b, ∀ i, r (W i) b = r (W i) (a i))
    (sep : ∀ {K : Type} [Nonempty K] (W : K → Set B), (∀ i, IsOpen (W i)) →
      (∀ i j, W i ⊆ W j ∨ W j ⊆ W i) → ∀ a b, (∀ i, s (W i) a = s (W i) b) →
      s (⋃ i, W i) a = s (⋃ i, W i) b)
    {I : Type} [Nonempty I] (V : I → Set B) (ho : ∀ i, IsOpen (V i))
    (ht : ∀ i j, V i ⊆ V j ∨ V j ⊆ V i)
    (extend : ∀ (T : Set I) (_ : T.Nonempty) (a : A),
      s (⋃ i : T, V i) (D a) = 0 → ∃ b, D b = 0 ∧ r (⋃ i : T, V i) b = r (⋃ i : T, V i) a)
    (x : E) (loc : ∀ i, ∃ a, s (V i) (D a) = s (V i) x) :
    ∃ a, s (⋃ i, V i) (D a) = s (⋃ i, V i) x := by
  classical
  let W (T : Set I) := ⋃ i : T, V i
  have mono {T U : Set I} (h : T ⊆ U) : W T ⊆ W U :=
    Set.iUnion_subset fun i => Set.subset_iUnion (fun j : U => V j) ⟨i, h i.property⟩
  have incl {T : Set I} {i : I} (hi : i ∈ T) : V i ⊆ W T :=
    Set.subset_iUnion (fun j : T => V j) ⟨i, hi⟩
  have solve (T : Set I) (hn : T.Nonempty) (a : A)
      (h : ∀ i ∈ T, s (V i) (D a) = s (V i) x) : s (W T) (D a) = s (W T) x := by
    let := hn.to_subtype
    exact sep (fun i : T => V i) (fun i => ho i) (fun i j => ht i j) _ _
      (fun i => h i i.property)
  let P := {p : Set I × A // p.1.Nonempty ∧ s (W p.1) (D p.2) = s (W p.1) x}
  let R (a b : P) := a.val.1 ⊆ b.val.1 ∧
    r (W a.val.1) a.val.2 = r (W a.val.1) b.val.2
  have init : Nonempty P := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨a, ha⟩ := loc i
    have hn : ({i} : Set I).Nonempty := ⟨i, Set.mem_singleton i⟩
    refine ⟨⟨({i}, a), hn, solve _ hn a ?_⟩⟩
    intro j hj
    rwa [Set.mem_singleton_iff.mp hj]
  have trans : ∀ {a b c}, R a b → R b c → R a c :=
    fun h k => ⟨h.1.trans k.1, h.2.trans (down (mono h.1) _ _ k.2)⟩
  have bound (c : Set P) (hc : IsChain R c) (hn : c.Nonempty) :
      ∃ b, ∀ a ∈ c, R a b := by
    let := hn.to_subtype
    let T := ⋃ a : c, a.val.val.1
    have sub (a : c) : a.val.val.1 ⊆ T := Set.subset_iUnion (fun b : c => b.val.val.1) a
    obtain ⟨a₀⟩ := hn.to_subtype
    obtain ⟨i, hi⟩ := a₀.val.property.1
    have hT : T.Nonempty := ⟨i, sub a₀ hi⟩
    have aux (a b : c) : R a.val b.val ∨ R b.val a.val := by
      by_cases e : a.val = b.val
      · rw [e]; exact Or.inl ⟨Set.Subset.rfl, rfl⟩
      exact hc a.property b.property e
    obtain ⟨b, hb⟩ := glue (fun a : c => W a.val.val.1) (fun a => a.val.val.2)
      (fun a b => (aux a b).imp (fun h => ⟨mono h.1, h.2⟩) (fun h => ⟨mono h.1, h.2⟩))
    have hsol : s (W T) (D b) = s (W T) x := by
      apply solve _ hT
      intro j hj
      obtain ⟨a, hja⟩ := Set.mem_iUnion.mp hj
      exact down' (incl hja) _ _ ((comm _ _ _ (hb a)).trans a.val.property.2)
    exact ⟨⟨(T,b), hT,hsol⟩, fun a ha => ⟨sub ⟨a,ha⟩, (hb ⟨a,ha⟩).symm⟩⟩
  obtain ⟨⟨⟨T,a⟩, hT, ha⟩, hm⟩ := exists_maximal_of_nonempty_chains_bounded bound trans
  refine ⟨a, sep V ho ht _ _ ?_⟩
  intro i
  by_cases hi : V i ⊆ W T
  · exact down' hi _ _ ha
  have hle : W T ⊆ V i := Set.iUnion_subset fun j =>
    (ht j i).resolve_right (fun h => hi (h.trans (incl j.property)))
  obtain ⟨b, hb⟩ := loc i
  have he : s (W T) (D (b - a)) = 0 := by
    rw [map_sub, map_sub, down' hle _ _ hb, ha, sub_self]
  obtain ⟨z, hz, hez⟩ := extend T hT _ he
  have heq : r (W T) a = r (W T) (b - z) := by
    rw [map_sub, hez, map_sub, sub_sub_cancel]
  have hn : (insert i T).Nonempty := ⟨i, Set.mem_insert _ _⟩
  have hs : s (W (insert i T)) (D (b - z)) = s (W (insert i T)) x := by
    rw [map_sub, hz, sub_zero]
    apply down' _ _ _ hb
    apply Set.iUnion_subset
    intro j
    rcases Set.mem_insert_iff.mp j.property with hj | hj
    · rw [hj]
    exact (incl hj).trans hle
  have hiT : i ∈ T := (hm ⟨(insert i T, b - z), hn, hs⟩
    ⟨Set.subset_insert _ _, heq⟩).1 (Set.mem_insert _ _)
  exact down' (incl hiT) _ _ ha

private theorem directedExact {B : Type} [TopologicalSpace B]
    {C : ℕ → Type} [∀ n, AddCommGroup (C n)]
    {L : Set B → ℕ → Type} [∀ S n, AddCommGroup (L S n)]
    (r : ∀ S n, C n →+ L S n) (D : ∀ n, C n →+ C (n+1))
    (sq : ∀ n a, D (n+1) (D n a) = 0)
    (down : ∀ n {S T : Set B}, S ⊆ T → ∀ a b, r T n a = r T n b → r S n a = r S n b)
    (comm : ∀ n S a b, r S n a = r S n b → r S (n+1) (D n a) = r S (n+1) (D n b))
    (glue : ∀ n {K : Type} [Nonempty K] (W : K → Set B) (a : K → C n),
      (∀ i j, W i ⊆ W j ∧ r (W i) n (a i) = r (W i) n (a j) ∨
        W j ⊆ W i ∧ r (W j) n (a j) = r (W j) n (a i)) →
      ∃ b, ∀ i, r (W i) n b = r (W i) n (a i))
    (sep : ∀ n {K : Type} [Nonempty K] (W : K → Set B), (∀ i, IsOpen (W i)) →
      (∀ i j, W i ⊆ W j ∨ W j ⊆ W i) → ∀ a b, (∀ i, r (W i) n a = r (W i) n b) →
      r (⋃ i, W i) n a = r (⋃ i, W i) n b)
    (p : C 0 → C 0) (hp : ∀ a, D 0 (p a) = 0)
    {J : Type} [Nonempty J] (U : J → Set B) (ho : ∀ j, IsOpen (U j))
    (hd : Directed (· ⊆ ·) U)
    (zero : ∀ j a, r (U j) 1 (D 0 a) = 0 → r (U j) 0 (p a) = r (U j) 0 a)
    (pos : ∀ j n a, r (U j) (n+2) (D (n+1) a) = 0 →
      ∃ b, r (U j) (n+1) (D n b) = r (U j) (n+1) a) :
    (∀ a, r (⋃ j, U j) 1 (D 0 a) = 0 → r (⋃ j, U j) 0 (p a) = r (⋃ j, U j) 0 a) ∧
    (∀ n a, r (⋃ j, U j) (n+2) (D (n+1) a) = 0 →
      ∃ b, r (⋃ j, U j) (n+1) (D n b) = r (⋃ j, U j) (n+1) a) := by
  let Z (S : Set B) := ∀ a, r S 1 (D 0 a) = 0 → r S 0 (p a) = r S 0 a
  let E (S : Set B) (n : ℕ) := ∀ a, r S (n+2) (D (n+1) a) = 0 →
    ∃ b, r S (n+1) (D n b) = r S (n+1) a
  let P (S : Set B) := IsOpen S ∧ Z S ∧ ∀ n, E S n
  have dz (n) {S T : Set B} (h : S ⊆ T) (a : C n) (ha : r T n a = 0) : r S n a = 0 :=
    (down n h _ 0 (ha.trans (map_zero _).symm)).trans (map_zero _)
  have bottom {I : Type} [Nonempty I] (V : I → Set B)
      (ht : ∀ i j, V i ⊆ V j ∨ V j ⊆ V i) (hv : ∀ i, P (V i)) : Z (⋃ i, V i) := by
    intro a ha
    exact sep 0 V (fun i => (hv i).1) ht _ _
      (fun i => (hv i).2.1 a (dz _ (Set.subset_iUnion V i) _ ha))
  have levels (n : ℕ) : ∀ {I : Type} [Nonempty I] (V : I → Set B),
      (∀ i j, V i ⊆ V j ∨ V j ⊆ V i) → (∀ i, P (V i)) → E (⋃ i, V i) n := by
    induction n with
    | zero =>
      intro I _ V ht hv a ha
      refine gluePrimitive (fun S => r S 0) (fun S => r S 1) (D 0)
        (down 0) (down 1) (comm 0) (glue 0) (sep 1) V (fun i => (hv i).1) ht ?_ a
        (fun i => (hv i).2.2 0 a (dz _ (Set.subset_iUnion V i) _ ha))
      intro T hn b hb
      let := hn.to_subtype
      exact ⟨p b, hp b, bottom (fun i : T => V i) (fun i j => ht i j) (fun i => hv i) b hb⟩
    | succ n ih =>
      intro I _ V ht hv a ha
      refine gluePrimitive (fun S => r S (n+1)) (fun S => r S (n+2)) (D (n+1))
        (down _) (down _) (comm _) (glue _) (sep _) V (fun i => (hv i).1) ht ?_ a
        (fun i => (hv i).2.2 _ a (dz _ (Set.subset_iUnion V i) _ ha))
      intro T hn b hb
      let := hn.to_subtype
      obtain ⟨y, hy⟩ := ih (fun i : T => V i) (fun i j => ht i j) (fun i => hv i) b hb
      exact ⟨D n y, sq _ _, hy⟩
  have chains {I : Type} [Nonempty I] (V : I → Set B)
      (ht : ∀ i j, V i ⊆ V j ∨ V j ⊆ V i) (hv : ∀ i, P (V i)) : P (⋃ i, V i) :=
    ⟨isOpen_iUnion (fun i => (hv i).1), bottom V ht hv, fun n => levels n V ht hv⟩
  exact (chainToDirected P chains U hd (fun j => ⟨ho j, zero j, pos j⟩)).2

noncomputable section
open Simplicial TopCat HomologicalComplex
open scoped DirectSum
variable {k : Type} [CommRing k] {M : ModuleCat.{0} k} {X B : TopCat.{0}}

set_option quotPrecheck false in
local notation "𝟙k" => 𝟙_ (ModuleCat.{0} k)
set_option quotPrecheck false in
local notation "SC" => TopCat.singularCochainComplex 𝟙k k 𝟙k
set_option quotPrecheck false in
local notation "pullC" => TopCat.singularCochainComplexMap (k := k) (R := 𝟙k) (M := 𝟙k)
set_option quotPrecheck false in
local notation "incC(" S ")" => TopCat.ofHom (ContinuousMap.subtypeVal S)
set_option quotPrecheck false in
local notation "resC(" S "," n ")" => (pullC incC(S)).f n
set_option quotPrecheck false in
local notation "SCM" => TopCat.singularCochainComplex 𝟙k k M
set_option quotPrecheck false in
local notation "pullCM" => TopCat.singularCochainComplexMap (k := k) (R := 𝟙k) (M := M)
set_option quotPrecheck false in
local notation "resCM(" S "," n ")" => (pullCM incC(S)).f n
set_option quotPrecheck false in
local notation "evC(" Y "," n ")" =>
  TauCeti.cochainValuesEquiv k (ModuleCat.of k k) (TopCat.toSSet.obj Y) n

private theorem resEq (S : Set X) (n : ℕ) (a b : (SC X).X n) :
    resC(S,n) a = resC(S,n) b ↔ ∀ σ : (toSSet.obj X) _⦋n⦌,
      Set.range (X.toSSetObjEquiv _ σ) ⊆ S → evC(X,n) a σ = evC(X,n) b σ := by
  have hr (σ : (toSSet.obj X) _⦋n⦌) :
      (∃ τ, (toSSet.map incC(S)).app _ τ = σ) ↔ Set.range (X.toSSetObjEquiv _ σ) ⊆ S := by
    rw [← TopCat.mem_range_toSSet_subtypeVal_iff, Subfunctor.range_obj]
    rfl
  constructor
  · intro he σ hs
    obtain ⟨τ, rfl⟩ := (hr σ).mpr hs
    exact (TauCeti.cochainValuesEquiv_chainComplexMap k _ _ (toSSet.map incC(S)) n a τ).symm.trans
      ((congrArg (fun c => evC(TopCat.of S,n) c τ) he).trans
        (TauCeti.cochainValuesEquiv_chainComplexMap k _ _ (toSSet.map incC(S)) n b τ))
  · intro he
    apply evC(TopCat.of S,n).injective
    funext τ
    exact (TauCeti.cochainValuesEquiv_chainComplexMap k _ _ (toSSet.map incC(S)) n a τ).trans
      ((he _ ((hr _).mp ⟨τ,rfl⟩)).trans
        (TauCeti.cochainValuesEquiv_chainComplexMap k _ _ (toSSet.map incC(S)) n b τ).symm)

private theorem resOnto (S : Set X) (n : ℕ) : Function.Surjective resC(S,n) := by
  let m := ((toSSet.map incC(S)).app (Opposite.op ⦋n⦌))
  have hm : Function.Injective m := by
    intro a b hab
    apply ((TopCat.of S).toSSetObjEquiv _).injective
    have e := congrArg (X.toSSetObjEquiv _) hab
    dsimp only [m] at e
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
      TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] at e
    exact ContinuousMap.ext fun z => Subtype.ext (DFunLike.congr_fun e z)
  intro a
  refine ⟨evC(X,n).symm (Function.extend m (evC(TopCat.of S,n) a) 0), ?_⟩
  apply evC(TopCat.of S,n).injective
  funext τ
  refine (TauCeti.cochainValuesEquiv_chainComplexMap k _ _ (toSSet.map incC(S)) n
    (evC(X,n).symm (Function.extend m (evC(TopCat.of S,n) a) 0)) τ).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  exact hm.extend_apply _ _ τ

private theorem resDown (n : ℕ) {S T : Set X} (h : S ⊆ T) (a b : (SCM X).X n)
    (he : resCM(T,n) a = resCM(T,n) b) : resCM(S,n) a = resCM(S,n) b := by
  let iST : TopCat.of S ⟶ TopCat.of T := TopCat.ofHom (ContinuousMap.inclusion h)
  have hi : incC(S) = iST ≫ incC(T) := by
    ext x
    rfl
  have hcomp : pullCM (incC(S)) = pullCM (incC(T)) ≫ pullCM iST := by
    rw [hi, TopCat.singularCochainComplexMap_comp]
  calc
    (pullCM (incC(S))).f n a = (pullCM (incC(T)) ≫ pullCM iST).f n a := by
      rw [hcomp]
    _ = (pullCM iST).f n ((pullCM (incC(T))).f n a) := rfl
    _ = (pullCM iST).f n ((pullCM (incC(T))).f n b) :=
      congrArg ((pullCM iST).f n) he
    _ = (pullCM (incC(T)) ≫ pullCM iST).f n b := rfl
    _ = (pullCM (incC(S))).f n b := by
      rw [← hcomp]

private theorem resGlue (n : ℕ) {I : Type} (W : I → Set X) (a : I → (SC X).X n)
    (h : ∀ i j, resC(W i,n) (a i) = resC(W i,n) (a j) ∨
      resC(W j,n) (a j) = resC(W j,n) (a i)) :
    ∃ b, ∀ i, resC(W i,n) b = resC(W i,n) (a i) := by
  classical
  have hex (σ : (toSSet.obj X) _⦋n⦌) : ∃ v : k, ∀ i,
      Set.range (X.toSSetObjEquiv _ σ) ⊆ W i → v = evC(X,n) (a i) σ := by
    by_cases hx : ∃ j, Set.range (X.toSSetObjEquiv _ σ) ⊆ W j
    · obtain ⟨j,hj⟩ := hx
      refine ⟨evC(X,n) (a j) σ, fun i hi => ?_⟩
      rcases h j i with he | he
      · exact (resEq _ _ _ _).mp he σ hj
      · exact ((resEq _ _ _ _).mp he σ hi).symm
    exact ⟨0, fun i hi => (hx ⟨i,hi⟩).elim⟩
  choose v hv using hex
  refine ⟨evC(X,n).symm v, fun i => (resEq _ _ _ _).mpr fun σ hs => ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact hv σ i hs

private theorem resSep (n : ℕ) {I : Type} [Nonempty I] (W : I → Set X)
    (ho : ∀ i, IsOpen (W i)) (ht : ∀ i j, W i ⊆ W j ∨ W j ⊆ W i)
    (a b : (SC X).X n) (he : ∀ i, resC(W i,n) a = resC(W i,n) b) :
    resC(⋃ i, W i,n) a = resC(⋃ i, W i,n) b := by
  have hd : Directed (· ⊆ ·) W := fun i j => (ht i j).elim
    (fun h => ⟨j,h,Set.Subset.rfl⟩) (fun h => ⟨i,Set.Subset.rfl,h⟩)
  apply (resEq _ _ _ _).mpr
  intro σ hσ
  obtain ⟨i,hi⟩ := (isCompact_range (X.toSSetObjEquiv _ σ).continuous).elim_directed_cover
    W ho hσ hd
  exact (resEq _ _ _ _).mp (he i) σ hi

-- The extra degree-zero coordinate has zero differential into E⁰.
-- It keeps the formula for primitives uniform even at the bottom.
private theorem coneExactIff
    {A H Z : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (H n)]
    (E : CochainComplex (ModuleCat.{0} k) ℕ)
    (d : ∀ n, A n →+ A (n+1)) (F : ∀ n, A n →+ E.X n)
    (Φ : ∀ n, H n →+ E.homology n) (i : ∀ n, Z n → A n) (π : ∀ n, Z n → H n)
    (cycle : ∀ n a, d n a = 0 ↔ ∃ z, i n z = a)
    (onto : ∀ n, Function.Surjective (π n))
    (bot : ∀ z, π 0 z = 0 ↔ i 0 z = 0)
    (bd : ∀ n z, π (n+1) z = 0 ↔ ∃ a, d n a = i (n+1) z)
    (chain : ∀ n a, E.d n (n+1) (F n a) = F (n+1) (d n a))
    (rep : ∀ n z, ∃ w, E.iCycles n w = F n (i n z) ∧ E.homologyπ n w = Φ n (π n z)) :
    (∀ n, Function.Bijective (Φ n)) ↔
      (∀ a, d 0 a = 0 → F 0 a = 0 → a = 0) ∧
      (∀ n a b, d (n+1) a = 0 → F (n+1) a = E.d n (n+1) b →
        ∃ u v, d n u = a ∧ F n u - E.d (n-1) n v = b) := by
  have prev (n : ℕ) : (ComplexShape.up ℕ).prev n = n-1 := by
    cases n with
    | zero => exact (ComplexShape.up ℕ).prev_eq_self' 0 (by simp [ComplexShape.up_Rel])
    | succ n => exact (ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk n _ rfl)
  have ker (n : ℕ) (z : Z n) : Φ n (π n z) = 0 ↔
      ∃ b, E.d (n-1) n b = F n (i n z) := by
    obtain ⟨w,hw,hπ⟩ := rep n z
    rw [← hπ, E.moduleCat_homologyπ_eq_zero_iff_exists_d_eq (prev n), hw]
  have dz (n) (z : Z n) := (cycle n _).mpr ⟨z, rfl⟩
  have d0 (v : E.X 0) : E.d 0 0 v = 0 := by
    rw [E.shape 0 0 (by simp [ComplexShape.up_Rel])]
    rfl
  constructor
  · intro h
    constructor
    · intro a ha hF
      obtain ⟨z, rfl⟩ := (cycle _ _).mp ha
      exact (bot z).mp ((injective_iff_map_eq_zero (Φ 0)).mp (h 0).1 _
        ((ker 0 z).mpr ⟨0, (d0 0).trans hF.symm⟩))
    intro n a b ha he
    obtain ⟨z, rfl⟩ := (cycle _ _).mp ha
    obtain ⟨u, hu⟩ := (bd n z).mp ((injective_iff_map_eq_zero (Φ _)).mp (h _).1 _
      ((ker _ z).mpr ⟨b, he.symm⟩))
    have hb : E.d n (n+1) (b - F n u) = 0 := by rw [map_sub, chain, hu, he, sub_self]
    obtain ⟨w, hw⟩ := (E.moduleCat_exact_iCycles_d
      ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk n _ rfl)) _).mp hb
    obtain ⟨t, ht⟩ := (h n).2 (E.homologyπ n w)
    obtain ⟨y, rfl⟩ := onto n t
    obtain ⟨w', hw', hπ⟩ := rep n y
    obtain ⟨v, hv⟩ := (E.moduleCat_homologyπ_eq_iff (prev n) w' w).mp (hπ.trans ht)
    change E.iCycles n w = b - F n u at hw
    refine ⟨u + i n y, v, by rw [map_add, dz, add_zero, hu], ?_⟩
    rw [map_add, hv, hw', hw, add_sub_assoc, sub_sub_cancel, add_sub_cancel]
  · rintro ⟨hz, hs⟩ n
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro t ht
      obtain ⟨z, rfl⟩ := onto n t
      obtain ⟨b, hb⟩ := (ker n z).mp ht
      cases n with
      | zero => exact (bot z).mpr (hz _ (dz 0 z) (hb.symm.trans (d0 b)))
      | succ n =>
        obtain ⟨u, _, hu, _⟩ := hs n _ b (dz _ z) hb.symm
        exact (bd n z).mpr ⟨u, hu⟩
    · intro t
      obtain ⟨w, rfl⟩ := E.moduleCat_homologyπ_surjective n t
      obtain ⟨u,v,hu,hv⟩ := hs n 0 (E.iCycles n w) (map_zero _)
        ((map_zero _).trans (E.moduleCat_d_iCycles_apply n _ w).symm)
      obtain ⟨z,rfl⟩ := (cycle n u).mp hu
      obtain ⟨w',hw',hπ⟩ := rep n z
      refine ⟨π n z, hπ.symm.trans ((E.moduleCat_homologyπ_eq_iff (prev n) w' w).mpr ⟨v, ?_⟩)⟩
      rw [hw', ← hv, sub_sub_cancel]

variable {ι : ℕ → Type}
set_option quotPrecheck false in
local notation "Idx(" n ")" => (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1)
set_option quotPrecheck false in
local notation "BaseC(" Y "," n ")" => (∀ j : Idx(n), ((SC Y).X j.1.val.2 : Type))
set_option quotPrecheck false in
local notation "BaseZ(" Y "," n ")" => (∀ j : Idx(n), ((SC Y).cycles j.1.val.2 : Type))
set_option quotPrecheck false in
local notation "Cyc(" Y ")" => (∀ d, ι d → (SC Y).cycles d)
set_option quotPrecheck false in
local notation "upJ(" j ")" =>
  (⟨⟨((j).1.val.1, (j).1.val.2+1), congrArg Nat.succ (j).1.property⟩, (j).2⟩)

variable (k ι) in
private def shiftD (Y : TopCat.{0}) (n : ℕ) :
    BaseC(Y,n) →+ BaseC(Y,n+1) where
  toFun a
    | ⟨⟨(_,0),_⟩,_⟩ => 0
    | ⟨⟨(d,q+1),h⟩,i⟩ => (SC Y).d q (q+1) (a ⟨⟨(d,q),Nat.succ.inj h⟩,i⟩)
  map_zero' := by
    funext ⟨⟨⟨d,q⟩,h⟩,i⟩
    cases q with
    | zero => rfl
    | succ q => exact map_zero ((SC Y).d q (q+1)).hom
  map_add' := by
    intro a b
    funext ⟨⟨⟨d,q⟩,h⟩,i⟩
    cases q with
    | zero => exact (zero_add _).symm
    | succ q => exact map_add ((SC Y).d q (q+1)).hom _ _

private theorem shiftSq (Y : TopCat.{0}) (n : ℕ) (a : BaseC(Y,n)) :
    shiftD k ι Y (n+1) (shiftD k ι Y n a) = 0 := by
  funext ⟨⟨⟨d,q⟩,h⟩,i⟩
  cases q with
  | zero => rfl
  | succ q =>
    cases q with
    | zero => exact map_zero ((SC Y).d 0 1).hom
    | succ q =>
      exact (SC Y).d_comp_d_apply q (q+1) (q+2)
        (a ⟨⟨(d,q),Nat.succ.inj (Nat.succ.inj h)⟩,i⟩)

private theorem shiftCycle (Y : TopCat.{0}) (n : ℕ) (a : BaseC(Y,n)) :
    shiftD k ι Y n a = 0 ↔ ∃ z : BaseZ(Y,n),
      (fun j : Idx(n) => (SC Y).iCycles j.1.val.2 (z j)) = a := by
  constructor
  · intro ha
    have h (j : Idx(n)) : ∃ z, (SC Y).iCycles j.1.val.2 z = a j := by
      apply ((SC Y).moduleCat_exact_iCycles_d
        ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk j.1.val.2 _ rfl)) _).mp
      exact congrFun ha (upJ(j) : Idx(n+1))
    choose z hz using h
    exact ⟨z, funext hz⟩
  rintro ⟨z, rfl⟩
  funext ⟨⟨⟨d,q⟩,h⟩,i⟩
  cases q with
  | zero => rfl
  | succ q =>
    exact (SC Y).moduleCat_d_iCycles_apply q (q+1)
      (z ⟨⟨(d,q),Nat.succ.inj h⟩,i⟩)

variable [idxFin : ∀ n : ℕ, Fintype (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1)]

private def cupTerm (f : X ⟶ B) (e : Cyc(X)) (n : ℕ) (j : Idx(n)) :
    (SC B).X j.1.val.2 →ₗ[k] (SC X).X n :=
  (TauCeti.ChainComplex.cupCochain k (X.alexanderWhitneyDiagonal (λ_ 𝟙k).inv)
    (λ_ 𝟙k).hom j.1.val.2 j.1.val.1 n ((add_comm _ _).trans j.1.property)).flip
      ((SC X).iCycles _ (e _ j.2)) ∘ₗ ((pullC f).f _).hom

private def cupSum (f : X ⟶ B) (e : Cyc(X)) (n : ℕ) :
    BaseC(B,n) →+ (SC X).X n where
  toFun a := ∑ j, cupTerm f e n j (a j)
  map_zero' := Finset.sum_eq_zero fun j _ => map_zero (cupTerm f e n j)
  map_add' a b := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

omit idxFin in
private theorem cupTermD (f : X ⟶ B) (e : Cyc(X)) (n : ℕ) (j : Idx(n))
    (a : (SC B).X j.1.val.2) :
    (SC X).d n (n+1) (cupTerm f e n j a) =
      cupTerm f e (n+1) upJ(j) ((SC B).d j.1.val.2 (j.1.val.2+1) a) := by
  obtain ⟨⟨⟨d,q⟩,h⟩,i⟩ := j
  let C := (toSSet.obj X).chainComplex 𝟙k
  let z := (SC X).iCycles d (e d i)
  have hz : C.d (d+1) d ≫ z = 0 := (SC X).moduleCat_d_iCycles_apply d (d+1) (e d i)
  have hf : C.d (q+1) q ≫ (pullC f).f q a = (pullC f).f (q+1) ((SC B).d q (q+1) a) :=
    (pullC f).comm_apply q (q+1) a
  let D := X.alexanderWhitneyDiagonal (λ_ 𝟙k).inv
  change C.d (n+1) n ≫ TauCeti.ChainComplex.cupCochain k D (λ_ 𝟙k).hom q d n
      ((add_comm _ _).trans h) ((pullC f).f q a) z =
    TauCeti.ChainComplex.cupCochain k D (λ_ 𝟙k).hom (q+1) d (n+1)
      (by change d + q = n at h; omega) ((pullC f).f (q+1) ((SC B).d q (q+1) a)) z
  rw [TauCeti.ChainComplex.d_comp_cupCochain, hf, hz, map_zero, smul_zero, add_zero]

private theorem cupSumD (f : X ⟶ B) (e : Cyc(X)) (n : ℕ) (a : BaseC(B,n)) :
    (SC X).d n (n+1) (cupSum f e n a) = cupSum f e (n+1) (shiftD k ι B n a) := by
  let g (j : Idx(n)) : Idx(n+1) := upJ(j)
  have hg : Function.Injective g := by
    rintro ⟨⟨⟨d,q⟩,h⟩,i⟩ ⟨⟨⟨d',q'⟩,h'⟩,i'⟩ he
    cases he
    rfl
  change (SC X).d n (n+1) (∑ j, cupTerm f e n j (a j)) =
    ∑ j, cupTerm f e (n+1) j (shiftD k ι B n a j)
  rw [map_sum]
  refine Fintype.sum_of_injective g hg _ _ ?_ (fun j => cupTermD f e n j (a j))
  rintro ⟨⟨⟨d,q⟩,h⟩,i⟩ hj
  cases q with
  | zero => exact map_zero (cupTerm _ _ _ _)
  | succ q => exact (hj ⟨⟨⟨(d,q),Nat.succ.inj h⟩,i⟩,rfl⟩).elim

set_option quotPrecheck false in
local notation "resZ(" f "," S "," e ")" =>
  (fun d i => HomologicalComplex.cyclesMap (pullC incC((f) ⁻¹' (S))) d ((e) d i))
set_option quotPrecheck false in
local notation "resA(" S "," a ")" =>
  (fun j => resC(S,j.1.val.2) ((a) j))

omit idxFin in
private theorem cupTermRes (f : X ⟶ B) (e : Cyc(X)) (S : Set B) (n : ℕ) (j : Idx(n))
    (a : (SC B).X j.1.val.2) :
    resC(f ⁻¹' S,n) (cupTerm f e n j a) =
      cupTerm (TopCat.ofHom (f.hom.restrictPreimage S)) resZ(f,S,e) n j
        (resC(S,j.1.val.2) a) := by
  let g := incC(f ⁻¹' S)
  let p := TopCat.ofHom (f.hom.restrictPreimage S)
  have comm : g ≫ f = p ≫ incC(S) := by ext; rfl
  have he (q) (x : (SC B).X q) :
      (pullC p).f q (resC(S,q) x) = (pullC g).f q ((pullC f).f q x) := by
    change ((pullC incC(S) ≫ pullC p).f q) x = ((pullC f ≫ pullC g).f q) x
    rw [← TopCat.singularCochainComplexMap_comp, ← comm,
      TopCat.singularCochainComplexMap_comp]
  obtain ⟨⟨⟨d,q⟩,h⟩,i⟩ := j
  let z := (SC X).iCycles d (e d i)
  let G := SSet.chainComplexMap (toSSet.map g) 𝟙k
  change G.f n ≫ TauCeti.ChainComplex.cupCochain k
      (X.alexanderWhitneyDiagonal (λ_ 𝟙k).inv) (λ_ 𝟙k).hom q d n
      ((add_comm _ _).trans h) ((pullC f).f q a) z =
    TauCeti.ChainComplex.cupCochain k
      ((TopCat.of (f ⁻¹' S)).alexanderWhitneyDiagonal (λ_ 𝟙k).inv) (λ_ 𝟙k).hom q d n
      ((add_comm _ _).trans h) ((pullC p).f q (resC(S,q) a))
      ((SC (TopCat.of (f ⁻¹' S))).iCycles d (cyclesMap (pullC g) d (e d i)))
  rw [he, moduleCat_iCycles_cyclesMap_apply]
  exact (TauCeti.ChainComplex.cupCochain_naturality _ _ _ G G G
    (TopCat.alexanderWhitneyDiagonal_naturality g (λ_ 𝟙k).inv)
    _ _ _ _ ((pullC f).f q a) z).symm

private theorem cupSumRes (f : X ⟶ B) (e : Cyc(X)) (S : Set B) (n : ℕ) (a : BaseC(B,n)) :
    resC(f ⁻¹' S,n) (cupSum f e n a) =
      cupSum (TopCat.ofHom (f.hom.restrictPreimage S)) resZ(f,S,e) n resA(S,a) := by
  change resC(f ⁻¹' S,n) (∑ j, cupTerm f e n j (a j)) =
    ∑ j, cupTerm (TopCat.ofHom (f.hom.restrictPreimage S)) resZ(f,S,e) n j
      (resC(S,j.1.val.2) (a j))
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => cupTermRes f e S n j (a j)

variable [decI : ∀ d, DecidableEq (ι d)]
set_option quotPrecheck false in
local notation "compH(" Y "," n ")" =>
  (fun j : Idx(n) => ((SC Y).homology j.1.val.2 : Type))
set_option quotPrecheck false in
local notation "cls(" Y "," e ")" => (fun d i => (SC Y).homologyπ d ((e) d i))

private def shiftClass (Y : TopCat.{0}) (n : ℕ) (z : BaseZ(Y,n)) :
    DirectSum Idx(n) compH(Y,n) :=
  ∑ j : Idx(n), DirectSum.lof k _ compH(Y,n) j ((SC Y).homologyπ _ (z j))

private theorem shiftClassAt (Y : TopCat.{0}) (n : ℕ) (z : BaseZ(Y,n)) (j : Idx(n)) :
    shiftClass Y n z j = (SC Y).homologyπ _ (z j) := by
  rw [shiftClass, DirectSum.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · exact DirectSum.lof_apply k j _
  intro l _ hl
  rw [DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hl)

private theorem shiftBoundary (Y : TopCat.{0}) (n : ℕ) (z : BaseZ(Y,n+1)) :
    shiftClass Y (n+1) z = 0 ↔ ∃ a, shiftD k ι Y n a =
      (fun j : Idx(n+1) => (SC Y).iCycles j.1.val.2 (z j)) := by
  constructor
  · intro h
    have get (j : Idx(n)) : ∃ a, (SC Y).d j.1.val.2 (j.1.val.2+1) a =
        (SC Y).iCycles _ (z upJ(j)) := by
      apply ((SC Y).moduleCat_homologyπ_eq_zero_iff_exists_d_eq
        ((ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk j.1.val.2 _ rfl)) _).mp
      exact (shiftClassAt Y _ z upJ(j)).symm.trans (by rw [h, DirectSum.zero_apply])
    choose a ha using get
    refine ⟨a, ?_⟩
    funext ⟨⟨⟨d,q⟩,hd⟩,i⟩
    cases q with
    | zero =>
      let j : Idx(n+1) := ⟨⟨(d,0),hd⟩,i⟩
      have hz : (SC Y).homologyπ 0 (z j) = 0 :=
        (shiftClassAt Y _ z j).symm.trans (by rw [h, DirectSum.zero_apply])
      have he := (SC Y).moduleCat_eq_zero_of_homologyπ_eq_zero
        (n := 0) (by simp [ComplexShape.up_Rel]) (z j) hz
      change 0 = (SC Y).iCycles 0 (z j)
      rw [he, map_zero]
    | succ q => exact ha ⟨⟨(d,q),Nat.succ.inj hd⟩,i⟩
  · rintro ⟨a,ha⟩
    apply DirectSum.ext
    rintro j
    rw [shiftClassAt, DirectSum.zero_apply]
    obtain ⟨⟨⟨d,q⟩,hd⟩,i⟩ := j
    cases q with
    | zero =>
      let j : Idx(n+1) := ⟨⟨(d,0),hd⟩,i⟩
      have he : z j = 0 := (SC Y).moduleCat_iCycles_injective 0
        ((congrFun ha j).symm.trans (map_zero _).symm)
      exact (congrArg ((SC Y).homologyπ 0) he).trans (map_zero _)
    | succ q =>
      apply ((SC Y).moduleCat_homologyπ_eq_zero_iff_exists_d_eq
        ((ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk q _ rfl)) _).mpr
      exact ⟨a ⟨⟨(d,q),Nat.succ.inj hd⟩,i⟩, congrFun ha ⟨⟨(d,q+1),hd⟩,i⟩⟩

private theorem cupRep (f : X ⟶ B) (e : Cyc(X)) (n : ℕ) (z : BaseZ(B,n)) :
    ∃ w, (SC X).iCycles n w = cupSum f e n
      (fun j : Idx(n) => (SC B).iCycles j.1.val.2 (z j)) ∧
      (SC X).homologyπ n w = TopCat.lerayHirsch f n cls(X,e) (shiftClass B n z) := by
  have term (j : Idx(n)) : ∃ w, (SC X).iCycles n w =
      cupTerm f e n j ((SC B).iCycles _ (z j)) ∧
      (SC X).homologyπ n w = TopCat.lerayHirsch f n cls(X,e)
        (DirectSum.lof k _ compH(B,n) j ((SC B).homologyπ _ (z j))) := by
    obtain ⟨⟨⟨d,q⟩,h⟩,i⟩ := j
    let j : Idx(n) := ⟨⟨(d,q),h⟩,i⟩
    let a := cyclesMap (pullC f) q (z j)
    let w := TauCeti.ChainComplex.cupCycles k (X.alexanderWhitneyDiagonal (λ_ 𝟙k).inv)
      (λ_ 𝟙k).hom q d n ((add_comm _ _).trans h) a (e d i)
    refine ⟨w, ?_, ?_⟩
    · have hw := TauCeti.ChainComplex.iCycles_cupCycles (k := k)
        (X.alexanderWhitneyDiagonal (λ_ 𝟙k).inv) (λ_ 𝟙k).hom q d n
        ((add_comm _ _).trans h) a (e d i)
      dsimp only [a] at hw
      rw [moduleCat_iCycles_cyclesMap_apply] at hw
      exact hw
    · rw [TopCat.lerayHirsch_lof]
      have hf : TopCat.singularCohomologyMap f q ((SC B).homologyπ q (z j)) =
          (SC X).homologyπ q a := moduleCat_homologyMap_homologyπ (pullC f) q (z j)
      rw [hf, TopCat.singularCup_homologyπ]
  choose w hw hπ using term
  refine ⟨∑ j, w j, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hw j
  · rw [map_sum, shiftClass, map_sum]
    exact Finset.sum_congr rfl fun j _ => hπ j

private theorem cupCriterion (f : X ⟶ B) (e : Cyc(X)) :
    (∀ n, Function.Bijective (TopCat.lerayHirsch f n cls(X,e))) ↔
    (∀ a, shiftD k ι B 0 a = 0 → cupSum f e 0 a = 0 → a = 0) ∧
    (∀ n a b, shiftD k ι B (n+1) a = 0 → cupSum f e (n+1) a = (SC X).d n (n+1) b →
      ∃ u v, shiftD k ι B n u = a ∧ cupSum f e n u - (SC X).d (n-1) n v = b) := by
  refine coneExactIff (A := fun n => BaseC(B,n)) (Z := fun n => BaseZ(B,n))
    (H := fun n => DirectSum Idx(n) compH(B,n)) (SC X) (shiftD k ι B) (cupSum f e)
    (fun n => (TopCat.lerayHirsch f n cls(X,e)).toAddMonoidHom)
    (fun n z j => (SC B).iCycles j.1.val.2 (z j)) (shiftClass B) (shiftCycle B)
    ?_ ?_ (shiftBoundary B) (cupSumD f e) (cupRep f e)
  · intro n x
    choose z hz using fun j : Idx(n) => (SC B).moduleCat_homologyπ_surjective _ (x j)
    exact ⟨z, DirectSum.ext fun j => (shiftClassAt B n z j).trans (hz j)⟩
  · intro z
    constructor
    · intro h
      funext j
      have hq : ¬(ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev j.1.val.2) j.1.val.2 := by
        have hj := j.1.property
        rw [ComplexShape.up_Rel]
        omega
      have he := (SC B).moduleCat_eq_zero_of_homologyπ_eq_zero hq (z j)
        ((shiftClassAt B _ z j).symm.trans (by rw [h, DirectSum.zero_apply]))
      exact (congrArg ((SC B).iCycles _) he).trans (map_zero _)
    · intro h
      apply DirectSum.ext
      intro j
      rw [shiftClassAt, DirectSum.zero_apply]
      have he : z j = 0 := (SC B).moduleCat_iCycles_injective _
        ((congrFun h j).trans (map_zero _).symm)
      rw [he, map_zero]

set_option quotPrecheck false in
local notation "PairC(" Y "," Z "," n ")" => (BaseC(Z,n) × ((SC Y).X ((n)-1) : Type))
set_option quotPrecheck false in
local notation "PairS(" f "," S "," n ")" =>
  PairC(TopCat.of ((f) ⁻¹' (S)),TopCat.of (S),n)

private def pairD (f : X ⟶ B) (e : Cyc(X)) (n : ℕ) : PairC(X,B,n) →+ PairC(X,B,n+1) where
  toFun a := (shiftD k ι B n a.1, cupSum f e n a.1 - (SC X).d (n-1) n a.2)
  map_zero' := by simp only [Prod.fst_zero, Prod.snd_zero, map_zero, sub_zero]; rfl
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_sub_add_comm, Prod.mk_add_mk]

omit decI in
private theorem pairSq (f : X ⟶ B) (e : Cyc(X)) (n : ℕ) (a : PairC(X,B,n)) :
    pairD f e (n+1) (pairD f e n a) = 0 := by
  refine Prod.ext (shiftSq B n a.1) ?_
  change cupSum f e (n+1) (shiftD k ι B n a.1) - (SC X).d n (n+1)
    (cupSum f e n a.1 - (SC X).d (n-1) n a.2) = 0
  rw [map_sub, cupSumD, d_comp_d_apply, sub_zero, sub_self]

variable (k ι) in
private def pairR (f : X ⟶ B) (S : Set B) (n : ℕ) : PairC(X,B,n) →+ PairS(f,S,n) where
  toFun a := (resA(S,a.1), resC(f ⁻¹' S,n-1) a.2)
  map_zero' := Prod.ext (funext fun j => map_zero (resC(S,j.1.val.2)).hom)
    (map_zero (resC(f ⁻¹' S,n-1)).hom)
  map_add' a b := Prod.ext (funext fun j => map_add (resC(S,j.1.val.2)).hom (a.1 j) (b.1 j))
    (map_add (resC(f ⁻¹' S,n-1)).hom a.2 b.2)

omit decI idxFin in
private theorem pairOnto (f : X ⟶ B) (S : Set B) (n : ℕ) :
    Function.Surjective (pairR k ι f S n) := by
  rintro ⟨a,b⟩
  choose x hx using fun j : Idx(n) => resOnto (k := k) S j.1.val.2 (a j)
  obtain ⟨y,hy⟩ := resOnto (k := k) (f ⁻¹' S) (n-1) b
  exact ⟨(x,y), Prod.ext (funext hx) hy⟩

omit decI in
private theorem pairComm (f : X ⟶ B) (e : Cyc(X)) (S : Set B) (n : ℕ) (a : PairC(X,B,n)) :
    pairR k ι f S (n+1) (pairD f e n a) =
      pairD (TopCat.ofHom (f.hom.restrictPreimage S)) resZ(f,S,e) n (pairR k ι f S n a) := by
  apply Prod.ext
  · funext ⟨⟨⟨d,q⟩,h⟩,i⟩
    cases q with
    | zero => exact map_zero (resC(S,0)).hom
    | succ q =>
      exact ((pullC incC(S)).comm_apply q (q+1) (a.1 ⟨⟨(d,q),Nat.succ.inj h⟩,i⟩)).symm
  · change resC(f ⁻¹' S,n) (cupSum f e n a.1 - (SC X).d (n-1) n a.2) =
      cupSum (TopCat.ofHom (f.hom.restrictPreimage S)) resZ(f,S,e) n resA(S,a.1) -
        (SC (TopCat.of (f ⁻¹' S))).d (n-1) n (resC(f ⁻¹' S,n-1) a.2)
    rw [map_sub, cupSumRes, HomologicalComplex.Hom.comm_apply]

omit decI idxFin in
private theorem pairDown (f : X ⟶ B) (n : ℕ) {S T : Set B} (h : S ⊆ T)
    (a b : PairC(X,B,n)) (he : pairR k ι f T n a = pairR k ι f T n b) :
    pairR k ι f S n a = pairR k ι f S n b :=
  Prod.ext (funext fun j => resDown j.1.val.2 h (a.1 j) (b.1 j)
    (congrFun (congrArg Prod.fst he) j))
    (resDown (n-1) (Set.preimage_mono h) a.2 b.2 (congrArg Prod.snd he))

omit decI idxFin in
private theorem pairGlue (f : X ⟶ B) (n : ℕ) {I : Type} (W : I → Set B)
    (a : I → PairC(X,B,n))
    (h : ∀ i j, W i ⊆ W j ∧ pairR k ι f (W i) n (a i) = pairR k ι f (W i) n (a j) ∨
      W j ⊆ W i ∧ pairR k ι f (W j) n (a j) = pairR k ι f (W j) n (a i)) :
    ∃ b, ∀ i, pairR k ι f (W i) n b = pairR k ι f (W i) n (a i) := by
  have hx (l : Idx(n)) : ∃ x : (SC B).X l.1.val.2, ∀ i,
      resC(W i,l.1.val.2) x = resC(W i,l.1.val.2) ((a i).1 l) :=
    resGlue _ W (fun i => (a i).1 l) (fun i j => (h i j).imp
      (fun e => congrFun (congrArg Prod.fst e.2) l) (fun e => congrFun (congrArg Prod.fst e.2) l))
  choose x hX using hx
  obtain ⟨y,hy⟩ := resGlue (k := k) (X := X) (n-1) (fun i => f ⁻¹' W i)
    (fun i => (a i).2) (fun i j => (h i j).imp
      (fun e => congrArg Prod.snd e.2) (fun e => congrArg Prod.snd e.2))
  exact ⟨(x,y), fun i => Prod.ext (funext fun l => hX l i) (hy i)⟩

omit decI idxFin in
private theorem pairSep (f : X ⟶ B) (n : ℕ) {I : Type} [Nonempty I] (W : I → Set B)
    (ho : ∀ i, IsOpen (W i)) (ht : ∀ i j, W i ⊆ W j ∨ W j ⊆ W i)
    (a b : PairC(X,B,n)) (he : ∀ i, pairR k ι f (W i) n a = pairR k ι f (W i) n b) :
    pairR k ι f (⋃ i, W i) n a = pairR k ι f (⋃ i, W i) n b := by
  refine Prod.ext (funext fun j => resSep j.1.val.2 W ho ht (a.1 j) (b.1 j)
    (fun i => congrFun (congrArg Prod.fst (he i)) j)) ?_
  change resC(f ⁻¹' (⋃ i, W i),n-1) a.2 = resC(f ⁻¹' (⋃ i, W i),n-1) b.2
  rw [Set.preimage_iUnion]
  exact resSep (n-1) (fun i => f ⁻¹' W i) (fun i => (ho i).preimage f.hom.continuous)
    (fun i j => (ht i j).imp Set.preimage_mono Set.preimage_mono)
    a.2 b.2 (fun i => congrArg Prod.snd (he i))

private theorem pairCriterion (f : X ⟶ B) (e : Cyc(X)) :
    (∀ n, Function.Bijective (TopCat.lerayHirsch f n cls(X,e))) ↔
      (∀ a, pairD f e 0 a = 0 → (0,a.2) = a) ∧
      (∀ n a, pairD f e (n+1) a = 0 → ∃ b, pairD f e n b = a) := by
  have base (a : PairC(X,B,0)) : pairD f e 0 a = (shiftD k ι B 0 a.1, cupSum f e 0 a.1) := by
    have h0 : (SC X).d 0 0 a.2 = 0 := by
      rw [(SC X).shape 0 0 (by simp [ComplexShape.up_Rel])]
      rfl
    exact Prod.ext rfl (by change cupSum f e 0 a.1 - (SC X).d 0 0 a.2 = _; rw [h0, sub_zero])
  rw [cupCriterion]
  constructor
  · rintro ⟨hz,hp⟩
    constructor
    · intro a ha
      rw [base] at ha
      exact Prod.ext (hz _ (congrArg Prod.fst ha) (congrArg Prod.snd ha)).symm rfl
    · intro n a ha
      obtain ⟨u,v,hu,hv⟩ := hp n a.1 a.2 (congrArg Prod.fst ha)
        (sub_eq_zero.mp (congrArg Prod.snd ha))
      exact ⟨(u,v), Prod.ext hu hv⟩
  · rintro ⟨hz,hp⟩
    constructor
    · intro a ha he
      exact (congrArg Prod.fst (hz (a,0) ((base _).trans (Prod.ext ha he)))).symm
    · intro n a b ha he
      obtain ⟨⟨u,v⟩,h⟩ := hp n (a,b) (Prod.ext ha (sub_eq_zero.mpr he))
      exact ⟨u,v,congrArg Prod.fst h,congrArg Prod.snd h⟩

private theorem restrictedCriterion (f : X ⟶ B) (e : Cyc(X)) (S : Set B) :
    (∀ n, Function.Bijective (TopCat.lerayHirschRestrict f cls(X,e) S n)) ↔
      (∀ a, pairR k ι f S 1 (pairD f e 0 a) = 0 →
        pairR k ι f S 0 (0,a.2) = pairR k ι f S 0 a) ∧
      (∀ n a, pairR k ι f S (n+2) (pairD f e (n+1) a) = 0 →
        ∃ b, pairR k ι f S (n+1) (pairD f e n b) = pairR k ι f S (n+1) a) := by
  let p := TopCat.ofHom (f.hom.restrictPreimage S)
  let z : Cyc(TopCat.of (f ⁻¹' S)) := resZ(f,S,e)
  have he : (fun d i => TopCat.singularCohomologyMap incC(f ⁻¹' S) d
      ((SC X).homologyπ d (e d i))) = cls(TopCat.of (f ⁻¹' S),z) :=
    funext fun d => funext fun i => moduleCat_homologyMap_homologyπ _ _ _
  have hz (a : PairC(X,B,0)) :
      pairR k ι f S 0 (0,a.2) = (0,(pairR k ι f S 0 a).2) :=
    Prod.ext (funext fun j => map_zero (resC(S,j.1.val.2)).hom) rfl
  change (∀ n, Function.Bijective (TopCat.lerayHirsch p n
    (fun d i => TopCat.singularCohomologyMap incC(f ⁻¹' S) d ((SC X).homologyπ d (e d i))))) ↔ _
  rw [he, pairCriterion]
  constructor
  · rintro ⟨h0,hp⟩
    constructor
    · intro a ha
      rw [pairComm] at ha
      exact (hz a).trans (h0 _ ha)
    · intro n a ha
      rw [pairComm] at ha
      obtain ⟨b,hb⟩ := hp n _ ha
      obtain ⟨u,rfl⟩ := pairOnto (k := k) (ι := ι) f S n b
      exact ⟨u,(pairComm f e S n u).trans hb⟩
  · rintro ⟨h0,hp⟩
    constructor
    · intro a
      obtain ⟨x,rfl⟩ := pairOnto (k := k) (ι := ι) f S 0 a
      intro ha
      exact (hz x).symm.trans (h0 x ((pairComm f e S 0 x).trans ha))
    · intro n a
      obtain ⟨x,rfl⟩ := pairOnto (k := k) (ι := ι) f S (n+1) a
      intro ha
      obtain ⟨u,hu⟩ := hp n x ((pairComm f e S _ x).trans ha)
      exact ⟨pairR k ι f S n u, (pairComm f e S _ u).symm.trans hu⟩

private theorem directedCup (f : X ⟶ B) (e : Cyc(X))
    {J : Type} [Nonempty J] (U : J → Set B) (ho : ∀ j, IsOpen (U j))
    (hd : Directed (· ⊆ ·) U)
    (h : ∀ j n, Function.Bijective (TopCat.lerayHirschRestrict f cls(X,e) (U j) n)) :
    ∀ n, Function.Bijective (TopCat.lerayHirschRestrict f cls(X,e) (⋃ j, U j) n) := by
  have loc := fun j => (restrictedCriterion f e (U j)).mp (h j)
  apply (restrictedCriterion f e _).mpr
  refine directedExact (C := fun n => PairC(X,B,n)) (L := fun S n => PairS(f,S,n))
    (pairR k ι f) (pairD f e) (pairSq f e) (pairDown f) ?_
    (fun n {_} [_] W a => pairGlue f n W a) (pairSep f) (fun a => (0,a.2)) ?_ U ho hd
    (fun j => (loc j).1) (fun j => (loc j).2)
  · intro n S a b hab
    rw [pairComm, pairComm, hab]
  · intro a
    have h0 : (SC X).d 0 0 a.2 = 0 := by
      rw [(SC X).shape 0 0 (by simp [ComplexShape.up_Rel])]
      rfl
    refine Prod.ext (map_zero (shiftD k ι B 0)) ?_
    change cupSum f e 0 0 - (SC X).d 0 0 a.2 = 0
    rw [map_zero, h0, sub_zero]

end
/-- Passage from a directed open cover to the whole space for Leray–Hirsch maps. -/
@[blueprint "leray_hirsch_directed_open_union"]
theorem lerayHirsch_of_directed_open_union {k : Type} [CommRing k]
    {X B : TopCat.{0}} (f : X ⟶ B) {ι : ℕ → Type} [∀ d, DecidableEq (ι d)]
    [∀ d, Finite (ι d)]
    (c : ∀ d, ι d → X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) d)
    {J : Type} [Nonempty J] (U : J → Set B) (ho : ∀ j, IsOpen (U j))
    (hd : Directed (· ⊆ ·) U) (hu : ⋃ j, U j = Set.univ)
    (h : ∀ j m, Function.Bijective (TopCat.lerayHirschRestrict f c (U j) m)) (n : ℕ) :
    Function.Bijective (TopCat.lerayHirsch f n c) := by
  let idxFin (m : ℕ) : Fintype (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, ι pq.val.1) :=
    Fintype.ofFinite _
  let E := X.singularCochainComplex (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k))
  choose e he using fun d i => E.moduleCat_homologyπ_surjective d (c d i)
  have hc : c = (fun d i => E.homologyπ d (e d i)) := (funext fun d => funext (he d)).symm
  rw [hc] at h ⊢
  apply (TopCat.lerayHirschRestrict_univ_bijective_iff _ _ _).mp
  have hall := directedCup f e U ho hd h n
  rw [hu] at hall
  exact hall

end HodgeAtoms
