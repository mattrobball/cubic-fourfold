module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_split
public import HodgeAtoms.Nodes.def.chow.virtual_localization.resolved_pot_localization.projection
import HodgeAtoms.Nodes.def.chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- Isomorphic marked lines intertwine their first Chern caps through proper pushforward. -/
theorem bigJFixed_marked_projection {k : Type} [Field k] {r : ℕ}
    (X Y : AffineEquivariantDMStack k r) (f : X.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks X.isDM Y.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        X.stack X.action Y.stack Y.action f))
    (L : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Y.stack Y.action).X)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (h : ∀ x, ∀ t : x.base, (L.pullback x).rank t = 1)
    (hV : ∀ x, ∀ t : x.base, (V.pullback x).rank t = 1)
    (e : (stackFiniteLocallyFree_pullback (equivariantQuotientMap X Y f) L).carrier ≅ V.carrier)
    (z : LocalizedEquivariantChow X) :
    localizedEquivariantChernCap Y L 1 (localizedEquivariantChowPushforward X Y f hf z) =
      localizedEquivariantChowPushforward X Y f hf (localizedEquivariantChernCap X V 1 z) := by
  rw [localizedEquivariantChernCap_pushforward,
    localizedEquivariantChernCap_eq_of_carrierIso X _ V 1
      (stackFiniteLocallyFree_pullback_rank (equivariantQuotientMap X Y f) L 1 h) hV e 1]

/-- Move the branch descendant powers into the insertion test, leaving precisely
the free and output powers for the ordered expansion. Both tests factor through
the common source by the individual marked-line projection formulas. -/
theorem bigJFixed_marked_test.{u} {K M H : Type*} {N Q : Type u} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q] [AddCommMonoid H]
    {m s : ℕ} (σ : Fin m → Fin s) (free : Finset (Fin s))
    (uniq : ∀ i ∈ free, ∃! a, σ a = i)
    (k : Fin m → ℕ) (k₀ : Fin s → ℕ) (j : ℕ) (hk : ∀ a, σ a ∈ free → k₀ (σ a) = k a)
    (push : M → N) (incl : M → Q)
    (test : N →+ H) (tower : Q →+ H) (ht : ∀ x, test (push x) = tower (incl x))
    (cap : Fin (m+1) → Module.End K N) (comm : ∀ i l, Commute (cap i) (cap l))
    (ψ : Fin (s+1) → Module.End K M) (arm : Fin m → Module.End K M)
    (branch : Fin m → Module.End K Q)
    (hc : ∀ a : Fin m, σ a ∈ free → ∀ x, cap a.castSucc (push x) = push (ψ (σ a).castSucc x))
    (ho : ∀ x, cap (Fin.last m) (push x) = push (ψ (Fin.last s) x))
    (ha : ∀ a : Fin m, σ a ∉ free → ∀ x, cap a.castSucc (push x) = push (arm a x))
    (hb : ∀ a : Fin m, σ a ∉ free → ∀ x, branch a (incl x) = incl (arm a x)) :
    let all := (List.ofFn fun a => cap a ^ Fin.snoc (α := fun _ => ℕ) k j a).reverse.prod
    let other := (List.ofFn fun a => if σ a ∈ free then 1 else branch a ^ k a).prod
    ∃ (T : N →+ H) (C : N →+ N),
      (∀ x, test (all x) = T (C x)) ∧
      (∀ x, T (push x) = tower (other (incl x))) ∧
      ∀ x, C (push x) = push (((List.ofFn fun i => if i ∈ free then ψ i.castSucc ^ k₀ i else 1).prod *
        ψ (Fin.last s) ^ j) x) := by
  classical
  intro all other
  let center := fun i => if hi : i ∈ free then cap ((uniq i hi).choose).castSucc else 1
  have eq (a : Fin m) (h : σ a ∈ free) : center (σ a) = cap a.castSucc := by
    simp only [center,dite_eq_left h,(uniq (σ a) h).unique (uniq (σ a) h).choose_spec.1 (show σ a = σ a from rfl)]
  let arms := (List.ofFn fun a : Fin m => if σ a ∈ free then 1 else cap a.castSucc ^ k a).prod
  let out := cap (Fin.last m)
  let C := (List.ofFn fun i => if i ∈ free then center i ^ k₀ i else 1).prod * out ^ j
  refine ⟨test.comp arms.toAddMonoidHom, C.toAddMonoidHom, ?_, ?_, ?_⟩
  · intro x
    exact congrArg (fun b : Module.End K N => test (b x))
      (bigJFixed_marked_split σ free uniq k k₀ j cap center comm eq hk)
  · intro x
    let word (l : List (Fin m)) := (l.map fun a => if σ a ∈ free then 1 else arm a ^ k a).prod
    have transport {D : Type u} [AddCommGroup D] [Module K D] (f : M → D) (b : Fin m → Module.End K D)
        (h : ∀ a, σ a ∉ free → ∀ x, b a (f x) = f (arm a x)) (l : List (Fin m)) :
        (l.map fun a => if σ a ∈ free then 1 else b a ^ k a).prod (f x) = f (word l x) := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [word,List.map_cons,List.prod_cons,mul_apply_eq_comp] at ih ⊢
        rw [ih]
        by_cases h' : σ a ∈ free
        · rw [ite_eq_left h',ite_eq_left h']
          rfl
        · rw [ite_eq_right h',ite_eq_right h']
          have power (n : ℕ) (w : M) : (b a ^ n) (f w) = f ((arm a ^ n) w) := by
            induction n with
            | zero => rfl
            | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,h a h']
          exact power _ _
    change test (arms (push x)) = _
    simp only [arms,other,List.ofFn_eq_map]
    rw [transport push (fun a : Fin m => cap a.castSucc) ha,transport incl branch hb,ht]
  · refine bigJFixed_cap_projection free k₀ j push ψ center out ?_ ho
    intro i hi x
    obtain ⟨a,rfl,_⟩ := uniq i hi
    rw [eq a hi,hc a hi]
end HodgeAtoms
