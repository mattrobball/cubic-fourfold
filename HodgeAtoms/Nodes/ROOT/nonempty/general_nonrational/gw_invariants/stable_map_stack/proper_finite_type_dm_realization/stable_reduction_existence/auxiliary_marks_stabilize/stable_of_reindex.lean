module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Forgetting some of the marked points of a prestable curve does not raise the log-canonical
degree of a component. -/
theorem logCanonicalDegree_dualGraph_le_of_embedding {K : Type u} [Field K] [IsSepClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))] {m n : ℕ}
    (p' : Fin m → (X ↘ Spec (.of K)).smoothLocus) (p : Fin n → (X ↘ Spec (.of K)).smoothLocus)
    (e : Fin m ↪ Fin n) (hp : ∀ i, p' i = p (e i)) (v : (X.dualGraph p').Vertex)
    (w : (X.dualGraph p).Vertex)
    (h : X.dualGraphVertexEquiv p' v = X.dualGraphVertexEquiv p w) :
    (X.dualGraph p').logCanonicalDegree v ≤ (X.dualGraph p).logCanonicalDegree w := by
  classical
  have hg : (X.dualGraph p').genus v = (X.dualGraph p).genus w := by
    rw [Scheme.dualGraph_genus, Scheme.dualGraph_genus, h]
  have hval : (X.dualGraph p').valence v ≤ (X.dualGraph p).valence w := by
    rw [TauCeti.DualGraph.valence_def, TauCeti.DualGraph.valence_def]
    refine Finset.card_le_card_of_injOn
      (fun a => ((X.dualGraphEdgeEquiv p).symm (X.dualGraphEdgeEquiv p' a.1), a.2))
      (fun a ha => ?_) (fun a _ b _ hab => ?_)
    · have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      refine (X.dualGraphVertexEquiv p).injective ?_
      rw [Scheme.dualGraphVertexEquiv_endpoint, Equiv.apply_symm_apply, ← h, ← ha',
        Scheme.dualGraphVertexEquiv_endpoint]
    · have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      exact Prod.ext ((X.dualGraphEdgeEquiv p').injective
        ((X.dualGraphEdgeEquiv p).symm.injective h1)) h2
  have hnum : (X.dualGraph p').numMarkings v ≤ (X.dualGraph p).numMarkings w := by
    rw [TauCeti.DualGraph.numMarkings_def, TauCeti.DualGraph.numMarkings_def]
    refine Finset.card_le_card_of_injOn e (fun i hi => ?_) e.injective.injOn
    have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    refine (X.dualGraphVertexEquiv p).injective ?_
    obtain ⟨b, hb⟩ := (X.surjective_blowupToBase_singularLocus
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := X ↘ Spec (.of K)))).surj
      (p (e i)).1
    refine (X.dualGraphVertexEquiv_marking_eq_iff p (e i) hb _).2 ?_
    rw [← h]
    exact (X.dualGraphVertexEquiv_marking_eq_iff p' i (hb.trans (by rw [hp])) _).1
      (congrArg _ hi')
  rw [TauCeti.DualGraph.logCanonicalDegree_def, TauCeti.DualGraph.logCanonicalDegree_def]
  omega

/-- **Extra markings keep a fibre stable.** -/
theorem isStableFiber_of_reindex {K : Type u} [Field K] [IsSepClosed K] {V : Scheme.{u}}
    {q : V ⟶ Spec (.of K)} {m n : ℕ} (F : PrestableMap q n) (e : Fin m ↪ Fin n)
    (h : (F.reindex e).IsStableFiber) : F.IsStableFiber := by
  rw [PrestableMap.isStableFiber_iff] at h ⊢
  intro w hw
  let p' : Fin m → (F.curve.total ↘ Spec (.of K)).smoothLocus := (F.curve.reindex e).markingPoint
  obtain ⟨v, hv⟩ := (F.curve.total.dualGraphVertexEquiv p').surjective
    (F.curve.total.dualGraphVertexEquiv F.curve.markingPoint w)
  have hw' := (PrestableMap.isContractedVertex_iff _ _).1 hw
  have hv' : (((F.curve.total.singularLocus K).blowupToBase ≫ F.map) ''
      (F.curve.total.dualGraphVertexEquiv p' v : Set _)).Subsingleton := by
    rw [hv]
    exact hw'
  exact (h v ((PrestableMap.isContractedVertex_iff (F.reindex e) _).2 hv')).trans_le
    (logCanonicalDegree_dualGraph_le_of_embedding F.curve.total p' F.curve.markingPoint e
      (fun i => F.curve.markingPoint_reindex e i) v w hv)

/-- **Extra markings keep a map stable.** -/
theorem isStableMap_of_reindex {V S : Scheme.{u}} {q : V ⟶ S} {m n : ℕ} (F : PrestableMap q n)
    (e : Fin m ↪ Fin n) (h : (F.reindex e).IsStableMap) : F.IsStableMap := by
  rw [PrestableMap.isStableMap_iff] at h ⊢
  exact fun Ω _ _ x => isStableFiber_of_reindex (F.pullback x) e (h Ω x)

end HodgeAtoms.Stack
