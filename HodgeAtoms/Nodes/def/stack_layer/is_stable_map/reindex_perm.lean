module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Reindexing the markings of a stable map by a permutation preserves stability. -/
@[blueprint "def.stack_layer.is_stable_map.reindex_perm"]
theorem isStableMap_reindex_perm
    {V T : Scheme.{u}} {q : V ⟶ T} {n : ℕ}
    (F : PrestableMap q n) (σ : Equiv.Perm (Fin n)) (hF : PrestableMap.IsStableMap F) :
    PrestableMap.IsStableMap (F.reindex σ.toEmbedding) := by
  rw [PrestableMap.isStableMap_iff] at hF ⊢
  intro Ω _ _ x
  have hG := (PrestableMap.isStableFiber_iff _).mp (hF Ω x)
  change ((F.pullback x).reindex σ.toEmbedding).IsStableFiber
  generalize F.pullback x = G at hG ⊢
  -- The dual graphs for the two lists of marked points have the same vertices, edges and genera.
  have key : ∀ p' : Fin n → (G.curve.total ↘ Spec (.of Ω)).smoothLocus,
      p' = G.curve.markingPoint ∘ σ → ∀ v : (G.curve.total.dualGraph p').Vertex,
      (((G.curve.total.singularLocus Ω).blowupToBase ≫ G.map) ''
        (G.curve.total.dualGraphVertexEquiv p' v : Set _)).Subsingleton →
      0 < (G.curve.total.dualGraph p').logCanonicalDegree v := by
    rintro _ rfl v hv
    let p := G.curve.markingPoint
    let e : (G.curve.total.dualGraph (p ∘ σ)).Iso ((G.curve.total.dualGraph p).reindex σ) :=
      { vertexEquiv := (G.curve.total.dualGraphVertexEquiv (p ∘ σ)).trans
          (G.curve.total.dualGraphVertexEquiv p).symm
        edgeEquiv := (G.curve.total.dualGraphEdgeEquiv (p ∘ σ)).trans
          (G.curve.total.dualGraphEdgeEquiv p).symm
        ends_edgeEquiv := by
          intro a
          have h : ∀ i : Fin 2, (G.curve.total.dualGraph p).endpoint
              ((G.curve.total.dualGraphEdgeEquiv p).symm
                (G.curve.total.dualGraphEdgeEquiv (p ∘ σ) a)) i =
              (G.curve.total.dualGraphVertexEquiv p).symm
                (G.curve.total.dualGraphVertexEquiv (p ∘ σ)
                  ((G.curve.total.dualGraph (p ∘ σ)).endpoint a i)) := by
            intro i
            rw [Equiv.eq_symm_apply, Scheme.dualGraphVertexEquiv_endpoint,
              Scheme.dualGraphVertexEquiv_endpoint, Equiv.apply_symm_apply]
          rw [TauCeti.DualGraph.ends_def, TauCeti.DualGraph.ends_def, Sym2.map_mk]
          exact congrArg₂ (fun b c ↦ s(b, c)) (h 0) (h 1)
        genus_vertexEquiv := by
          intro w
          refine (Scheme.dualGraph_genus _ p _).trans ?_
          rw [Scheme.dualGraph_genus, Equiv.trans_apply, Equiv.apply_symm_apply]
        vertexEquiv_marking := by
          intro i
          have hs := G.curve.total.surjective_blowupToBase_singularLocus (K := Ω)
            PrestableFamily.atWorstNodalOfRelativeDimensionOne
          obtain ⟨b, hb⟩ := hs.surj (p (σ i)).val
          refine (Equiv.symm_apply_eq _).mpr ?_
          exact (Scheme.dualGraphVertexEquiv_marking _ (p ∘ σ) i hb).trans
            (Scheme.dualGraphVertexEquiv_marking _ p (σ i) hb).symm }
    rw [← e.logCanonicalDegree_vertexEquiv, TauCeti.DualGraph.logCanonicalDegree_reindex_equiv]
    refine hG _ ((PrestableMap.isContractedVertex_iff _ _).mpr ?_)
    have h : G.curve.total.dualGraphVertexEquiv p (e.vertexEquiv v) =
        G.curve.total.dualGraphVertexEquiv (p ∘ σ) v := Equiv.apply_symm_apply _ _
    rw [h]
    exact hv
  rw [PrestableMap.isStableFiber_iff]
  intro v hv
  exact key (G.curve.reindex σ.toEmbedding).markingPoint
    (funext (G.curve.markingPoint_reindex σ.toEmbedding)) v
    ((PrestableMap.isContractedVertex_iff _ _).mp hv)

end HodgeAtoms
