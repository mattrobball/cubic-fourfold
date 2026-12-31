module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_comparison

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

/-- On the fixed part the absolute-to-relative obstruction triangle ends
in the normalized domain cotangent. Its boundary is obtained by composing
the original boundary with restriction to the normalization and projection.
This comparison takes place entirely over the ordered matching stack. -/
theorem bigJFixed_normalized_source_triangle
    {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {U V S K T A B D : C}
    {a : U ⟶ V} {b : V ⟶ S} {c : S ⟶ U⟦(1 : ℤ)⟧}
    {l : K ⟶ S} {r : S ⟶ T} {δ : T ⟶ K⟦(1 : ℤ)⟧}
    (abs : Triangle.mk a b c ∈ distTriang C)
    (norm : Triangle.mk l r δ ∈ distTriang C)
    (P : Retract A U) (L : Retract B V) (M : Retract D T)
    (u : U ⟶ U) (v : V ⟶ V) (s : S ⟶ S) (k : K ⟶ K) (t : T ⟶ T)
    (ha : u ≫ a = a ≫ v) (hb : v ≫ b = b ≫ s) (hc : s ≫ c = c ≫ u⟦(1 : ℤ)⟧')
    (hl : k ≫ l = l ≫ s) (hr : s ≫ r = r ≫ t) (hδ : t ≫ δ = δ ≫ k⟦(1 : ℤ)⟧')
    (hu : P.i ≫ u = 0) (hu' : u ≫ P.r = 0) (iu : IsIso (u + P.r ≫ P.i))
    (hv : L.i ≫ v = 0) (hv' : v ≫ L.r = 0) (iv : IsIso (v + L.r ≫ L.i))
    (ht : M.i ≫ t = 0) (ht' : t ≫ M.r = 0) (it : IsIso (t + M.r ≫ M.i))
    (moving : IsIso k) :
    ∃ j : D ⟶ S, j ≫ r = M.i ∧ j ≫ s = 0 ∧
      Triangle.mk (P.i ≫ a ≫ L.r) (L.i ≫ b ≫ r ≫ M.r)
        (j ≫ c ≫ P.r⟦(1 : ℤ)⟧') ∈ distTriang C := by
  obtain ⟨N, hN, hj, hs, hs', is⟩ :=
    bigJFixed_invariant_source norm M k s t hl hr hδ moving ht ht' it
  refine ⟨N.i, hj, hs, ?_⟩
  rw [← hN]
  refine bigJFixed_retract_triangle abs P L N
    (bigJFixed_projector_compatibility P L u v hu hu' hv hv' iu iv a ha)
    (bigJFixed_projector_compatibility L N v s hv hv' hs hs' iv is b hb) ?_
  let F := shiftFunctor C (1 : ℤ)
  have hi : F.map P.i ≫ F.map u = 0 := by rw [← F.map_comp, hu, F.map_zero]
  have hp : F.map u ≫ F.map P.r = 0 := by rw [← F.map_comp, hu', F.map_zero]
  have ii : IsIso (F.map u + F.map P.r ≫ F.map P.i) := by
    rw [← F.map_comp, ← F.map_add]
    infer_instance
  exact bigJFixed_projector_compatibility N (P.map F) s (F.map u) hs hs' hi hp is ii c hc

end HodgeAtoms.Stack
