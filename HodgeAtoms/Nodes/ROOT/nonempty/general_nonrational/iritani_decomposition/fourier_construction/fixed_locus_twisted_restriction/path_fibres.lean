module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_path
import TauCeti.CategoryTheory.Triangulated.TriangleIso

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.BigJAssembly

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]
    {X Y Z : C} {s : X ⟶ Y} {r : Y ⟶ Z} {L K : List C}

/-- Transport the first triangle along an isomorphism of its source. -/
theorem TrianglePath.precomp (h : TrianglePath L s) {W : C} (e : W ≅ X) :
    TrianglePath L (e.hom ≫ s) := by
  cases h with
  | nil i => exact .nil (e ≪≫ i)
  | cons t tail =>
    have ht := distinguished_mk_of_iso t (Iso.refl _) e.symm (Iso.refl _)
    simp only [Iso.refl_inv, Iso.refl_hom, Iso.symm_inv, Iso.symm_hom, Category.id_comp,
      Category.comp_id] at ht
    rw [← Category.assoc]
    exact .cons ht tail

/-- The list of fibres of two successive paths is their concatenation. -/
theorem TrianglePath.append (h : TrianglePath L s) (g : TrianglePath K r) :
    TrianglePath (L ++ K) (s ≫ r) := by
  induction h with
  | nil i => exact g.precomp i
  | cons t _ ih =>
    rw [Category.assoc, List.cons_append]
    exact .cons t (ih g)

/-- The final isomorphism can be absorbed into the terminal identification. -/
theorem TrianglePath.postcomp (h : TrianglePath L s) (e : Y ≅ Z) :
    TrianglePath L (s ≫ e.hom) := by
  simpa only [List.append_nil] using h.append (.nil e)

variable [IsTriangulated C]

/-- Take the fibres of the successive composites with a fixed map.
Each new fibre in this comparison is the corresponding unshifted object. -/
theorem TrianglePath.fibres {E G : C} {i : E ⟶ G} {t : G ⟶ X} {u : X ⟶ E⟦(1 : ℤ)⟧}
    (h : TrianglePath (L.map fun P => P⟦(1 : ℤ)⟧) s)
    (tri : Triangle.mk i t u ∈ distTriang C) :
    ∃ (M : C) (k : M ⟶ G) (w : Y ⟶ M⟦(1 : ℤ)⟧) (c : E ⟶ M),
      Triangle.mk k (t ≫ s) w ∈ distTriang C ∧ TrianglePath L c := by
  induction L generalizing X E with
  | nil =>
    cases h with
    | nil e =>
      refine ⟨E, i, e.inv ≫ u, 𝟙 _, ?_, .nil (Iso.refl _)⟩
      simpa using distinguished_mk_of_iso tri (Iso.refl _) (Iso.refl _) e
  | cons P L ih =>
    cases h with
    | @cons _ _ _ B _ l p d b h₀ tail =>
      obtain ⟨M, k, w, mid⟩ := distinguished_cocone_triangle₁ (t ≫ p)
      let z := Triangulated.someOctahedron' (show t ≫ p = t ≫ p from rfl) tri h₀ mid
      let a : P ⟶ E := (shiftFunctor C (1 : ℤ)).preimage (-(l ≫ u))
      have step : Triangle.mk a z.m₁ z.m₃ ∈ distTriang C := by
        apply (rotate_distinguished_triangle _).mpr
        change Triangle.mk z.m₁ z.m₃ (-a⟦(1 : ℤ)⟧') ∈ distTriang C
        simpa [a] using z.mem
      obtain ⟨D, f, j, c, final, path⟩ := ih tail mid
      exact ⟨D, f, j, z.m₁ ≫ c, by rw [← Category.assoc]; exact final, .cons step path⟩

/-- Match the single normalization triangle to a sequence of node smoothings.
The absolute complexes map to a common object, with one fibre per node
on the glued side. -/
theorem cutPath {N P G S T E A : C} {n : N ⟶ P} {r : P ⟶ G} {d : G ⟶ N⟦(1 : ℤ)⟧}
    {i : E ⟶ G} {t : G ⟶ S} {u : S ⟶ E⟦(1 : ℤ)⟧}
    {j : A ⟶ P} {q : P ⟶ T} {v : T ⟶ A⟦(1 : ℤ)⟧} {s : S ⟶ T}
    (norm : Triangle.mk n r d ∈ distTriang C)
    (glued : Triangle.mk i t u ∈ distTriang C)
    (prod : Triangle.mk j q v ∈ distTriang C)
    (smooth : TrianglePath (L.map fun Q => Q⟦(1 : ℤ)⟧) s) (comm : r ≫ t ≫ s = q) :
    ∃ (M : C) (a : N ⟶ A) (b : A ⟶ M) (δ : M ⟶ N⟦(1 : ℤ)⟧) (c : E ⟶ M),
      Triangle.mk a b δ ∈ distTriang C ∧ TrianglePath L c := by
  obtain ⟨M, k, w, c, mid, path⟩ := smooth.fibres glued
  let z := Triangulated.someOctahedron' comm norm mid prod
  exact ⟨M, z.m₁, z.m₃, _, c, z.mem, path⟩

end HodgeAtoms.BigJAssembly
