module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.descend_section
public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.unique_section

public noncomputable section

universe u v

namespace HodgeAtoms

variable {ι : Type v} {n : Type*} [Fintype n] [DecidableEq n] {A C : Type u} [CommRing A]
  [CommRing C]

local notation "G" => Multiplicative (ι →₀ ℤ)

/-- Let `C` be finite and unramified over the coordinate ring of a split torus over `A`, and
suppose that homomorphisms from `C` are determined by their restriction to the torus and by
the values of a matrix. If homomorphic sections exist over a jointly injective family of
`A`-algebras, then one exists over `A`. -/
theorem torusLoops_descend [Finite ι] (s : MonoidAlgebra A G →+* C) (hs : s.Finite)
    (hu : s.FormallyUnramified) (g : Matrix n n C)
    (inj : ∀ (R : Type u) [CommRing R] (φ ψ : C →+* R),
      φ.comp s = ψ.comp s → g.map φ = g.map ψ → φ = ψ)
    {κ : Type u} (B : κ → Type u) [∀ k, CommRing (B k)] (f : ∀ k, A →+* B k)
    (hf : ∀ a, (∀ k, f k a = 0) → a = 0) (φ : ∀ k, C →+* MonoidAlgebra (B k) G)
    (hφ : ∀ k, (φ k).comp s = MonoidAlgebra.mapRingHom G (f k))
    (hm : ∀ k, IsTorusMatrix (g.map (φ k))) :
    ∃ ψ : C →+* MonoidAlgebra A G, ψ.comp s = RingHom.id _ ∧ IsTorusMatrix (g.map ψ) := by
  refine torusSection_descend s hs.to_isIntegral g (matrixEntries_generate s hs g inj)
    (fun R _ f φ ψ h1 h2 hm1 hm2 => ?_) B f hf φ hφ hm
  refine torusSection_unique s hs hu φ ψ (h1.trans h2.symm) (inj R _ _ ?_ ?_)
  · rw [RingHom.comp_assoc, h1, RingHom.comp_assoc, h2]
  · exact hm1.unit.trans hm2.unit.symm

end HodgeAtoms
