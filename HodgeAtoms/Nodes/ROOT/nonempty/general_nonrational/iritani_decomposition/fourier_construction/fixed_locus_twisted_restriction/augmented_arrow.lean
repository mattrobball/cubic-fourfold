module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_homology

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
namespace HodgeAtoms.Stack

/-- For the full prestable base, add the complementary shifted domain complex
to the fixed relative map complex. Any lift of that complementary inclusion
gives an obstruction arrow, with the prescribed fixed restriction. -/
theorem bigJFixed_augmented_arrow {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {E G T M S L R : DerivedCategory C}
    {i : E ⟶ G} {b : G ⟶ T} {c : T ⟶ E⟦(1 : ℤ)⟧}
    (upper : Triangle.mk i b c ∈ distTriang _) (j : T ⊞ M ≅ S)
    {p : L ⟶ R} {q : R ⟶ S} {d : S ⟶ L⟦(1 : ℤ)⟧}
    (lower : Triangle.mk p q d ∈ distTriang _)
    (φ : E ⟶ L) (ψ : G ⟶ R)
    (a : i ≫ ψ = φ ≫ p) (h : ψ ≫ q = b ≫ biprod.inl ≫ j.hom)
    (k : j.inv ≫ biprod.fst ≫ c ≫ φ⟦(1 : ℤ)⟧' = d)
    (h₀ : IsIso ((homologyFunctor C 0).map φ))
    (h₁ : Epi ((homologyFunctor C (-1)).map φ))
    (hz : IsZero ((homologyFunctor C 1).obj E)) :
    (∃ v : M ⟶ R, v ≫ q = biprod.inr ≫ j.hom) ∧
    ∀ v : M ⟶ R, v ≫ q = biprod.inr ≫ j.hom →
      Triangle.mk (i ≫ biprod.inl) (biprod.desc ψ v ≫ q)
        (j.inv ≫ biprod.fst ≫ c) ∈ distTriang _ ∧
      IsIso ((homologyFunctor C 0).map (biprod.desc ψ v)) ∧
      Epi ((homologyFunctor C (-1)).map (biprod.desc ψ v)) := by
  constructor
  · have z : (biprod.inr ≫ j.hom) ≫ d = 0 := by rw [← k]; simp
    obtain ⟨v,hv⟩ := Triangle.coyoneda_exact₃ _ lower _ z
    exact ⟨v, hv.symm⟩
  intro v hv
  have eq : biprod.desc ψ v ≫ q = biprod.map b (𝟙 M) ≫ j.hom := by
    ext <;> simp [h, hv]
  have ht := bigJFixed_augmented_triangle upper j
  rw [← eq] at ht
  let f : Triangle.mk (i ≫ biprod.inl) (biprod.desc ψ v ≫ q)
      (j.inv ≫ biprod.fst ≫ c) ⟶ Triangle.mk p q d :=
    { hom₁ := φ
      hom₂ := biprod.desc ψ v
      hom₃ := 𝟙 S
      comm₁ := by simp [a]
      comm₂ := by simp
      comm₃ := by simp [k] }
  exact ⟨ht, bigJFixed_augmented_homology ht lower f (show IsIso (𝟙 S) by infer_instance)
    h₁ h₀ (hz.mono _)⟩

end HodgeAtoms.Stack
