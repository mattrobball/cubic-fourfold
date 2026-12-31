module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_source_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_arrow

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
namespace HodgeAtoms.Stack

/-- The moving lift augments the invariant obstruction arrow after normalization.
The projection to the fixed part identifies the boundary of the upper triangle. -/
theorem bigJFixed_normalized_arrow {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U V S K T A B D M X Y : DerivedCategory C}
    {a : U ⟶ V} {b : V ⟶ S} {c : S ⟶ U⟦(1 : ℤ)⟧}
    {l : K ⟶ S} {r : S ⟶ T} {δ : T ⟶ K⟦(1 : ℤ)⟧}
    (abs : Triangle.mk a b c ∈ distTriang _)
    (norm : Triangle.mk l r δ ∈ distTriang _)
    (P : Retract A U) (L : Retract B V) (R : Retract D T)
    (u : U ⟶ U) (v : V ⟶ V) (s : S ⟶ S) (k : K ⟶ K) (t : T ⟶ T)
    (ha : u ≫ a = a ≫ v) (hb : v ≫ b = b ≫ s) (hc : s ≫ c = c ≫ u⟦(1 : ℤ)⟧')
    (hl : k ≫ l = l ≫ s) (hr : s ≫ r = r ≫ t) (hδ : t ≫ δ = δ ≫ k⟦(1 : ℤ)⟧')
    (hu : P.i ≫ u = 0) (hu' : u ≫ P.r = 0) (iu : IsIso (u + P.r ≫ P.i))
    (hv : L.i ≫ v = 0) (hv' : v ≫ L.r = 0) (iv : IsIso (v + L.r ≫ L.i))
    (ht : R.i ≫ t = 0) (ht' : t ≫ R.r = 0) (it : IsIso (t + R.r ≫ R.i))
    (moving : IsIso k)
    (j₀ : D ⊞ M ≅ T) (hinl : biprod.inl ≫ j₀.hom = R.i)
    {p : X ⟶ Y} {q : Y ⟶ T} {d : T ⟶ X⟦(1 : ℤ)⟧}
    (lower : Triangle.mk p q d ∈ distTriang _)
    (φ : U ⟶ X) (ψ : V ⟶ Y) (hφ : P.r ≫ P.i ≫ φ = φ)
    (haψ : a ≫ ψ = φ ≫ p) (hψq : ψ ≫ q = b ≫ r)
    (hrd : r ≫ d = c ≫ φ⟦(1 : ℤ)⟧')
    (h₀ : IsIso ((homologyFunctor C 0).map (P.i ≫ φ)))
    (h₁ : Epi ((homologyFunctor C (-1)).map (P.i ≫ φ)))
    (hz : IsZero ((homologyFunctor C 1).obj A))
    (w : M ⟶ Y) (hw : w ≫ q = biprod.inr ≫ j₀.hom) :
    ∃ e : T ⟶ A⟦(1 : ℤ)⟧,
      Triangle.mk ((P.i ≫ a ≫ L.r) ≫ biprod.inl) (biprod.desc (L.i ≫ ψ) w ≫ q) e ∈ distTriang _ ∧
      IsIso ((homologyFunctor C 0).map (biprod.desc (L.i ≫ ψ) w)) ∧
      Epi ((homologyFunctor C (-1)).map (biprod.desc (L.i ≫ ψ) w)) := by
  obtain ⟨j,hj,_,upper⟩ := bigJFixed_normalized_source_triangle abs norm P L R u v s k t
    ha hb hc hl hr hδ hu hu' iu hv hv' iv ht ht' it moving
  have first : (P.i ≫ a ≫ L.r) ≫ L.i ≫ ψ = (P.i ≫ φ) ≫ p := by
    have h := bigJFixed_projector_compatibility P L u v hu hu' hv hv' iu iv a ha
    simp only [Category.assoc, reassoc_of% h, reassoc_of% P.retract, haψ]
  have second : (L.i ≫ ψ) ≫ q = (L.i ≫ b ≫ r ≫ R.r) ≫ biprod.inl ≫ j₀.hom := by
    have h := bigJFixed_projector_compatibility L R v t hv hv' ht ht' iv it (b ≫ r)
      (by rw [← Category.assoc, hb, Category.assoc, hr, Category.assoc])
    simp only [hinl,Category.assoc,hψq]
    rw [← Category.assoc b r, h]
    simp
  have third : j₀.inv ≫ biprod.fst ≫ (j ≫ c ≫ P.r⟦(1 : ℤ)⟧') ≫ (P.i ≫ φ)⟦(1 : ℤ)⟧' = d := by
    apply (cancel_epi j₀.hom).mp
    apply biprod.hom_ext'
    · rw [Iso.hom_inv_id_assoc, biprod.inl_fst_assoc, reassoc_of% hinl,
        Category.assoc, Category.assoc, ← (shiftFunctor _ (1 : ℤ)).map_comp, hφ,
        ← hrd, ← Category.assoc, hj]
    · have hzero : q ≫ d = 0 := comp_distTriang_mor_zero₂₃ _ lower
      rw [Iso.hom_inv_id_assoc, biprod.inr_fst_assoc, zero_comp, ← Category.assoc,
        ← hw, Category.assoc, hzero, comp_zero]
  exact ⟨_, (bigJFixed_augmented_arrow upper j₀ lower (P.i ≫ φ) (L.i ≫ ψ)
    first second third h₀ h₁ hz).2 w hw⟩
end HodgeAtoms.Stack
