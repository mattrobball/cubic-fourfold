module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_triangle

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack


/-- Transport the last vertex of a projected triangle, keeping the
connecting map compatible with every invariant absolute boundary. -/
theorem bigJFixed_series_connect {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {A B U V S T W : C}
    (R : Retract A U) (L : Retract B V) (P : Retract W S) (Q : Retract W T)
    {a : A ⟶ B} (b : V ⟶ S) (c : S ⟶ U⟦(1 : ℤ)⟧) (e : S ≅ T)
    (hb : b ≫ P.r ≫ P.i = L.r ≫ L.i ≫ b)
    (hc : c ≫ R.r⟦(1 : ℤ)⟧' ≫ R.i⟦(1 : ℤ)⟧' = P.r ≫ P.i ≫ c)
    (hi : IsIso (P.i ≫ e.hom ≫ Q.r))
    (h : Triangle.mk a (L.i ≫ b ≫ P.r) (P.i ≫ c ≫ R.r⟦(1 : ℤ)⟧') ∈ distTriang C) :
    ∃ δ : W ⟶ A⟦(1 : ℤ)⟧, Triangle.mk a (L.i ≫ b ≫ e.hom ≫ Q.r) δ ∈ distTriang C ∧
    ∀ {X : C} (φ : U ⟶ X) (m : T ⟶ X⟦(1 : ℤ)⟧),
      c ≫ φ⟦(1 : ℤ)⟧' = e.hom ≫ m → Q.r ≫ Q.i ≫ m = m →
      δ ≫ (R.i ≫ φ)⟦(1 : ℤ)⟧' = Q.i ≫ m := by
  let g := asIso (P.i ≫ e.hom ≫ Q.r)
  refine ⟨g.inv ≫ P.i ≫ c ≫ R.r⟦(1 : ℤ)⟧',?_,?_⟩
  · refine isomorphic_distinguished _ h _
      (Triangle.isoMk _ _ (Iso.refl A) (Iso.refl B) g ?_ ?_ ?_).symm
    · simp
    · change (L.i ≫ b ≫ P.r) ≫ (P.i ≫ e.hom ≫ Q.r) = 𝟙 _ ≫ L.i ≫ b ≫ e.hom ≫ Q.r
      simp only [Category.assoc,Category.id_comp]
      rw [← Category.assoc P.r, ← Category.assoc b, hb]
      simp only [Category.assoc,L.retract_assoc]
    · change (P.i ≫ c ≫ R.r⟦(1 : ℤ)⟧') ≫ (𝟙 A)⟦(1 : ℤ)⟧' = g.hom ≫ g.inv ≫ _
      rw [CategoryTheory.Functor.map_id,Category.comp_id,Iso.hom_inv_id_assoc]
  intro X φ m hφ hm
  rw [Category.assoc, Iso.inv_comp_eq]
  change _ = (P.i ≫ e.hom ≫ Q.r) ≫ Q.i ≫ m
  simp only [CategoryTheory.Functor.map_comp,Category.assoc]
  rw [reassoc_of% hc,P.retract_assoc,hφ,hm]

end HodgeAtoms.Stack
