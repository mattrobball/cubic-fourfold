module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_connect

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack


/-- Restriction of a marked obstruction triangle to the chosen character
retains the first and last squares with the absolute cotangent complex. -/
theorem bigJFixed_series_restrict {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {A B U V S T W Z G : C}
    (R : Retract A U) (L : Retract B V) (P : Retract W S) (Q : Retract W T)
    (a : U ⟶ V) (b : V ⟶ S) (c : S ⟶ U⟦(1 : ℤ)⟧) (e : S ≅ T)
    (Θ : V ≅ Z) (ψ : Z ⟶ G) (t : G ⟶ T)
    (hf : b ≫ e.hom = Θ.hom ≫ ψ ≫ t)
    (hb : b ≫ P.r ≫ P.i = L.r ≫ L.i ≫ b)
    (hc : c ≫ R.r⟦(1 : ℤ)⟧' ≫ R.i⟦(1 : ℤ)⟧' = P.r ≫ P.i ≫ c)
    (he : b ≫ e.hom ≫ Q.r ≫ Q.i = L.r ≫ L.i ≫ b ≫ e.hom)
    (hi : IsIso (P.i ≫ e.hom ≫ Q.r))
    (ha : a ≫ L.r ≫ L.i = R.r ≫ R.i ≫ a)
    (h : Triangle.mk (R.i ≫ a ≫ L.r) (L.i ≫ b ≫ P.r) (P.i ≫ c ≫ R.r⟦(1 : ℤ)⟧') ∈ distTriang C) :
    Θ.hom ≫ (ψ ≫ t) ≫ Q.r ≫ Q.i = L.r ≫ L.i ≫ Θ.hom ≫ ψ ≫ t ∧
    ∃ δ : W ⟶ A⟦(1 : ℤ)⟧,
      Triangle.mk (R.i ≫ a ≫ L.r) (L.i ≫ Θ.hom ≫ (ψ ≫ t) ≫ Q.r) δ ∈ distTriang C ∧
    ∀ {X : C} (φ : U ⟶ X) (p : X ⟶ G) (m : T ⟶ X⟦(1 : ℤ)⟧),
      a ≫ Θ.hom ≫ ψ = φ ≫ p → c ≫ φ⟦(1 : ℤ)⟧' = e.hom ≫ m → Q.r ≫ Q.i ≫ m = m →
      (R.i ≫ a ≫ L.r) ≫ L.i ≫ Θ.hom ≫ ψ = (R.i ≫ φ) ≫ p ∧
        δ ≫ (R.i ≫ φ)⟦(1 : ℤ)⟧' = Q.i ≫ m := by
  obtain ⟨δ,ht,hd⟩ := bigJFixed_series_connect R L P Q b c e hb hc hi h
  refine ⟨?_,δ,?_,?_⟩
  · rw [reassoc_of% hf,hf] at he
    rw [Category.assoc ψ]
    exact he
  · rw [reassoc_of% hf] at ht
    rw [Category.assoc ψ]
    exact ht
  intro X φ p m hp hm hq
  refine ⟨?_,hd φ m hm hq⟩
  simp only [Category.assoc]
  rw [reassoc_of% ha,R.retract_assoc,hp]

end HodgeAtoms.Stack
