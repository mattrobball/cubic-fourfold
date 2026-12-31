module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack


variable {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {A B U V S T W Z G : C}
    (R : Retract A U) (L : Retract B V) (Q : Retract W T)
    (a : U ⟶ V) (c : S ⟶ U⟦(1 : ℤ)⟧) (e : S ≅ T)
    (Θ : V ≅ Z) (ψ : Z ⟶ G) (t : G ⟶ T) (d : V ⟶ V) (x : T ⟶ T)

/-- The relative and domain projectors on one weight, with a single
connecting map for the weight triangle and absolute comparison. -/
def bigJFixed_series_summand : Prop :=
  bigJFixed_spectral_retract d L ∧
  bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) Q ∧
  Θ.hom ≫ (ψ ≫ t) ≫ Q.r ≫ Q.i = L.r ≫ L.i ≫ Θ.hom ≫ ψ ≫ t ∧
  ∃ δ : W ⟶ A⟦(1 : ℤ)⟧,
    Triangle.mk (R.i ≫ a ≫ L.r) (L.i ≫ Θ.hom ≫ (ψ ≫ t) ≫ Q.r) δ ∈ distTriang C ∧
  ∀ {X : C} (φ : U ⟶ X) (p : X ⟶ G) (m : T ⟶ X⟦(1 : ℤ)⟧),
    a ≫ Θ.hom ≫ ψ = φ ≫ p → c ≫ φ⟦(1 : ℤ)⟧' = e.hom ≫ m → Q.r ≫ Q.i ≫ m = m →
    (R.i ≫ a ≫ L.r) ≫ L.i ≫ Θ.hom ≫ ψ = (R.i ≫ φ) ≫ p ∧
      δ ≫ (R.i ≫ φ)⟦(1 : ℤ)⟧' = Q.i ≫ m

end HodgeAtoms.Stack
