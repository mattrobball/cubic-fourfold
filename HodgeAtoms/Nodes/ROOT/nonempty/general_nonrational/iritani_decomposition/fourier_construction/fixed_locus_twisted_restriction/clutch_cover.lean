module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- A finite universal gluing by closed immersions is covered on points by its pieces. -/
theorem bigJFixed_clutch_cover {I W : Type} [Finite I] {Q S : Scheme.{0}}
    (X : I → Scheme.{0}) (j : ∀ i, X i ⟶ Q) [∀ i, IsClosedImmersion (j i)]
    (a b : W → I) (s : ∀ w, S ⟶ X (a w)) (t : ∀ w, S ⟶ X (b w))
    (hi : ∀ w, s w ≫ j (a w) = t w ≫ j (b w))
    (univ : ∀ (Z : Scheme.{0}) (f : ∀ i, X i ⟶ Z), (∀ w, s w ≫ f (a w) = t w ≫ f (b w)) →
      ∃! F : Q ⟶ Z, ∀ i, j i ≫ F = f i) (z : Q) : ∃ i, z ∈ Set.range (j i) := by
  classical
  let := Fintype.ofFinite I
  by_contra hn
  have aux (u : Finset I) : ∃ J : Q.IdealSheafData, z ∉ J.support ∧ ∀ i ∈ u, J ≤ (j i).ker := by
    induction u using Finset.induction_on with
    | empty => exact ⟨⊤, fun h => h, by simp⟩
    | @insert i u _ ih =>
      obtain ⟨J, hz, hJ⟩ := ih
      have h : z ∉ ((j i).ker.support : Set Q) := by
        rw [Scheme.Hom.support_ker, (j i).isClosedEmbedding.isClosed_range.closure_eq]
        exact fun e => hn ⟨i, e⟩
      refine ⟨(j i).ker * J, fun hx => Or.elim hx h hz, ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact fun _ => Ideal.mul_le_left
      · exact le_trans (show _ ≤ J from fun _ => Ideal.mul_le_right) (hJ l hl)
  obtain ⟨J, hz, hJ⟩ := aux Finset.univ
  have hj (i : I) : J.subschemeι.ker ≤ (j i).ker := by
    rw [J.ker_subschemeι]
    exact hJ i (Finset.mem_univ _)
  let f := fun i => IsClosedImmersion.lift J.subschemeι (j i) (hj i)
  have hf (i) : f i ≫ J.subschemeι = j i := IsClosedImmersion.lift_fac ..
  obtain ⟨F, hF, _⟩ := univ J.subscheme f (fun w => by
    apply (cancel_mono J.subschemeι).mp
    rw [Category.assoc, hf, Category.assoc, hf, hi])
  have eq : F ≫ J.subschemeι = 𝟙 Q := (univ Q j hi).unique
    (fun i => by rw [← Category.assoc, hF, hf]) (fun _ => Category.comp_id _)
  apply hz
  change z ∈ (J.support : Set Q)
  rw [← J.range_subschemeι]
  exact ⟨F z, by rw [← Scheme.Hom.comp_apply, eq]; rfl⟩

end HodgeAtoms
