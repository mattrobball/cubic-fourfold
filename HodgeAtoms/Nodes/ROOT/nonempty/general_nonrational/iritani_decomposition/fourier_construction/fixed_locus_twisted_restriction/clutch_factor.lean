module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- A map into a finite scheme gluing factors through the specified piece
if it avoids every other piece on a schematically dense open of its own. -/
theorem bigJFixed_clutch_factor {I W : Type} [Finite I] {Q S : Scheme.{0}}
    (X : I → Scheme.{0}) (j : ∀ i, X i ⟶ Q) [∀ i, IsClosedImmersion (j i)]
    (a b : W → I) (s : ∀ w, S ⟶ X (a w)) (t : ∀ w, S ⟶ X (b w))
    (hi : ∀ w, s w ≫ j (a w) = t w ≫ j (b w))
    (univ : ∀ (Z : Scheme.{0}) (f : ∀ i, X i ⟶ Z), (∀ w, s w ≫ f (a w) = t w ≫ f (b w)) →
      ∃! F : Q ⟶ Z, ∀ i, j i ≫ F = f i)
    (l : I) {V : Scheme.{0}} (v : V ⟶ Q)
    (avoid : ∀ i, i ≠ l → ∃ U : V.Opens, U.ι.ker = ⊥ ∧ ∀ x ∈ U, v x ∉ Set.range (j i)) :
    ∃ f : V ⟶ X l, f ≫ j l = v := by
  classical
  let := Fintype.ofFinite I
  have aux (u : Finset I) (J : Q.IdealSheafData)
      (h : ∀ i ∉ u, J ≤ (j i).ker) (hl : J ≤ (j l).ker) : J ≤ v.ker := by
    induction u using Finset.induction_on generalizing J with
    | empty =>
      have hj (i : I) : J.subschemeι.ker ≤ (j i).ker := by
        rw [J.ker_subschemeι]
        exact h i (by simp)
      let f := fun i => IsClosedImmersion.lift J.subschemeι (j i) (hj i)
      have hf (i) : f i ≫ J.subschemeι = j i := IsClosedImmersion.lift_fac ..
      obtain ⟨F, hF, _⟩ := univ J.subscheme f (fun w => by
        apply (cancel_mono J.subschemeι).mp
        rw [Category.assoc, hf, Category.assoc, hf, hi])
      have eq : F ≫ J.subschemeι = 𝟙 Q := (univ Q j hi).unique
        (fun i => by rw [← Category.assoc, hF, hf]) (fun _ => Category.comp_id _)
      have hv := Scheme.Hom.le_ker_comp (v ≫ F) J.subschemeι
      rwa [J.ker_subschemeι,Category.assoc,eq,Category.comp_id] at hv
    | @insert i u _ ih =>
      by_cases e : i = l
      · apply ih J _ hl
        intro k hk
        by_cases ek : k = l
        · exact ek.symm ▸ hl
        exact h k (by simp [e,ek,hk])
      obtain ⟨U,hd,ha⟩ := avoid i e
      have hk : (j i).ker * J ≤ v.ker := by
        apply ih _ _ (le_trans (show _ ≤ J from fun _ => Ideal.mul_le_right) hl)
        intro k hku
        by_cases ek : k = i
        · subst k
          exact fun _ => Ideal.mul_le_left
        exact le_trans (show _ ≤ J from fun _ => Ideal.mul_le_right) (h k (by simp [ek,hku]))
      let w := U.ι ≫ v
      have hw : w.ker = v.ker := by
        unfold w
        rw [ Scheme.Hom.ker_comp,hd,Scheme.IdealSheafData.map_bot]
      have top : (j i).ker.comap w = ⊤ := by
        rw [← Scheme.IdealSheafData.support_eq_bot_iff,Scheme.IdealSheafData.support_comap]
        apply bot_unique
        intro z hz
        change w z ∈ ((j i).ker.support : Set Q) at hz
        rw [Scheme.Hom.support_ker,(j i).isClosedEmbedding.isClosed_range.closure_eq] at hz
        exact (ha z.1 z.2 hz).elim
      rw [← hw] at hk ⊢
      rw [← Scheme.IdealSheafData.map_bot w] at hk ⊢
      rw [Scheme.IdealSheafData.le_map_iff_comap_le] at hk ⊢
      rwa [Scheme.IdealSheafData.comap_mul,top,Scheme.IdealSheafData.top_mul] at hk
  have hv := aux Finset.univ (j l).ker (by simp) le_rfl
  exact ⟨IsClosedImmersion.lift (j l) v hv,IsClosedImmersion.lift_fac ..⟩
end HodgeAtoms
