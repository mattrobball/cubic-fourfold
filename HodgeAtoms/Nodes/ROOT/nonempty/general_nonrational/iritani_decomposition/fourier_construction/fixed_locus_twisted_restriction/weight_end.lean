module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_normalization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.summand_transport
import TauCeti.CategoryTheory.Triangulated.TriangleIso

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]
  {A : C}

/-- On the glued obstruction object use the prescribed weight retract. Uniqueness
of the projector for the iterated difference makes each restricted arrow the projection
of the original restriction, independently of the intermediate lifts. -/
theorem bigJFixed_weight_end {n : ℕ} {B : Fin (n+1) → C} {Z : Fin n → C}
    {x : A ⟶ A} {d : ∀ i, B i ⟶ B i} {e : ∀ j, Z j ⟶ Z j}
    {r : ∀ i, A ⟶ B i} {b : ∀ j, B 0 ⟶ Z j} {c : ∀ j, B j.succ ⟶ Z j}
    (h : bigJFixed_weight_normalization B Z x d e r b c)
    {U : C} {F : Fin (n+1) → C} {N : Fin n → C}
    (L : Retract U A) (P : ∀ i, Retract (F i) (B i)) (Q : ∀ j, Retract (N j) (Z j))
    (hL : bigJFixed_spectral_retract x L)
    (hP : ∀ i, bigJFixed_spectral_retract (d i) (P i))
    (hQ : ∀ j, bigJFixed_spectral_retract (e j) (Q j)) :
    ∃ δ : (⨁ N) ⟶ U⟦(1 : ℤ)⟧,
      Triangle.mk (biproduct.lift fun i => L.i ≫ r i ≫ (P i).r)
        (biproduct.lift fun j =>
          biproduct.π F 0 ≫ (P 0).i ≫ b j ≫ (Q j).r -
          biproduct.π F j.succ ≫ (P j.succ).i ≫ c j ≫ (Q j).r) δ ∈ distTriang C := by
  obtain ⟨W,M,s,δ,hM,hs,ht⟩ := ((bigJFixed_weight_normalization_iff ..).mp h).2 F N P Q hP hQ
  obtain ⟨hi,hp,hu⟩ := (bigJFixed_spectral_retract_iff ..).mp (bigJFixed_spectral_iterate hL n)
  obtain ⟨hj,hq,hv⟩ := (bigJFixed_spectral_retract_iff ..).mp hM
  have he := bigJFixed_projector_compatibility L M _ _ hi hp hj hq hu hv (𝟙 A) (by simp)
  obtain ⟨κ,hκ⟩ := exists_retract_iso_of_idempotent (𝟭 C) M L (Iso.refl A)
    (by simpa using he.symm)
  change κ.hom ≫ M.i = L.i ≫ 𝟙 A at hκ
  rw [Category.comp_id] at hκ
  have hk : κ.hom ≫ biproduct.lift s = biproduct.lift (fun i => L.i ≫ r i ≫ (P i).r) := by
    apply biproduct.hom_ext
    intro i
    rw [Category.assoc, biproduct.lift_π, biproduct.lift_π, ← hκ, Category.assoc,
      ← Category.assoc M.i, hs, Category.assoc (s i), (P i).retract, Category.comp_id]
  refine ⟨δ ≫ κ.inv⟦(1 : ℤ)⟧', ?_⟩
  rw [← hk]
  exact distinguished_mk_of_iso₁ ht κ.symm

end HodgeAtoms.Stack
