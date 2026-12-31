module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_path
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_zero

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HodgeAtoms.BigJAssembly

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]

/-- From the selected summand at the end of a comb with no fixed smoothing
term to the source inputs on the cotangent term: move the summand and the
squared difference operator along the identification of the end, keep the
equivariance, the two spectral conditions, the isomorphism between the
fixed summands, the vanishing of the operator on a boundary that factors
through the component projections, and the comparison of the given
complement with the moved summand. -/
theorem bigJFixed_source_comb (s : ∀ X : C, X ⟶ X)
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y)
    {n : ℕ} (Pi Yi : Fin n → C) (Ti : ∀ i, Retract (Yi i) (Pi i))
    {B T X Mm W : C} (d : B ⟶ ⨁ Pi) (J : ⨁ Pi ≅ T) (dc : T ⟶ W)
    (u : B ⟶ B) (t : ⨁ Pi ⟶ ⨁ Pi) (hut : u ≫ d = d ≫ t)
    (k : ℕ) {L : List C} (P : Retract X B)
    (hp : bigJFixed_spectral_retract ((fun v : B ⟶ B => v ≫ v)^[k] (u - s B)) P)
    (M : Retract (⨁ Yi) (⨁ Pi)) (hMr : M.r = biproduct.map fun i => (Ti i).r)
    (hm : bigJFixed_spectral_retract
      ((fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[L.length + k] (t - s (⨁ Pi))) M)
    (path : TrianglePath L (P.i ≫ d ≫ M.r)) (hL : ∀ A ∈ L, IsZero A)
    (hf : ∀ i, ∃ f : Yi i ⟶ W, (Ti i).r ≫ f = biproduct.ι Pi i ≫ J.hom ≫ dc)
    (j : (⨁ Yi) ⊞ Mm ≅ ⨁ Pi)
    (hjl : biprod.inl ≫ j.hom = biproduct.map fun i => (Ti i).i) :
    ∃ (Rd : Retract (⨁ Yi) T) (ta : T ⟶ T),
      Rd.i = M.i ≫ J.hom ∧ Rd.r = J.inv ≫ M.r ∧
      ta = J.inv ≫ (fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[L.length + k] (t - s (⨁ Pi)) ≫ J.hom ∧
      (fun v : B ⟶ B => v ≫ v)^[L.length + k] (u - s B) ≫ d ≫ J.hom = (d ≫ J.hom) ≫ ta ∧
      bigJFixed_spectral_retract ((fun v : B ⟶ B => v ≫ v)^[L.length + k] (u - s B)) P ∧
      bigJFixed_spectral_retract ta Rd ∧
      IsIso (P.i ≫ (d ≫ J.hom) ≫ Rd.r) ∧ ta ≫ dc = 0 ∧
      IsIso (biprod.inl ≫ (j ≪≫ J).hom ≫ Rd.r) := by
  have sqc : ∀ (N : ℕ) (a : B ⟶ B) (b : ⨁ Pi ⟶ ⨁ Pi), a ≫ d = d ≫ b →
      (fun v : B ⟶ B => v ≫ v)^[N] a ≫ d = d ≫ (fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[N] b := by
    intro N
    induction N with
    | zero => intro a b h; exact h
    | succ N ih =>
      intro a b h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih _ _ (by rw [Category.assoc, h, ← Category.assoc, h, Category.assoc])
  have h1 : (u - s B) ≫ d = d ≫ (t - s (⨁ Pi)) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, hut, hs]
  have hP := bigJFixed_spectral_iterate hp L.length
  rw [← Function.iterate_add_apply] at hP
  have hcomm := sqc (L.length + k) _ _ h1
  obtain ⟨sa, hsa⟩ : ∃ sa : B ⟶ B, sa = (fun v : B ⟶ B => v ≫ v)^[L.length + k] (u - s B) :=
    ⟨_, rfl⟩
  obtain ⟨tN, htN⟩ : ∃ tN : ⨁ Pi ⟶ ⨁ Pi,
      tN = (fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[L.length + k] (t - s (⨁ Pi)) := ⟨_, rfl⟩
  rw [← hsa] at hP
  rw [← hsa, ← htN] at hcomm
  rw [← htN] at hm
  rw [← hsa, ← htN]
  obtain ⟨m1, m2, m3⟩ := (bigJFixed_spectral_retract_iff _ _).1 hm
  obtain ⟨Rd, hRi, hRr⟩ : ∃ Rd : Retract (⨁ Yi) T, Rd.i = M.i ≫ J.hom ∧ Rd.r = J.inv ≫ M.r :=
    ⟨⟨M.i ≫ J.hom, J.inv ≫ M.r, by rw [Category.assoc, Iso.hom_inv_id_assoc, M.retract]⟩,
      rfl, rfl⟩
  choose f hf using hf
  have hfac : J.hom ≫ dc = M.r ≫ biproduct.desc f := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rw [hMr, biproduct.ι_map_assoc, biproduct.ι_desc, hf]
  have hmap : (biproduct.map fun i => (Ti i).i) ≫ (biproduct.map fun i => (Ti i).r) =
      𝟙 (⨁ Yi) := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rw [biproduct.ι_map_assoc, biproduct.ι_map, (Ti i).retract_assoc, Category.comp_id]
  refine ⟨Rd, J.inv ≫ tN ≫ J.hom, hRi, hRr, rfl, ?_, hP, ?_, ?_, ?_, ?_⟩
  · rw [reassoc_of% hcomm, Category.assoc, Iso.hom_inv_id_assoc]
  · refine (bigJFixed_spectral_retract_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rw [hRi, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% m1, zero_comp]
    · rw [hRr, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, m2, comp_zero]
    · have e : J.inv ≫ tN ≫ J.hom + Rd.r ≫ Rd.i = J.inv ≫ (tN + M.r ≫ M.i) ≫ J.hom := by
        rw [hRi, hRr, Preadditive.add_comp, Preadditive.comp_add]
        simp only [Category.assoc]
      rw [e]
      infer_instance
  · have e : P.i ≫ (d ≫ J.hom) ≫ Rd.r = P.i ≫ d ≫ M.r := by
      rw [hRr, Category.assoc, Iso.hom_inv_id_assoc]
    rw [e]
    exact path.isIso_of_isZero hL
  · rw [Category.assoc, Category.assoc, hfac, reassoc_of% m2, zero_comp, comp_zero]
  · have e : biprod.inl ≫ (j ≪≫ J).hom ≫ Rd.r = 𝟙 (⨁ Yi) := by
      rw [hRr, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hjl, hMr, hmap]
    rw [e]
    infer_instance

end HodgeAtoms.Stack
