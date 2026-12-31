module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_normalization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_transport
import Mathlib.Algebra.BigOperators.Fin

public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The sum of a family is the sum of the family with all members but the first permuted. -/
theorem bigJFixed_sum_reindex {n : ℕ} (F : Fin (n+1) → C) (σ : Fin n ≃ Fin n) :
    ∃ e : (⨁ (Fin.cons (α := fun _ : Fin (n+1) => C) (F 0) fun j => F (σ j).succ)) ≅ ⨁ F,
      e.inv ≫ biproduct.π _ 0 = biproduct.π F 0 ∧
      ∀ j : Fin n, e.inv ≫ biproduct.π _ j.succ = biproduct.π F (σ j).succ := by
  classical
  let F' : Fin (n+1) → C := Fin.cons (α := fun _ => C) (F 0) fun j => F (σ j).succ
  let p : ∀ i, (⨁ F) ⟶ F' i :=
    Fin.cons (α := fun i => (⨁ F) ⟶ F' i) (biproduct.π F 0) fun j => biproduct.π F (σ j).succ
  let q : ∀ i, F' i ⟶ ⨁ F :=
    Fin.cons (α := fun i => F' i ⟶ ⨁ F) (biproduct.ι F 0) fun j => biproduct.ι F (σ j).succ
  have pq : ∀ i k, q i ≫ p k = biproduct.ι F' i ≫ biproduct.π F' k := by
    refine Fin.cases (Fin.cases ?_ fun k => ?_) fun j => Fin.cases ?_ fun k => ?_
    · exact (biproduct.ι_π_self F 0).trans (biproduct.ι_π_self F' 0).symm
    · exact (biproduct.ι_π_ne F (Fin.succ_ne_zero _).symm).trans
        (biproduct.ι_π_ne F' (Fin.succ_ne_zero _).symm).symm
    · exact (biproduct.ι_π_ne F (Fin.succ_ne_zero _)).trans
        (biproduct.ι_π_ne F' (Fin.succ_ne_zero _)).symm
    · by_cases h : j = k
      · subst h
        exact (biproduct.ι_π_self F (σ j).succ).trans (biproduct.ι_π_self F' j.succ).symm
      · exact (biproduct.ι_π_ne F fun a => h (σ.injective (Fin.succ_injective _ a))).trans
          (biproduct.ι_π_ne F' fun a => h (Fin.succ_injective _ a)).symm
  refine ⟨⟨biproduct.desc q,biproduct.lift p,?_,?_⟩,biproduct.lift_π _ _,fun j => biproduct.lift_π _ _⟩
  · refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun k => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (fun z => biproduct.ι F' i ≫ z)
      ((Category.assoc _ _ _).trans (congrArg (fun z => biproduct.desc q ≫ z) (biproduct.lift_π p k)))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ p k) (biproduct.ι_desc q i)).trans
      ((pq i k).trans ?_))
    exact congrArg (fun z => z ≫ biproduct.π F' k) (Category.comp_id _).symm
  · rw [biproduct.lift_desc,Fin.sum_univ_succ,← biproduct.total,Fin.sum_univ_succ]
    exact congrArg (fun z => biproduct.π F 0 ≫ biproduct.ι F 0 + z)
      (Equiv.sum_comp σ fun j => biproduct.π F j.succ ≫ biproduct.ι F j.succ)

/-- **The normalization in another order of the arms and with isomorphic nodes.** If the
normalization holds for the arms in a permuted order, it holds for the arms in their own order, and
every node may be replaced by an isomorphic one. -/
theorem bigJFixed_weight_reindex {n : ℕ} {A B₀ : C} {BA Z Z' : Fin n → C} (σ : Fin n ≃ Fin n)
    (ζ : ∀ j, Z j ≅ Z' j) (x : A ⟶ A) (d₀ : B₀ ⟶ B₀) (dA : ∀ j, BA j ⟶ BA j) (e : ∀ j, Z j ⟶ Z j)
    (r₀ : A ⟶ B₀) (rA : ∀ j, A ⟶ BA j) (b : ∀ j, B₀ ⟶ Z j) (c : ∀ j, BA j ⟶ Z j)
    (h : bigJFixed_weight_normalization (Fin.cons (α := fun _ : Fin (n+1) => C) B₀ fun j => BA (σ j))
      (fun j => Z (σ j)) x
      (Fin.cons (α := fun i => (Fin.cons (α := fun _ : Fin (n+1) => C) B₀ (fun j => BA (σ j)) i : C) ⟶
        Fin.cons (α := fun _ : Fin (n+1) => C) B₀ (fun j => BA (σ j)) i) d₀ fun j => dA (σ j))
      (fun j => e (σ j))
      (Fin.cons (α := fun i => A ⟶ Fin.cons (α := fun _ : Fin (n+1) => C) B₀ (fun j => BA (σ j)) i)
        r₀ fun j => rA (σ j))
      (fun j => b (σ j)) (fun j => c (σ j))) :
    bigJFixed_weight_normalization (Fin.cons (α := fun _ : Fin (n+1) => C) B₀ BA) Z' x
      (Fin.cons (α := fun i => (Fin.cons (α := fun _ : Fin (n+1) => C) B₀ BA i : C) ⟶
        Fin.cons (α := fun _ : Fin (n+1) => C) B₀ BA i) d₀ dA)
      (fun j => (ζ j).inv ≫ e j ≫ (ζ j).hom)
      (Fin.cons (α := fun i => A ⟶ Fin.cons (α := fun _ : Fin (n+1) => C) B₀ BA i) r₀ rA)
      (fun j => b j ≫ (ζ j).hom) (fun j => c j ≫ (ζ j).hom) := by
  obtain ⟨h₁,h₂⟩ := (bigJFixed_weight_normalization_iff ..).mp h
  refine (bigJFixed_weight_normalization_iff ..).mpr ⟨?_,fun F N P Q hP hQ => ?_⟩
  · refine Fin.cases (h₁ 0) fun j => ?_
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact h₁ i.succ
  let F' : Fin (n+1) → C := Fin.cons (α := fun _ => C) (F 0) fun j => F (σ j).succ
  let P' : ∀ i, Retract (F' i) (Fin.cons (α := fun _ : Fin (n+1) => C) B₀ (fun j => BA (σ j)) i) :=
    Fin.cons (α := fun i => Retract (F' i) (Fin.cons (α := fun _ : Fin (n+1) => C) B₀ (fun j => BA (σ j)) i))
      (P 0) fun j => P (σ j).succ
  obtain ⟨W,M,s,δ,hM,hs,ht⟩ := h₂ F' (fun j => N (σ j)) P'
    (fun j => (Q (σ j)).trans (ζ (σ j)).symm.retract)
    (Fin.cases (hP 0) fun j => hP (σ j).succ)
    (fun j => by
      have h := bigJFixed_spectral_transport (Q (σ j)) (ζ (σ j)) _ (hQ (σ j))
      rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id] at h
      exact h)
  obtain ⟨eF,eF0,eFs⟩ := bigJFixed_sum_reindex F σ
  let eN : (⨁ fun j => N (σ j)) ≅ ⨁ N := biproduct.reindex σ N
  have eNs : ∀ j, eN.inv ≫ biproduct.π (fun j => N (σ j)) j = biproduct.π N (σ j) := fun j =>
    biproduct.lift_π _ _
  let s' : ∀ i, W ⟶ F i := fun i => biproduct.lift s ≫ eF.hom ≫ biproduct.π F i
  have s0 : s' 0 = s 0 := by
    change biproduct.lift s ≫ eF.hom ≫ biproduct.π F 0 = _
    rw [← eF0]
    exact (congrArg (fun z => biproduct.lift s ≫ z) (Iso.hom_inv_id_assoc eF _)).trans (biproduct.lift_π _ _)
  have ss : ∀ j, s' (σ j).succ = s j.succ := fun j => by
    change biproduct.lift s ≫ eF.hom ≫ biproduct.π F (σ j).succ = _
    rw [← eFs]
    exact (congrArg (fun z => biproduct.lift s ≫ z) (Iso.hom_inv_id_assoc eF _)).trans (biproduct.lift_π _ _)
  have sl : biproduct.lift s' = biproduct.lift s ≫ eF.hom :=
    biproduct.hom_ext _ _ fun i => (biproduct.lift_π _ _).trans (Category.assoc _ _ _).symm
  refine ⟨W,M,s',eN.inv ≫ δ,hM,?_,?_⟩
  · refine Fin.cases ((hs 0).trans (congrArg (fun z => z ≫ (P 0).i) s0.symm)) fun j => ?_
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact (hs i.succ).trans (congrArg (fun z => z ≫ (P (σ i).succ).i) (ss i).symm)
  · refine isomorphic_distinguished _ ht _ (Triangle.isoMk _ _ (Iso.refl _) eF.symm eN.symm ?_ ?_ ?_)
    · change biproduct.lift s' ≫ eF.inv = 𝟙 _ ≫ biproduct.lift s
      rw [sl,Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp]
    · refine biproduct.hom_ext _ _ fun j => ?_
      change (biproduct.lift _ ≫ eN.inv) ≫ _ = (eF.inv ≫ biproduct.lift _) ≫ _
      refine (Category.assoc _ _ _).trans ((congrArg (fun z => biproduct.lift _ ≫ z) (eNs j)).trans
        ((biproduct.lift_π _ _).trans (Eq.symm ((Category.assoc _ _ _).trans
          ((congrArg (fun z => eF.inv ≫ z) (biproduct.lift_π _ _)).trans
            ((Preadditive.comp_sub ..).trans ?_))))))
      refine congrArg₂ (fun y z => y - z)
        ((Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) eF0).trans ?_))
        ((Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) (eFs j)).trans ?_))
      · exact congrArg (fun z => biproduct.π F 0 ≫ (P 0).i ≫ z) (Category.assoc _ _ _).symm
      · exact congrArg (fun z => biproduct.π F (σ j).succ ≫ (P (σ j).succ).i ≫ z) (Category.assoc _ _ _).symm
    · change (eN.inv ≫ δ) ≫ (𝟙 W)⟦(1 : ℤ)⟧' = eN.inv ≫ δ
      rw [CategoryTheory.Functor.map_id,Category.comp_id]

end HodgeAtoms.Stack
