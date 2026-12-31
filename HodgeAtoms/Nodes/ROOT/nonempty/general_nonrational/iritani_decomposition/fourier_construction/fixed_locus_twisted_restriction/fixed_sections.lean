module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_end
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arms_first
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]
  {A : C}


/-- The signed triangle on the fixed sections is compatible with
both projectors on the full restriction and the full node difference. -/
theorem bigJFixed_fixed_sections [HasBinaryBiproducts C] {n : ℕ} {B : Fin (n+1) → C} {Z : Fin n → C}
    {x : A ⟶ A} {d : ∀ i, B i ⟶ B i} {e : ∀ j, Z j ⟶ Z j}
    {r : ∀ i, A ⟶ B i} {b : ∀ j, B 0 ⟶ Z j} {c : ∀ j, B j.succ ⟶ Z j}
    (h : bigJFixed_weight_normalization B Z x d e r b c)
    {U : C} {F : Fin (n+1) → C} {N : Fin n → C}
    (L : Retract U A) (P : ∀ i, Retract (F i) (B i)) (Q : ∀ j, Retract (N j) (Z j))
    (hL : bigJFixed_spectral_retract x L)
    (hP : ∀ i, bigJFixed_spectral_retract (d i) (P i))
    (hQ : ∀ j, bigJFixed_spectral_retract (e j) (Q j))
    (hb : ∀ j, d 0 ≫ b j = b j ≫ e j)
    (hc : ∀ j, d j.succ ≫ c j = c j ≫ e j)
    {K T : C} (σ : K ≅ ⨁ Z) (τ : T ≅ ⨁ N) :
    let V := fun j : Fin n => B j.succ
    let W := fun j : Fin n => F j.succ
    let a : A ⟶ (⨁ V) ⊞ B 0 :=
      biprod.lift (biproduct.lift (f := V) (fun j => r j.succ)) (r 0)
    let z₁ := (biproduct.lift (f := Z) fun j => biproduct.π V j ≫ c j) ≫ σ.inv
    let z₂ := biproduct.lift b ≫ σ.inv
    let w₁ := (biproduct.lift (f := N) fun j => biproduct.π W j ≫ (P j.succ).i ≫ c j ≫ (Q j).r) ≫ τ.inv
    let w₂ := (biproduct.lift (f := N) fun j => (P 0).i ≫ b j ≫ (Q j).r) ≫ τ.inv
    let rr := biproduct.map (f := V) (g := W) (fun j => (P j.succ).r)
    ∃ R : Retract ((⨁ W) ⊞ F 0) ((⨁ V) ⊞ B 0),
      R.r = biprod.map rr (P 0).r ∧
      a ≫ R.r ≫ R.i = L.r ≫ L.i ≫ a ∧
      (∃ δ, Triangle.mk (L.i ≫ a ≫ R.r) (biprod.desc w₁ (-w₂)) δ ∈ distTriang C) ∧
      ∀ M : Retract T K,
        M.r ≫ τ.hom = σ.hom ≫ biproduct.map (fun j => (Q j).r) →
        M.i ≫ σ.hom = τ.hom ≫ biproduct.map (fun j => (Q j).i) →
        biprod.desc z₁ (-z₂) ≫ M.r ≫ M.i = R.r ≫ R.i ≫ biprod.desc z₁ (-z₂) ∧
        R.i ≫ biprod.desc z₁ (-z₂) ≫ M.r = biprod.desc w₁ (-w₂) := by
  intro V W a z₁ z₂ w₁ w₂ rr
  let ii := biproduct.map (f := W) (g := V) (fun j => (P j.succ).i)
  let R : Retract ((⨁ W) ⊞ F 0) ((⨁ V) ⊞ B 0) :=
    ⟨biprod.map ii (P 0).i, biprod.map rr (P 0).r, by
      apply biprod.hom_ext
      · apply biproduct.hom_ext
        intro j
        simp [ii,rr]
      · simp⟩
  have compat {X Y F G : C} {d : X ⟶ X} {e : Y ⟶ Y} {P : Retract F X} {Q : Retract G Y}
      (p : bigJFixed_spectral_retract d P) (q : bigJFixed_spectral_retract e Q)
      (f : X ⟶ Y) (eq : d ≫ f = f ≫ e) : f ≫ Q.r ≫ Q.i = P.r ≫ P.i ≫ f := by
    obtain ⟨a,b,c⟩ := (bigJFixed_spectral_retract_iff ..).mp p
    obtain ⟨u,v,w⟩ := (bigJFixed_spectral_retract_iff ..).mp q
    exact bigJFixed_projector_compatibility P Q d e a b u v c w f eq
  have ha (j) := compat hL (hP j) (r j) (((bigJFixed_weight_normalization_iff ..).mp h).1 j)
  refine ⟨R,rfl,?_,?_,?_⟩
  · apply biprod.hom_ext
    · apply biproduct.hom_ext
      intro j
      simp [a,R,rr,ii,ha]
    · simp [a,R,ha]
  · obtain ⟨δ,hδ⟩ := bigJFixed_weight_end h L P Q hL hP hQ
    have e := bigJFixed_arms_first F N (fun i => L.i ≫ r i ≫ (P i).r)
      (fun j => (P 0).i ≫ b j ≫ (Q j).r) (fun j => (P j.succ).i ≫ c j ≫ (Q j).r) τ hδ
    have eq : L.i ≫ a ≫ R.r = biprod.lift
        (biproduct.lift (f := W) (fun j => L.i ≫ r j.succ ≫ (P j.succ).r))
        (L.i ≫ r 0 ≫ (P 0).r) := by
      apply biprod.hom_ext
      · apply biproduct.hom_ext
        intro j
        simp [a,R,rr]
      · simp [a,R]
    rw [eq]
    exact ⟨_,e⟩
  · intro M hr hi
    have eb (j) := compat (hP 0) (hQ j) (b j) (hb j)
    have ec (j) := compat (hP j.succ) (hQ j) (c j) (hc j)
    constructor
    · rw [← cancel_mono σ.hom]
      apply biprod.hom_ext' <;> apply biproduct.hom_ext <;> intro j
      all_goals simp [hi, hr, R, ii, rr, z₁, z₂, eb, ec, reassoc_of% hi, reassoc_of% hr]
    · rw [← cancel_mono τ.hom]
      apply biprod.hom_ext' <;> apply biproduct.hom_ext <;> intro j
      all_goals simp [R,ii,z₁,z₂,w₁,w₂,hr,reassoc_of% hr]

end HodgeAtoms.Stack
