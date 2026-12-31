module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_evaluation
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- A restriction respecting the two projectors transports a surviving
evaluation and kills its moving part after projection to the fixed tangent. -/
theorem bigJFixed_surviving_evaluation {C : Type*} [Category* C] [Preadditive C]
    {U V A B Z K D : C} (P : Retract A U) (F : Retract B V) (q : U ⟶ V)
    (hq : q ≫ F.r ≫ F.i = P.r ≫ P.i ≫ q)
    (d : V ⟶ V) (hd : d ≫ F.r = 0) (hs : Epi (d + F.r ≫ F.i))
    (z : V ⟶ Z) (change : Z ⟶ K) (inj : D ⟶ K) (out : Z ⟶ D)
    (w : B ⟶ D) (hi : F.i ≫ z ≫ change = w ≫ inj) (he : d ≫ z ≫ out = 0) :
    P.i ≫ q ≫ z ≫ change = (P.i ≫ q ≫ F.r ≫ w) ≫ inj ∧
    ∀ b : U ⟶ U, b ≫ P.r = 0 → b ≫ q ≫ z ≫ out = 0 := by
  have hf : z ≫ out = F.r ≫ F.i ≫ z ≫ out := by
    apply (cancel_epi (d + F.r ≫ F.i)).mp
    simp only [Preadditive.add_comp, he, reassoc_of% hd, zero_comp, zero_add,
      Category.assoc, F.retract_assoc]
  constructor
  · simp only [Category.assoc, ← hi, reassoc_of% hq, P.retract_assoc]
  · intro b hb
    rw [hf, reassoc_of% hq, reassoc_of% hb, zero_comp]

/-- A single normalized retract works for all markings surviving on the
left arm. The complementary projector supplies the next moving operator. -/
theorem bigJFixed_binary_survivors
    {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]
    {U V₁ V₂ Z Y₁ Y₂ D : C} {a : U ⟶ V₁ ⊞ V₂} {δ : Z ⟶ U⟦(1 : ℤ)⟧}
    {z₁ : V₁ ⟶ Z} {z₂ : V₂ ⟶ Z}
    (norm : Triangle.mk a (biprod.desc z₁ (-z₂)) δ ∈ distTriang C)
    (F : Retract Y₁ V₁) (G : Retract Y₂ V₂) (N : Retract D Z)
    (w₁ : Y₁ ⟶ D) (w₂ : Y₂ ⟶ D)
    (i₁ : F.i ≫ z₁ = w₁ ≫ N.i) (i₂ : G.i ≫ z₂ = w₂ ≫ N.i)
    (d₁ : V₁ ⟶ V₁) (d₂ : V₂ ⟶ V₂)
    (h₁ : d₁ ≫ F.r = 0) (h₂ : d₂ ≫ G.r = 0)
    (s₁ : Epi (d₁ + F.r ≫ F.i)) (s₂ : Epi (d₂ + G.r ≫ G.i))
    (e₁ : d₁ ≫ z₁ ≫ N.r = 0) (e₂ : d₂ ≫ z₂ ≫ N.r = 0) :
    ∃ (R : Retract (Y₁ ⊞ Y₂) (V₁ ⊞ V₂)) (A : C) (P : Retract A U),
      R.r = biprod.map F.r G.r ∧ R.i = biprod.map F.i G.i ∧
      a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a ∧
      biprod.desc z₁ (-z₂) ≫ N.r ≫ N.i = R.r ≫ R.i ≫ biprod.desc z₁ (-z₂) ∧
      δ ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δ ∧
      R.i ≫ biprod.desc z₁ (-z₂) ≫ N.r = biprod.desc w₁ (-w₂) ∧
      (𝟙 U - P.r ≫ P.i) ≫ P.r = 0 ∧ Epi ((𝟙 U - P.r ≫ P.i) + P.r ≫ P.i) ∧
      ∀ {Z' K D' : C} (z : V₁ ⟶ Z') (change : Z' ⟶ K) (inj : D' ⟶ K) (out : Z' ⟶ D')
        (w : Y₁ ⟶ D'), F.i ≫ z ≫ change = w ≫ inj → d₁ ≫ z ≫ out = 0 →
        ∃ w' : A ⟶ D', P.i ≫ a ≫ biprod.fst ≫ z ≫ change = w' ≫ inj ∧
          (𝟙 U - P.r ≫ P.i) ≫ a ≫ biprod.fst ≫ z ≫ out = 0 := by
  obtain ⟨R,A,P,hr,hi,ha,hb,hc,hw⟩ :=
    bigJFixed_binary_evaluation norm F G N w₁ w₂ i₁ i₂ d₁ d₂ h₁ h₂ s₁ s₂ e₁ e₂
  have hp : (𝟙 U - P.r ≫ P.i) ≫ P.r = 0 := by
    simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc, P.retract,
      Category.comp_id, sub_self]
  have hq : (a ≫ biprod.fst) ≫ F.r ≫ F.i = P.r ≫ P.i ≫ a ≫ biprod.fst := by
    simpa only [hr, hi, Category.assoc, biprod.map_fst, biprod.map_fst_assoc] using
      congrArg (fun f => f ≫ biprod.fst) ha
  refine ⟨R,A,P,hr,hi,ha,hb,hc,hw,hp,?_,?_⟩
  · rw [sub_add_cancel]
    infer_instance
  · intro Z' K D' z change inj out w hw he
    obtain ⟨h,h'⟩ := bigJFixed_surviving_evaluation P F (a ≫ biprod.fst) hq
      d₁ h₁ s₁ z change inj out w hw he
    refine ⟨P.i ≫ (a ≫ biprod.fst) ≫ F.r ≫ w, ?_, ?_⟩
    · simpa only [Category.assoc] using h
    · simpa only [Category.assoc] using h' _ hp

end HodgeAtoms.Stack
