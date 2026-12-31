module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import StacksFrontier.CategoryTheory.Triangulated.Elementary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_complement

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]

/-- The second summand of a splitting along a retract is a retract, with the complementary projector. -/
theorem bigJFixed_complement_projector [HasBinaryBiproducts C] {A N U : C} (R : Retract A U) (k : A ⊞ N ≅ U)
    (h : biprod.inl ≫ k.hom = R.i) (h' : k.inv ≫ biprod.fst = R.r) :
    ∃ L : Retract N U, L.i = biprod.inr ≫ k.hom ∧ L.r = k.inv ≫ biprod.snd ∧
      L.r ≫ L.i = 𝟙 U - R.r ≫ R.i := by
  refine ⟨⟨biprod.inr ≫ k.hom,k.inv ≫ biprod.snd,by simp⟩,rfl,rfl,?_⟩
  change (k.inv ≫ biprod.snd) ≫ biprod.inr ≫ k.hom = _
  rw [eq_sub_iff_add_eq,← h,← h',Category.assoc,Category.assoc,add_comm,← Preadditive.comp_add,
    ← Category.assoc biprod.fst,← Category.assoc biprod.snd,← Preadditive.add_comp,biprod.total,
    Category.id_comp,k.inv_hom_id]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Compatible projectors on a distinguished triangle: the complements of the first two summands
span a distinguished triangle on the complement of the third summand. The third summand may be
given on an isomorphic object, by a retract onto which the first one maps isomorphically. -/
theorem bigJFixed_moving_triangle {A B U V S T W X : C}
    (R : Retract A U) (L : Retract B V) (P : Retract W S) (Q : Retract X T)
    {a : U ⟶ V} {b : V ⟶ S} {c : S ⟶ U⟦(1 : ℤ)⟧} (e : S ≅ T)
    (full : Triangle.mk a b c ∈ distTriang C)
    (ha : a ≫ L.r ≫ L.i = R.r ≫ R.i ≫ a)
    (hb : b ≫ P.r ≫ P.i = L.r ≫ L.i ≫ b)
    (hc : c ≫ R.r⟦(1 : ℤ)⟧' ≫ R.i⟦(1 : ℤ)⟧' = P.r ≫ P.i ≫ c)
    (hi : IsIso (P.i ≫ e.hom ≫ Q.r)) {N₁ N₂ N₄ : C}
    (k₁ : A ⊞ N₁ ≅ U) (h₁ : biprod.inl ≫ k₁.hom = R.i) (h₁' : k₁.inv ≫ biprod.fst = R.r)
    (k₂ : B ⊞ N₂ ≅ V) (h₂ : biprod.inl ≫ k₂.hom = L.i) (h₂' : k₂.inv ≫ biprod.fst = L.r)
    (k₄ : X ⊞ N₄ ≅ T) (h₄' : k₄.inv ≫ biprod.fst = Q.r) :
    ∃ (β : N₂ ⟶ N₄) (γ : N₄ ⟶ N₁⟦(1 : ℤ)⟧),
      Triangle.mk ((biprod.inr ≫ k₁.hom) ≫ a ≫ k₂.inv ≫ biprod.snd) β γ ∈ distTriang C := by
  obtain ⟨N₃,k₃,h₃,h₃',-⟩ := bigJFixed_domain_complement P (𝟙 S - P.r ≫ P.i)
    (by rw [Preadditive.comp_sub,Category.comp_id,P.retract_assoc,sub_self])
    (by rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,P.retract,Category.comp_id,sub_self])
    (by rw [sub_add_cancel]; infer_instance)
  obtain ⟨R',hRi,hRr,hR⟩ := bigJFixed_complement_projector R k₁ h₁ h₁'
  obtain ⟨L',hLi,hLr,hL⟩ := bigJFixed_complement_projector L k₂ h₂ h₂'
  obtain ⟨P',-,-,hP⟩ := bigJFixed_complement_projector P k₃ h₃ h₃'
  have ha' : a ≫ L'.r ≫ L'.i = R'.r ≫ R'.i ≫ a := by
    rw [hL,← Category.assoc R'.r,hR,Preadditive.comp_sub,Preadditive.sub_comp,ha,Category.comp_id,
      Category.id_comp,Category.assoc]
  have hb' : b ≫ P'.r ≫ P'.i = L'.r ≫ L'.i ≫ b := by
    rw [hP,← Category.assoc L'.r,hL,Preadditive.comp_sub,Preadditive.sub_comp,hb,Category.comp_id,
      Category.id_comp,Category.assoc]
  have hc' : c ≫ R'.r⟦(1 : ℤ)⟧' ≫ R'.i⟦(1 : ℤ)⟧' = P'.r ≫ P'.i ≫ c := by
    rw [← Functor.map_comp,hR,Functor.map_sub,CategoryTheory.Functor.map_id,← Category.assoc P'.r,hP,
      Preadditive.comp_sub,Preadditive.sub_comp,Functor.map_comp,hc,Category.comp_id,
      Category.id_comp,Category.assoc]
  let Tc := Triangle.mk (R'.i ≫ a ≫ L'.r) (L'.i ≫ b ≫ P'.r) (P'.i ≫ c ≫ R'.r⟦(1 : ℤ)⟧')
  let i : Tc ⟶ Triangle.mk a b c := Triangle.homMk _ _ R'.i L'.i P'.i
    (by change (R'.i ≫ a ≫ L'.r) ≫ L'.i = R'.i ≫ a
        rw [Category.assoc,Category.assoc,ha',R'.retract_assoc])
    (by change (L'.i ≫ b ≫ P'.r) ≫ P'.i = L'.i ≫ b
        rw [Category.assoc,Category.assoc,hb',L'.retract_assoc])
    (by change (P'.i ≫ c ≫ R'.r⟦(1 : ℤ)⟧') ≫ R'.i⟦(1 : ℤ)⟧' = P'.i ≫ c
        rw [Category.assoc,Category.assoc,hc',P'.retract_assoc])
  let r : Triangle.mk a b c ⟶ Tc := Triangle.homMk _ _ R'.r L'.r P'.r
    (by change a ≫ L'.r = R'.r ≫ R'.i ≫ a ≫ L'.r
        have h := congrArg (· ≫ L'.r) ha'
        simpa only [Category.assoc,L'.retract,Category.comp_id] using h)
    (by change b ≫ P'.r = L'.r ≫ L'.i ≫ b ≫ P'.r
        have h := congrArg (· ≫ P'.r) hb'
        simpa only [Category.assoc,P'.retract,Category.comp_id] using h)
    (by change c ≫ R'.r⟦(1 : ℤ)⟧' = P'.r ≫ P'.i ≫ c ≫ R'.r⟦(1 : ℤ)⟧'
        have h := congrArg (· ≫ R'.r⟦(1 : ℤ)⟧') hc'
        simpa only [Category.assoc,← Functor.map_comp,R'.retract,CategoryTheory.Functor.map_id,
          Category.comp_id] using h)
  have hT : Tc ∈ distTriang C := Stacks.retract_distinguished full ⟨i,r,by
    apply Triangle.hom_ext
    · exact R'.retract
    · exact L'.retract
    · exact P'.retract⟩
  have : IsIso (biprod.inl ≫ (k₃ ≪≫ e ≪≫ k₄.symm).hom ≫ biprod.fst) := by
    have h : biprod.inl ≫ (k₃ ≪≫ e ≪≫ k₄.symm).hom ≫ biprod.fst = P.i ≫ e.hom ≫ Q.r := by
      simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,h₄',reassoc_of% h₃]
    rw [h]
    exact hi
  let g : N₃ ≅ N₄ := Biprod.isoElim (k₃ ≪≫ e ≪≫ k₄.symm)
  refine ⟨(L'.i ≫ b ≫ P'.r) ≫ g.hom,g.inv ≫ P'.i ≫ c ≫ R'.r⟦(1 : ℤ)⟧',?_⟩
  rw [← hRi,← hLr]
  refine isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl N₁) (Iso.refl N₂) g ?_ ?_ ?_).symm
  · simp [Tc]
  · simp [Tc]
  · change (P'.i ≫ c ≫ R'.r⟦(1 : ℤ)⟧') ≫ (𝟙 N₁)⟦(1 : ℤ)⟧' = g.hom ≫ g.inv ≫ _
    rw [CategoryTheory.Functor.map_id,Category.comp_id,Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
