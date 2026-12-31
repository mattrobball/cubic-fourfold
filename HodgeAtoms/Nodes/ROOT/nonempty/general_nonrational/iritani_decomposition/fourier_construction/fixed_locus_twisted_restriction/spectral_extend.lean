module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack



/-- A spectral retract extends across a quotient on which the difference acts
by an invertible central scalar. -/
theorem bigJFixed_spectral_extend {C : Type*} [Category* C] [Abelian C]
    {X K U Q : C} (i : K ⟶ U) (q : U ⟶ Q) (w : i ≫ q = 0)
    (h : (ShortComplex.mk i q w).ShortExact)
    (T : K ⟶ K) (L : U ⟶ U) (hi : i ≫ L = T ≫ i)
    (s : ∀ A : C, A ⟶ A) (nat : ∀ {A B : C} (f : A ⟶ B), s A ≫ f = f ≫ s B) (ht : ∀ Y, IsIso (s Y)) (hq : L ≫ q = q ≫ s Q)
    (P : Retract X K) (hp : bigJFixed_spectral_retract T P) :
    ∃ R : Retract X U, bigJFixed_spectral_retract L R := by
  have : Mono i := h.mono_f
  obtain ⟨a,b,c⟩ := (bigJFixed_spectral_retract_iff ..).mp hp
  obtain ⟨f,hf⟩ := h.exact.lift' (s U - L) (by
    change (s U - L) ≫ q = 0
    rw [Preadditive.sub_comp,nat,hq,sub_self])
  change f ≫ i = s U - L at hf
  have hif : i ≫ f = s K - T := by
    apply (cancel_mono i).mp
    rw [Category.assoc,hf,Preadditive.comp_sub,Preadditive.sub_comp,nat,hi]
  have hlf : L ≫ f = f ≫ T := by
    apply (cancel_mono i).mp
    rw [Category.assoc,hf,Category.assoc,← hi,← Category.assoc,hf,
      Preadditive.comp_sub,Preadditive.sub_comp,nat]
  let r := f ≫ P.r ≫ inv (s X)
  have hir : i ≫ r = P.r := by
    dsimp only [r]
    rw [← Category.assoc,hif,Preadditive.sub_comp,← Category.assoc T,b,zero_comp,
      sub_zero,← Category.assoc,nat,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  refine ⟨⟨P.i ≫ i,r,by rw [Category.assoc,hir,P.retract]⟩,?_⟩
  refine (bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,?_⟩
  · change (P.i ≫ i) ≫ L = 0
    rw [Category.assoc,hi,← Category.assoc,a,zero_comp]
  · change L ≫ f ≫ P.r ≫ inv (s X) = 0
    rw [← Category.assoc,hlf,Category.assoc,← Category.assoc T,b,zero_comp,comp_zero]
  · let φ : ShortComplex.mk i q w ⟶ ShortComplex.mk i q w :=
      ShortComplex.homMk (T + P.r ≫ P.i) (L + r ≫ P.i ≫ i) (s Q)
        (by change (T + P.r ≫ P.i) ≫ i = i ≫ (L + r ≫ P.i ≫ i)
            rw [Preadditive.add_comp,Preadditive.comp_add,hi,← Category.assoc i,hir,Category.assoc])
        (by change (L + r ≫ P.i ≫ i) ≫ q = q ≫ s Q
            simp only [Preadditive.add_comp,Category.assoc,w,comp_zero,add_zero,hq])
    exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' φ h h c (ht Q)
end HodgeAtoms.Stack
