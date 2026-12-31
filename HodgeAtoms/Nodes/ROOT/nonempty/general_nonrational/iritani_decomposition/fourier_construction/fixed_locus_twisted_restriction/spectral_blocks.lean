module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_diagonal
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack



/-- Moving spectrum of an extension of a trivial representation by separated weights. -/
theorem bigJFixed_spectral_blocks {C : Type*} [Category* C] [Abelian C]
    {K U Q : C} (i : K ⟶ U) (q : U ⟶ Q) (w : i ≫ q = 0)
    (h : (ShortComplex.mk i q w).ShortExact)
    {J B : Type*} [Zero B] [Fintype J] (V : J → C)
    (r : ∀ j, K ⟶ V j) (m : ∀ j, V j ⟶ K)
    (hs : ∀ j, m j ≫ r j = 𝟙 _) (ht : ∑ j, r j ≫ m j = 𝟙 K)
    (ho : ∀ j k, j ≠ k → m j ≫ r k = 0)
    (a : J → B) (ha : Function.Injective a) (hn : ∀ j, a j ≠ 0)
    (s : B → (𝟭 C ⟶ 𝟭 C))
    (hd : ∀ b c, b ≠ c → ∀ X, IsIso ((s b).app X - (s c).app X))
    (T : K ⟶ K) (L : U ⟶ U) (hi : i ≫ L = T ≫ i)
    (hr : ∀ j, T ≫ r j = r j ≫ (s (a j)).app (V j)) (hq : L ≫ q = q ≫ (s 0).app Q) :
    let u : B → (U ⟶ U) := fun b => (s b).app U
    (∀ j, ∃ P : Retract (V j) U, bigJFixed_spectral_retract (L - u (a j)) P) ∧
    (∀ b, b ≠ 0 → b ∉ Set.range a → IsIso (L - u b)) := by
  intro u
  let t : B → ∀ X : C, X ⟶ X := fun b X => (s b).app X
  have nat (b) {X Y : C} (f : X ⟶ Y) : t b X ≫ f = f ≫ t b Y := ((s b).naturality f).symm
  obtain ⟨hp,hz⟩ := bigJFixed_spectral_diagonal V r m hs ht ho a ha t nat hd T hr
  have e (b) : i ≫ (L - t b U) = (T - t b K) ≫ i := by
    rw [Preadditive.comp_sub,Preadditive.sub_comp,hi,nat]
  have g (b) : (L - t b U) ≫ q = q ≫ (t 0 Q - t b Q) := by
    rw [Preadditive.sub_comp,Preadditive.comp_sub,hq,nat]
  constructor
  · intro j
    obtain ⟨P,hP⟩ := hp j
    exact bigJFixed_spectral_extend i q w h _ _ (e (a j)) (fun X => t 0 X - t (a j) X)
      (by intro X Y f; rw [Preadditive.sub_comp,Preadditive.comp_sub,nat,nat])
      (hd _ _ (hn j).symm) (g _) P hP
  · intro b hb hba
    let φ : ShortComplex.mk i q w ⟶ ShortComplex.mk i q w :=
      ShortComplex.homMk _ _ _ (e b).symm (g b)
    exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' φ h h (hz b hba) (hd _ _ hb.symm Q)
end HodgeAtoms.Stack
