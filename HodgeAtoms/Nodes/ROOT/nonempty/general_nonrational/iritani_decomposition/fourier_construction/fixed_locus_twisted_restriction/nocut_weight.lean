module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.summand_transport

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]

/-- An intertwining isomorphism identifies the separated summands and
respects their inclusions. -/
theorem bigJFixed_spectral_iso {A B X Y : C}
    {d : A ⟶ A} {e : B ⟶ B} {P : Retract X A} {L : Retract Y B}
    (hP : bigJFixed_spectral_retract d P) (hL : bigJFixed_spectral_retract e L)
    (f : A ≅ B) (hf : d ≫ f.hom = f.hom ≫ e) :
    ∃ i : X ≅ Y, i.hom ≫ L.i = P.i ≫ f.hom := by
  obtain ⟨hi,hp,hd⟩ := (bigJFixed_spectral_retract_iff ..).mp hP
  obtain ⟨hl,hr,he⟩ := (bigJFixed_spectral_retract_iff ..).mp hL
  have h := bigJFixed_projector_compatibility P L d e hi hp hl hr hd he f.hom hf
  exact exists_retract_iso_of_idempotent (𝟭 C) L P f (by simpa using h.symm)

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- On a bare component the loop on the two lower cotangent terms is
trivial. Even if the chosen action on the third term is not the identity,
its generalized summand for a separated nontrivial weight vanishes.
Thus the absolute and relative summands at that weight agree. -/
theorem bigJFixed_nocut_weight {A B X Y S W : C}
    {a : A ⟶ B} {b : B ⟶ S} {c : S ⟶ A⟦(1 : ℤ)⟧}
    (lower : Triangle.mk a b c ∈ distTriang C)
    (u : S ⟶ S) (hb : b ≫ u = b) (hc : u ≫ c = c)
    (σ : ∀ T : C, T ⟶ T)
    (nat : ∀ {T U : C} (f : T ⟶ U), σ T ≫ f = f ≫ σ U)
    (hs : σ (A⟦(1 : ℤ)⟧) = (σ A)⟦(1 : ℤ)⟧')
    (sep : ∀ T, IsIso (𝟙 T - σ T))
    (P : Retract W S)
    (hP : let x := u - σ S
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P)
    {f : X ⟶ Y} {g : Y ⟶ W} {δ : W ⟶ X⟦(1 : ℤ)⟧}
    (projected : Triangle.mk f g δ ∈ distTriang C) : IsIso f := by
  let x := u - σ S
  have ix : IsIso x := by
    let T := Triangle.mk a b c
    let e : T ⟶ T := Triangle.homMk T T (𝟙 A - σ A) (𝟙 B - σ B) x
      (by change a ≫ _ = _ ≫ a; simp only [Preadditive.comp_sub,Preadditive.sub_comp,
        Category.id_comp,Category.comp_id,nat a])
      (by change b ≫ _ = _ ≫ b; simp only [x,Preadditive.comp_sub,Preadditive.sub_comp,
        Category.id_comp,hb,nat b])
      (by change c ≫ _ = _ ≫ c; simp only [x,Functor.map_sub,(shiftFunctor C (1 : ℤ)).map_id A,Preadditive.comp_sub,
        Preadditive.sub_comp,Category.comp_id,hc,nat c,hs])
    exact isIso₃_of_isIso₁₂ e lower lower (sep A) (sep B)
  have hz : P.i = 0 := by
    apply (cancel_mono ((x ≫ x) ≫ x ≫ x)).mp
    rw [zero_comp]
    exact ((bigJFixed_spectral_retract_iff ..).mp hP).1
  have hW : IsZero W := (IsZero.iff_id_eq_zero _).mpr
    (P.retract.symm.trans (by rw [hz,zero_comp]))
  exact (Triangle.isZero₃_iff_isIso₁ _ projected).mp hW

end HodgeAtoms.Stack
