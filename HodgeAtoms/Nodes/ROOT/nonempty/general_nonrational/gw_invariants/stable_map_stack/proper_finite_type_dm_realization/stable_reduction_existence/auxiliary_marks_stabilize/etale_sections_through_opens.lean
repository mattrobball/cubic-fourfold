module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.etale_section_through_open

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms.Stack

universe u

/-- **Many étale-local sections through prescribed open subsets of a geometric fibre.** Let `f` be
locally of finite presentation, `s` a point of the base with values in a separably closed field
and `O₁, …, Oᵣ` infinite open subsets of the fibre at `s` lying in the smooth locus of `f`. Over one
étale neighbourhood of `s` there are sections `σ₁, …, σᵣ` of `f` whose values at `s` are pairwise
different and lie in `O₁, …, Oᵣ`. -/
theorem exists_etale_sections_mem_opens_geometricFiber {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (r : ℕ) (O : Fin r → Set ↥(pullback f s)) (hO : ∀ i, IsOpen (O i))
    (hinf : ∀ i, (O i).Infinite) (hsm : ∀ i, ∀ x ∈ O i, pullback.fst f s x ∈ f.smoothLocus) :
    ∃ (W : Scheme.{u}) (e : W ⟶ S) (_ : Etale e) (w : Spec (.of Ω) ⟶ W) (σ : Fin r → (W ⟶ X))
      (p : Fin r → (Spec (.of Ω) ⟶ pullback f s)), w ≫ e = s ∧ (∀ i, σ i ≫ f = e) ∧
        (∀ i, p i ≫ pullback.fst f s = w ≫ σ i) ∧ (∀ i, p i ≫ pullback.snd f s = 𝟙 _) ∧
          (∀ i, p i (IsLocalRing.closedPoint Ω) ∈ O i) ∧
            Function.Injective fun i => p i (IsLocalRing.closedPoint Ω) := by
  induction r with
  | zero =>
    exact ⟨S, 𝟙 S, inferInstance, s, fun i => i.elim0, fun i => i.elim0, Category.comp_id _,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨W, e, he, w, σ, p, hw, hσ, hp1, hp2, hpO, hpi⟩ := ih (fun i => O i.castSucc)
      (fun i => hO _) (fun i => hinf _) (fun i => hsm _)
    have hpt : ∀ {g₁ g₂ : Spec (.of Ω) ⟶ pullback f s}, g₁ = g₂ →
        g₁ (IsLocalRing.closedPoint Ω) = g₂ (IsLocalRing.closedPoint Ω) := by
      rintro _ _ rfl
      rfl
    let T : Set ↥(pullback f s) := Set.range fun i => p i (IsLocalRing.closedPoint Ω)
    have hTc : IsClosed T := by
      change IsClosed (Set.range fun i => p i (IsLocalRing.closedPoint Ω))
      rw [← Set.iUnion_singleton_eq_range]
      refine isClosed_iUnion_of_finite fun i => ?_
      have : IsClosedImmersion (p i) :=
        isClosedImmersion_of_comp_eq_id (pullback.snd f s) (p i) (hp2 i)
      have h1 : Set.range (p i) = {p i (IsLocalRing.closedPoint Ω)} :=
        Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl⟩, by
          rintro _ ⟨y, rfl⟩
          exact congrArg _ (Subsingleton.elim _ _)⟩
      exact h1 ▸ (p i).isClosedEmbedding.isClosed_range
    have hTf : T.Finite := Set.finite_range _
    obtain ⟨W', e', he', w', σ', p', hw', hσ', hp1', hp2', hpO'⟩ :=
      exists_etale_section_mem_open_geometricFiber f s (O (Fin.last r) \ T)
        ((hO _).sdiff hTc) ((hinf _).sdiff hTf).nonempty (fun x hx => hsm _ x hx.1)
    let τ : Fin (r + 1) → (pullback e e' ⟶ X) :=
      Fin.lastCases (pullback.snd e e' ≫ σ') (fun i => pullback.fst e e' ≫ σ i)
    let P : Fin (r + 1) → (Spec (.of Ω) ⟶ pullback f s) := Fin.lastCases p' p
    have hτl : τ (Fin.last r) = pullback.snd e e' ≫ σ' := Fin.lastCases_last
    have hτc : ∀ i : Fin r, τ i.castSucc = pullback.fst e e' ≫ σ i :=
      fun i => Fin.lastCases_castSucc i
    have hPl : P (Fin.last r) = p' := Fin.lastCases_last
    have hPc : ∀ i : Fin r, P i.castSucc = p i := fun i => Fin.lastCases_castSucc i
    refine ⟨pullback e e', pullback.fst e e' ≫ e, inferInstance,
      pullback.lift w w' (hw.trans hw'.symm), τ, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pullback.lift_fst_assoc, hw]
    · refine Fin.lastCases ?_ fun i => ?_
      · rw [hτl, Category.assoc, hσ', pullback.condition]
      · rw [hτc, Category.assoc, hσ]
    · refine Fin.lastCases ?_ fun i => ?_
      · rw [hτl, hPl, pullback.lift_snd_assoc, hp1']
      · rw [hτc, hPc, pullback.lift_fst_assoc, hp1]
    · refine Fin.lastCases ?_ fun i => ?_
      · rw [hPl, hp2']
      · rw [hPc, hp2]
    · refine Fin.lastCases ?_ fun i => ?_
      · exact Set.mem_of_eq_of_mem (hpt hPl) hpO'.1
      · exact Set.mem_of_eq_of_mem (hpt (hPc i)) (hpO i)
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · exact fun _ => rfl
      · exact fun h => absurd
          ⟨j, (hpt (hPc j)).symm.trans (h.symm.trans (hpt hPl))⟩ hpO'.2
      · exact fun h => absurd
          ⟨i, (hpt (hPc i)).symm.trans (h.trans (hpt hPl))⟩ hpO'.2
      · exact fun h => congrArg Fin.castSucc
          (hpi ((hpt (hPc i)).symm.trans (h.trans (hpt (hPc j)))))

end HodgeAtoms.Stack
