module

public import Mathlib.AlgebraicGeometry.Scheme
import TauCeti.Algebra.Category.Ring.Pullback

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- In `CommRingCat`, a pullback square `(pA, pB, sA, sB)` has the elementwise universal property:
every compatible pair `(a, b)` with `sA a = sB b` lifts to a unique `c` with `pA c = a` and
`pB c = b`. -/
theorem existsUnique_of_isPullback_commRingCat {C A B R : CommRingCat.{u}}
    {pA : C ⟶ A} {pB : C ⟶ B} {sA : A ⟶ R} {sB : B ⟶ R}
    (h : IsPullback pA pB sA sB) (a : A) (b : B) (hab : sA.hom a = sB.hom b) :
    ∃! c : C, pA.hom c = a ∧ pB.hom c = b := by
  have hstd := RingHom.isPullback_pullback sA.hom sB.hom
  let e : C ≅ CommRingCat.of (sA.hom.pullback sB.hom) := h.isoIsPullback _ _ hstd
  let pair : sA.hom.pullback sB.hom := ⟨(a, b), hab⟩
  refine ⟨e.inv.hom pair, ⟨?_, ?_⟩, ?_⟩
  · have hf : e.inv ≫ pA = CommRingCat.ofHom (sA.hom.pullbackFst sB.hom) :=
      h.isoIsPullback_inv_fst _ _ hstd
    exact congrArg (fun f : CommRingCat.of (sA.hom.pullback sB.hom) ⟶ A => f.hom pair) hf
  · have hg : e.inv ≫ pB = CommRingCat.ofHom (sA.hom.pullbackSnd sB.hom) :=
      h.isoIsPullback_inv_snd _ _ hstd
    exact congrArg (fun f : CommRingCat.of (sA.hom.pullback sB.hom) ⟶ B => f.hom pair) hg
  · intro c ⟨hc1, hc2⟩
    have hf : e.hom ≫ CommRingCat.ofHom (sA.hom.pullbackFst sB.hom) = pA :=
      h.isoIsPullback_hom_fst _ _ hstd
    have hg : e.hom ≫ CommRingCat.ofHom (sA.hom.pullbackSnd sB.hom) = pB :=
      h.isoIsPullback_hom_snd _ _ hstd
    have hec : e.hom.hom c = pair := Subtype.ext <| Prod.ext
      ((congrArg (fun f : C ⟶ A => f.hom c) hf).trans hc1)
      ((congrArg (fun f : C ⟶ B => f.hom c) hg).trans hc2)
    calc
      c = CommRingCat.Hom.hom (𝟙 C) c := rfl
      _ = CommRingCat.Hom.hom (e.hom ≫ e.inv) c :=
        congrArg (fun f : C ⟶ C => f.hom c) e.hom_inv_id.symm
      _ = e.inv.hom (e.hom.hom c) := rfl
      _ = e.inv.hom pair := congrArg e.inv.hom hec

/-- Rewriting the common base open in a pullback square of section rings along equalities
`sP ⁻¹ᵁ (inl ⁻¹ᵁ U) = W` and `sQ ⁻¹ᵁ (inr ⁻¹ᵁ U) = W` replaces `app` and `eqToHom` with
`appLE` into `Γ(S, W)`. -/
theorem isPullback_appLE_of_isPullback_app {P Q C S : Scheme.{u}}
    {sP : S ⟶ P} {sQ : S ⟶ Q} {inl : P ⟶ C} {inr : Q ⟶ C}
    {U : C.Opens} {W : S.Opens}
    (hPW : sP ⁻¹ᵁ (inl ⁻¹ᵁ U) = W) (hQW : sQ ⁻¹ᵁ (inr ⁻¹ᵁ U) = W)
    (hnorm : IsPullback (inl.app U) (inr.app U) (sP.app (inl ⁻¹ᵁ U))
      (sQ.app (inr ⁻¹ᵁ U) ≫ S.presheaf.map (eqToHom (hPW.trans hQW.symm)).op)) :
    IsPullback (inl.app U) (inr.app U) (sP.appLE (inl ⁻¹ᵁ U) W hPW.ge)
      (sQ.appLE (inr ⁻¹ᵁ U) W hQW.ge) := by
  let eW : Γ(S, sP ⁻¹ᵁ (inl ⁻¹ᵁ U)) ≅ Γ(S, W) :=
    S.presheaf.mapIso (eqToIso hPW.symm).op
  refine hnorm.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) eW (by simp) (by simp) ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, eW, Functor.mapIso_hom, Iso.op_hom,
      eqToIso.hom, eqToHom_op]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp, eW, Functor.mapIso_hom, Iso.op_hom,
      eqToIso.hom, eqToHom_op, Category.assoc, ← Functor.map_comp, eqToHom_trans]
    rfl

end HodgeAtoms
