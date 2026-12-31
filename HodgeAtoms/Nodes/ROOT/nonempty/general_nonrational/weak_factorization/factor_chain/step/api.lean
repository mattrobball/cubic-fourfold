module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.step
public import TauCeti.AlgebraicGeometry.Birational.PartialIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import TauCeti.AlgebraicGeometry.Birational.Composition

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A compatible isomorphism or upward blowup gives an elementary factor step. -/
theorem IsFactorStep.of_upward {X : Over 𝐒} {s t : FactorStage 𝐒 X}
    {f : s.obj.left.PartialIso t.obj.left}
    (hOver : f.IsOver s.obj.hom t.obj.hom)
    (hSource : s.marked ≤ f.source) (hTarget : t.marked ≤ f.target)
    (hImage : f.iso.hom ''ᵁ (f.source.ι ⁻¹ᵁ s.marked) = f.target.ι ⁻¹ᵁ t.marked)
    (hPrefix : t.fromBase = s.fromBase.trans f)
    (hKind : (∃ e : s.obj.left ≅ t.obj.left,
        f.toRationalMap = e.hom.toRationalMap ∧ e.hom ≫ t.obj.hom = s.obj.hom) ∨
      (∃ (C : s.obj.left.IdealSheafData) (b : t.obj.left ⟶ s.obj.left),
        C.support ≠ ⊤ ∧
        Smooth (C.subschemeι ≫ s.obj.hom) ∧
        IrreducibleSpace C.subscheme ∧
        Disjoint (C.support : Set s.obj.left) (s.marked : Set s.obj.left) ∧
        f.symm.toRationalMap = b.toRationalMap ∧
        b ≫ s.obj.hom = t.obj.hom ∧
        ∃ e : t.obj.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b)) :
    IsFactorStep s t f :=
  ⟨hOver, hSource, hTarget, hImage, hPrefix, hKind.imp_right Or.inr⟩

/-- The conditions defining an elementary weak factorization step. -/
theorem IsFactorStep.iff_conditions {X : Over 𝐒} (s t : FactorStage 𝐒 X)
    (f : s.obj.left.PartialIso t.obj.left) : IsFactorStep s t f ↔
  f.IsOver s.obj.hom t.obj.hom ∧
  s.marked ≤ f.source ∧
  t.marked ≤ f.target ∧
  f.iso.hom ''ᵁ (f.source.ι ⁻¹ᵁ s.marked) = f.target.ι ⁻¹ᵁ t.marked ∧
  t.fromBase = s.fromBase.trans f ∧
  ((∃ e : s.obj.left ≅ t.obj.left,
      f.toRationalMap = e.hom.toRationalMap ∧ e.hom ≫ t.obj.hom = s.obj.hom) ∨
    (∃ (C : t.obj.left.IdealSheafData) (b : s.obj.left ⟶ t.obj.left),
      C.support ≠ ⊤ ∧
      Smooth (C.subschemeι ≫ t.obj.hom) ∧
      IrreducibleSpace C.subscheme ∧
      Disjoint (C.support : Set t.obj.left) (t.marked : Set t.obj.left) ∧
      f.toRationalMap = b.toRationalMap ∧
      b ≫ t.obj.hom = s.obj.hom ∧
      ∃ e : s.obj.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b) ∨
    (∃ (C : s.obj.left.IdealSheafData) (b : t.obj.left ⟶ s.obj.left),
      C.support ≠ ⊤ ∧
      Smooth (C.subschemeι ≫ s.obj.hom) ∧
      IrreducibleSpace C.subscheme ∧
      Disjoint (C.support : Set s.obj.left) (s.marked : Set s.obj.left) ∧
      f.symm.toRationalMap = b.toRationalMap ∧
      b ≫ s.obj.hom = t.obj.hom ∧
      ∃ e : t.obj.left ≅ C.blowUp, e.hom ≫ C.blowUpπ = b)) := by
  rfl

/-- Reverse an elementary step, starting with the given prefix at its original target. -/
theorem IsFactorStep.reverse_rebase {X Xb : Over 𝐒} {a b : FactorStage 𝐒 X}
    {f : a.obj.left.PartialIso b.obj.left} (h : IsFactorStep a b f)
    (pB : Xb.left.PartialIso b.obj.left) :
    IsFactorStep
      (⟨b.obj, b.integral, b.proper, b.smooth, b.marked, pB⟩ : FactorStage 𝐒 Xb)
      ⟨a.obj, a.integral, a.proper, a.smooth, a.marked, pB.trans f.symm⟩ f.symm := by
  have := a.integral
  have := b.integral
  obtain ⟨hover, ha, hb, himage, _, hkind⟩ := (IsFactorStep.iff_conditions a b f).mp h
  refine (IsFactorStep.iff_conditions _ _ _).mpr
    ⟨hover.symm, hb, ha, ?_, rfl, ?_⟩
  · have hinv := congrArg (fun U => f.iso.inv ''ᵁ U) himage
    have hmarked : f.iso.inv ''ᵁ (f.target.ι ⁻¹ᵁ b.marked) =
        f.source.ι ⁻¹ᵁ a.marked := by
      simpa only [← Scheme.Hom.comp_image, Iso.hom_inv_id, Scheme.Hom.id_image] using hinv.symm
    exact hmarked
  · rcases hkind with ⟨e, he, heover⟩ | hdown | hup
    · left
      refine ⟨e.symm, ?_, ?_⟩
      · apply Eq.symm
        apply f.eq_symm_toRationalMap_of_comp_eq_id
        simp only [Iso.symm_hom, Scheme.RationalMap.comp_toRationalMap, he]
        rw [← Scheme.RationalMap.comp_toRationalMap, ← Scheme.Hom.toRationalMap_comp, e.hom_inv_id]
      · simp only [Iso.symm_hom, ← heover, Iso.inv_hom_id_assoc]
    · exact Or.inr (Or.inr hdown)
    · exact Or.inr (Or.inl hup)

/-- The new and old transition identities on rational maps for a reversed elementary step. -/
theorem IsFactorStep.reverse_rebase_rational {X Xb : Over 𝐒}
    [IsIntegral X.left] [IsIntegral Xb.left] {a b : FactorStage 𝐒 X}
    {f : a.obj.left.PartialIso b.obj.left} (h : IsFactorStep a b f)
    (pB : Xb.left.PartialIso b.obj.left) (φ : Xb.left.PartialIso X.left) :
    letI := a.integral
    letI := b.integral
    ((pB.trans f.symm).symm.trans φ).toRationalMap =
      f.toRationalMap.comp (pB.symm.trans φ).toRationalMap ∧
    f.toRationalMap.comp b.fromBase.symm.toRationalMap =
      a.fromBase.symm.toRationalMap := by
  have := a.integral
  have := b.integral
  have comp_congr_left {U V W : Scheme} [PreirreducibleSpace U] [Nonempty V]
      {r s : U.RationalMap V} [r.IsDominant] [s.IsDominant] (hrs : r = s)
      (t : V.RationalMap W) : r.comp t = s.comp t := by
    subst s
    rfl
  have symm_trans_rational {U V W : Scheme} [IsIntegral U] [IsIntegral V] [IsIntegral W]
      (u : U.PartialIso V) (v : V.PartialIso W) :
      (u.trans v).symm.toRationalMap =
        v.symm.toRationalMap.comp u.symm.toRationalMap := by
    have hForward : (u.trans v).toRationalMap = u.toRationalMap.comp v.toRationalMap :=
      partialIso_trans_toRationalMap u v u.toRationalMap rfl
    apply Eq.symm
    apply (u.trans v).eq_symm_toRationalMap_of_comp_eq_id
    rw [comp_congr_left hForward, Scheme.RationalMap.comp_assoc,
      ← Scheme.RationalMap.comp_assoc v.toRationalMap v.symm.toRationalMap,
      comp_congr_left v.toRationalMap_comp_symm, Scheme.RationalMap.id_comp,
      u.toRationalMap_comp_symm]
  constructor
  · rw [partialIso_trans_toRationalMap _ φ _ rfl,
      partialIso_trans_toRationalMap pB.symm φ _ rfl,
      comp_congr_left (symm_trans_rational pB f.symm), Scheme.RationalMap.comp_assoc]
    rfl
  · obtain ⟨_, _, _, _, hprefix, _⟩ := (IsFactorStep.iff_conditions a b f).mp h
    rw [hprefix, symm_trans_rational, ← Scheme.RationalMap.comp_assoc,
      comp_congr_left f.toRationalMap_comp_symm, Scheme.RationalMap.id_comp]

end HodgeAtoms
