module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.realizes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_up
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_down
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_projective
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.BlowUp.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain

@[expose] public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.v1"]
theorem weakFactorization
    {X₁ X₂ : Over 𝐒}
    [IsIntegral X₁.left] [IsProper X₁.hom] [Smooth X₁.hom]
    [IsIntegral X₂.left] [IsProper X₂.hom] [Smooth X₂.hom]
    (φ : X₁.left.PartialIso X₂.left)
    (hφ : φ.IsOver X₁.hom X₂.hom)
    (U : X₁.left.Opens) (hU : U ≤ φ.toPartialMap.domain) :
    ∃ (m : ℕ),
      ∃ (V : Fin (m + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom)
        (Ustage : ∀ j, (V j).left.Opens)
        (e₀ : V 0 = X₁) (eLast : V (Fin.last m) = X₂)
        (φstep : ∀ j : Fin m,
          (V j.castSucc).left.PartialIso (V j.succ).left)
        (prefixMap : ∀ j, X₁.left.PartialIso (V j).left),
        ∃ (U₂ : X₂.left.Opens),
        Set.range (fun z : U.toScheme =>
          (X₁.left.homOfLE hU ≫ φ.toPartialMap.hom) z) = (U₂ : Set X₂.left) ∧
        Ustage 0 = (eqToHom e₀).left ⁻¹ᵁ U ∧
        Ustage (Fin.last m) = (eqToHom eLast).left ⁻¹ᵁ U₂ ∧
        prefixMap 0 = Scheme.PartialIso.ofIso
          (eqToIso (congrArg Over.left e₀.symm)) ∧
        ((prefixMap (Fin.last m)).trans
          (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eLast)))).toRationalMap =
            φ.toRationalMap ∧
        (∀ j : Fin m,
          (φstep j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
          Ustage j.castSucc ≤ (φstep j).source ∧
          Ustage j.succ ≤ (φstep j).target ∧
          (φstep j).iso.hom ''ᵁ ((φstep j).source.ι ⁻¹ᵁ Ustage j.castSucc) =
            (φstep j).target.ι ⁻¹ᵁ Ustage j.succ ∧
          prefixMap j.succ = (prefixMap j.castSucc).trans (φstep j) ∧
          ((∃ e : (V j.castSucc).left ≅ (V j.succ).left,
              (φstep j).toRationalMap = e.hom.toRationalMap ∧
              e.hom ≫ (V j.succ).hom = (V j.castSucc).hom) ∨
            (∃ (C : (V j.succ).left.IdealSheafData)
                (b : (V j.castSucc).left ⟶ (V j.succ).left),
              C.support ≠ ⊤ ∧
              Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
              IrreducibleSpace C.subscheme ∧
              Disjoint (C.support : Set (V j.succ).left)
                (Ustage j.succ : Set (V j.succ).left) ∧
              (φstep j).toRationalMap = b.toRationalMap ∧
              b ≫ (V j.succ).hom = (V j.castSucc).hom ∧
              ∃ e : (V j.castSucc).left ≅ C.blowUp,
                e.hom ≫ C.blowUpπ = b) ∨
            (∃ (C : (V j.castSucc).left.IdealSheafData)
                (b : (V j.succ).left ⟶ (V j.castSucc).left),
              C.support ≠ ⊤ ∧
              Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
              IrreducibleSpace C.subscheme ∧
              Disjoint (C.support : Set (V j.castSucc).left)
                (Ustage j.castSucc : Set (V j.castSucc).left) ∧
              (φstep j).symm.toRationalMap = b.toRationalMap ∧
              b ≫ (V j.castSucc).hom = (V j.succ).hom ∧
              ∃ e : (V j.succ).left ≅ C.blowUp,
                e.hom ≫ C.blowUpπ = b))) ∧
        ∃ j₀ : Fin (m + 1),
          (∀ j : Fin (m + 1), j ≤ j₀ →
            ∃ f : (V j).left ⟶ X₁.left,
              IsGrothendieckProjective f ∧
              f ≫ X₁.hom = (V j).hom ∧
              (prefixMap j).symm.toRationalMap =
                AlgebraicGeometry.Scheme.Hom.toRationalMap f) ∧
          (∀ j : Fin (m + 1), j₀ ≤ j →
            ∃ g : (V j).left ⟶ X₂.left,
              IsGrothendieckProjective g ∧
              g ≫ X₂.hom = (V j).hom ∧
              ((prefixMap j).symm.trans φ).toRationalMap =
                AlgebraicGeometry.Scheme.Hom.toRationalMap g) ∧
          ((IsGrothendieckProjective X₁.hom ∧ IsGrothendieckProjective X₂.hom) →
            ∀ j, IsGrothendieckProjective (V j).hom) := by
  classical
  have h₁sep : Scheme.IsSeparated X₁.left := by
    refine ⟨?_⟩
    rw [Subsingleton.elim (Limits.terminal.from X₁.left)
      (X₁.hom ≫ Limits.terminal.from _)]
    infer_instance
  have h₂sep : Scheme.IsSeparated X₂.left := by
    refine ⟨?_⟩
    rw [Subsingleton.elim (Limits.terminal.from X₂.left)
      (X₂.hom ≫ Limits.terminal.from _)]
    infer_instance
  have h₁ft : FiniteType X₁.hom := { }
  have h₂ft : FiniteType X₂.hom := { }
  obtain ⟨X₁', X₂', s₁', s₂', h₁'int, h₁'sep, h₁'ft, h₁'sm, h₁'pr,
      h₂'int, h₂'sep, h₂'ft, h₂'sm, h₂'pr, g₁, g₂, hg₁, hg₂, ⟨chain₁⟩, ⟨chain₂⟩,
      φ', hφ'over, hφ'proj, ψ, hψover, hψrat, hdom₁, hdomφ, hcomp, hpre, hiso⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction
      X₁.left X₂.left X₁.hom X₂.hom inferInstance h₁sep h₁ft inferInstance inferInstance
      inferInstance h₂sep h₂ft inferInstance inferInstance φ hφ U hU
  obtain ⟨p₁, hc₁, hp₁⟩ := factorChain_blowup_up U s₁' h₁'int h₁'sep h₁'ft h₁'sm h₁'pr
    h₁sep h₁ft g₁ hg₁ chain₁
  have hg₂proj : IsGrothendieckProjective g₂ :=
    blowupChain_projective X₂.hom s₂' inferInstance h₂sep h₂ft inferInstance inferInstance
      h₂'int h₂'sep h₂'ft h₂'sm g₂ hg₂ _ chain₂
  have := h₁'int
  have := h₂'int
  have h₀ : (p₁.symm.trans φ).toRationalMap = (φ' ≫ g₂).toRationalMap := by
    have := hdom₁
    have := hdomφ
    rw [partialIso_trans_toRationalMap p₁.symm φ g₁.toRationalMap hp₁, ← hcomp,
      Scheme.RationalMap.comp_toRationalMap]
    rfl
  obtain ⟨p₂, hc₂, hp₂⟩ := factorChain_projective_segment (A := Over.mk s₁') (B := Over.mk s₂')
    φ h₁'int h₁'pr h₁'sm h₂'int h₂'pr h₂'sm φ' hφ'over.symm hφ'proj ψ hψover hψrat
    (g₁ ⁻¹ᵁ U) _ hpre hiso g₂ hg₂proj hg₂.symm p₁ h₀
  obtain ⟨p, hc₃, hp⟩ := factorChain_blowup_down φ _ s₂' h₂'int h₂'sep h₂'ft h₂'sm h₂'pr
    h₂sep h₂ft g₂ hg₂ chain₂ p₂ hp₂
  have key : ∀ z : U.toScheme, (X₁.left.homOfLE hU ≫ φ.toPartialMap.hom) z =
      φ.target.ι (φ.iso.hom ⟨z.1, hU z.2⟩) := by
    intro z
    have hz : X₁.left.homOfLE hU z = ⟨z.1, hU z.2⟩ :=
      Subtype.ext (X₁.left.homOfLE_apply hU z)
    exact congrArg (fun a => φ.target.ι (φ.iso.hom a)) hz
  refine factorChain_realizes φ hφ U hU _ p _ ?_ hp hc₁ (hc₂.trans hc₃)
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨φ.iso.hom ⟨z.1, hU z.2⟩, ⟨⟨z.1, hU z.2⟩, z.2, rfl⟩, (key z).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨⟨a.1, ha⟩, key _⟩

end HodgeAtoms
