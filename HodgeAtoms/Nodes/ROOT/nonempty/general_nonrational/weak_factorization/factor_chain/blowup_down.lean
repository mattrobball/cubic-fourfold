module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain

import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_up
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.step.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import TauCeti.AlgebraicGeometry.Birational.PartialIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain

@[expose] public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A chain of smooth blowups `g : X' ⟶ X₂` away from `W` is a factor chain from `X'` down to `X₂`
through stages projective over `X₂`, continuing any partial isomorphism `p₀` from the base whose
composite with `φ⁻¹` is `g`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_down"]
theorem factorChain_blowup_down
    {Xb X₂ : Over 𝐒} [IsIntegral Xb.left]
    [IsIntegral X₂.left] [IsProper X₂.hom] [Smooth X₂.hom]
    (φ : Xb.left.PartialIso X₂.left)
    (W : X₂.left.Opens)
    {X' : Scheme.{0}} (s' : X' ⟶ 𝐒)
    (hInt : IsIntegral X') (hSep : Scheme.IsSeparated X') (hFT : FiniteType s')
    (hSm : Smooth s') (hPr : IsProper s')
    (h₂sep : Scheme.IsSeparated X₂.left) (h₂ft : FiniteType X₂.hom)
    (g : X' ⟶ X₂.left) (hg : s' = g ≫ X₂.hom)
    (chain : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain X₂.left X' X₂.hom s'
      inferInstance h₂sep h₂ft inferInstance hInt hSep hFT hSm g hg W)
    (p₀ : Xb.left.PartialIso X')
    (h₀ : (p₀.symm.trans φ).toRationalMap = g.toRationalMap) :
    ∃ p : Xb.left.PartialIso X₂.left,
      FactorChain (fun s : FactorStage 𝐒 Xb =>
          StageProjectiveTo s.obj X₂ (s.fromBase.symm.trans φ).toRationalMap)
        ⟨Over.mk s', hInt, hPr, hSm, g ⁻¹ᵁ W, p₀⟩
        ⟨X₂, inferInstance, inferInstance, inferInstance, W, p⟩ ∧
      p.toRationalMap = φ.toRationalMap := by
  obtain ⟨upPrefix, upward, hUp⟩ :=
    factorChain_blowup_up (X₁ := X₂) W s' hInt hSep hFT hSm hPr h₂sep h₂ft g hg chain
  let initial : FactorStage 𝐒 X₂ :=
    ⟨X₂, inferInstance, inferInstance, inferInstance, W, .ofIso (Iso.refl _)⟩
  let endpoint : FactorStage 𝐒 X₂ :=
    ⟨Over.mk s', hInt, hPr, hSm, g ⁻¹ᵁ W, upPrefix⟩
  let upProjective (stage : FactorStage 𝐒 X₂) : Prop :=
    StageProjectiveTo stage.obj X₂ stage.fromBase.symm.toRationalMap
  let downProjective (stage : FactorStage 𝐒 Xb) : Prop :=
    StageProjectiveTo stage.obj X₂ (stage.fromBase.symm.trans φ).toRationalMap
  let rebase (stage : FactorStage 𝐒 X₂)
      (stagePrefix : Xb.left.PartialIso stage.obj.left) : FactorStage 𝐒 Xb :=
    ⟨stage.obj, stage.integral, stage.proper, stage.smooth, stage.marked, stagePrefix⟩
  let reversed (stage : FactorStage 𝐒 X₂) : Prop :=
    ∀ (stagePrefix : Xb.left.PartialIso stage.obj.left),
      (stagePrefix.symm.trans φ).toRationalMap = stage.fromBase.symm.toRationalMap →
      ∃ finish : Xb.left.PartialIso X₂.left,
        FactorChain downProjective (rebase stage stagePrefix) (rebase initial finish) ∧
          finish.toRationalMap = φ.toRationalMap
  have hInitialOver : initial.fromBase.IsOver (𝟙 X₂.left) (𝟙 X₂.left) := by
    change (X₂.left.topIso ≪≫ Iso.refl _ ≪≫ X₂.left.topIso.symm).hom ≫
      (⊤ : X₂.left.Opens).ι ≫ 𝟙 X₂.left = (⊤ : X₂.left.Opens).ι ≫ 𝟙 X₂.left
    simp
  have hInitialPartial :
      initial.fromBase.symm.toPartialMap.IsOver (𝟙 X₂.left) (𝟙 X₂.left) :=
    ⟨hInitialOver.symm⟩
  have hInitialRestrict := Scheme.PartialMap.isOver_iff_eq_restrict.mp hInitialPartial
  rw [Scheme.PartialMap.compHom_id] at hInitialRestrict
  have hInitialId : initial.fromBase.symm.toRationalMap = Scheme.RationalMap.id X₂.left := by
    change initial.fromBase.symm.toPartialMap.toRationalMap =
      (𝟙 X₂.left : X₂.left ⟶ X₂.left).toPartialMap.toRationalMap
    rw [hInitialRestrict, Scheme.PartialMap.restrict_toRationalMap]
  have hBase : upProjective initial → reversed initial := by
    intro hProjective stagePrefix hPrefix
    have hStage : downProjective (rebase initial stagePrefix) := by
      change StageProjectiveTo X₂ X₂ (stagePrefix.symm.trans φ).toRationalMap
      rw [hPrefix]
      exact hProjective
    refine ⟨stagePrefix, FactorChain.refl hStage, ?_⟩
    have hCompose := partialIso_trans_toRationalMap stagePrefix.symm φ stagePrefix.symm.toRationalMap rfl
    have hInverse : stagePrefix.symm.toRationalMap.comp φ.toRationalMap =
        Scheme.RationalMap.id X₂.left := hCompose.symm.trans (hPrefix.trans hInitialId)
    have hCompUnderEq {r s : Xb.left.RationalMap Xb.left} [r.IsDominant] [s.IsDominant]
        (h : r = s) : r.comp φ.toRationalMap = s.comp φ.toRationalMap := by
      subst s
      rfl
    calc
      stagePrefix.toRationalMap =
          stagePrefix.toRationalMap.comp (Scheme.RationalMap.id X₂.left) :=
        (Scheme.RationalMap.comp_id _).symm
      _ = stagePrefix.toRationalMap.comp
          (stagePrefix.symm.toRationalMap.comp φ.toRationalMap) :=
        (congrArg (fun r : X₂.left.RationalMap X₂.left =>
          stagePrefix.toRationalMap.comp r) hInverse).symm
      _ = (stagePrefix.toRationalMap.comp stagePrefix.symm.toRationalMap).comp φ.toRationalMap :=
        (Scheme.RationalMap.comp_assoc _ _ _).symm
      _ = (Scheme.RationalMap.id Xb.left).comp φ.toRationalMap :=
        hCompUnderEq stagePrefix.toRationalMap_comp_symm
      _ = φ.toRationalMap := Scheme.RationalMap.id_comp _
  have hStep {a b : FactorStage 𝐒 X₂} (haProjective : upProjective a) (hb : upProjective b)
      (f : a.obj.left.PartialIso b.obj.left) (hf : IsFactorStep a b f)
      (done : reversed a) : reversed b := by
    intro pB hpB
    have := a.integral
    have := b.integral
    let pA := pB.trans f.symm
    obtain ⟨hNew, hOld⟩ := hf.reverse_rebase_rational pB φ
    have hpA : (pA.symm.trans φ).toRationalMap = a.fromBase.symm.toRationalMap :=
      hNew.trans ((congrArg (fun r : b.obj.left.RationalMap X₂.left =>
        f.toRationalMap.comp r) hpB).trans hOld)
    obtain ⟨finish, hTail, hFinish⟩ := done pA hpA
    have hb' : downProjective (rebase b pB) := by
      change StageProjectiveTo b.obj X₂ (pB.symm.trans φ).toRationalMap
      rw [hpB]
      exact hb
    have ha' : downProjective (rebase a pA) := by
      change StageProjectiveTo a.obj X₂ (pA.symm.trans φ).toRationalMap
      rw [hpA]
      exact haProjective
    have hEdge : FactorChain downProjective (rebase b pB) (rebase a pA) :=
      (FactorChain.refl hb').tail (hf.reverse_rebase pB) ha'
    exact ⟨finish, hEdge.trans hTail, hFinish⟩
  have hUpward : FactorChain upProjective initial endpoint := upward
  have hResult : reversed endpoint :=
    hUpward.inductionOn (motive := reversed) hBase
      (fun ha hb f h ih => hStep ha hb f h ih)
  exact hResult p₀ (h₀.trans hUp.symm)

end HodgeAtoms
