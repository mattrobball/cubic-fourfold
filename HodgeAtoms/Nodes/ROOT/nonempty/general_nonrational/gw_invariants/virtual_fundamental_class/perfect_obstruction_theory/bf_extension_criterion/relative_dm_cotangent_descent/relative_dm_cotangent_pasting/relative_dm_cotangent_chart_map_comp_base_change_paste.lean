module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_square_source_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.cell_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.pullbackFunctor.api
import StacksFrontier.CategoryTheory.Sites.PushforwardContinuousCalculus
import StacksFrontier.CategoryTheory.Sites.Simplicial.AugmentationPushforwardCocycle
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.PseudonaturalityClosure
import StacksFrontier.CategoryTheory.Sites.Modules.Localization.RelocalizedMorphismComparison
import StacksFrontier.AlgebraicGeometry.Quot.CoherentStackPinnedMorphisms

section PushforwardCalculus
open CategoryTheory CategoryTheory.Functor
universe w
variable {C₁ C₂ C₃ C₄ : Type w} [SmallCategory C₁] [SmallCategory C₂]
  [SmallCategory C₃] [SmallCategory C₄]
  {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
  {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
  {F F' : C₁ ⥤ C₂} {G G' : C₂ ⥤ C₃} {FG : C₁ ⥤ C₃}
  [F.IsContinuous J₁ J₂] [F'.IsContinuous J₁ J₂]
  [G.IsContinuous J₂ J₃] [G'.IsContinuous J₂ J₃] [FG.IsContinuous J₁ J₃]
  [(F ⋙ G).IsContinuous J₁ J₃] [(F' ⋙ G).IsContinuous J₁ J₃]
  [(F ⋙ G').IsContinuous J₁ J₃]

private theorem pushComp (e : F ⋙ G ≅ FG) :
    Functor.sheafPushforwardContinuousComp' e (Type w) J₁ J₂ J₃ =
      Functor.sheafPushforwardContinuousIso e (Type w) J₁ J₃ := by
  apply Iso.ext
  exact Stacks.CategoryTheory.Functor.sheafPushforwardContinuousComp'_hom_eq _ _ _ _ e

private theorem pushWhiskerRight (e : F ≅ F') :
    Functor.isoWhiskerLeft (G.sheafPushforwardContinuous (Type w) J₂ J₃)
      (Functor.sheafPushforwardContinuousIso e (Type w) J₁ J₂) =
    Functor.sheafPushforwardContinuousIso (Functor.isoWhiskerRight e G)
      (Type w) J₁ J₃ := by
  apply Iso.ext
  exact Stacks.CategoryTheory.Functor.whiskerLeft_sheafPushforwardContinuousIso_hom
    (Type w) J₁ J₂ J₃ G e

private theorem pushWhiskerLeft (e : G ≅ G') :
    Functor.isoWhiskerRight (Functor.sheafPushforwardContinuousIso e (Type w) J₂ J₃)
      (F.sheafPushforwardContinuous (Type w) J₁ J₂) =
    Functor.sheafPushforwardContinuousIso (Functor.isoWhiskerLeft F e)
      (Type w) J₁ J₃ := by
  apply Iso.ext
  exact Stacks.CategoryTheory.Functor.whiskerRight_sheafPushforwardContinuousIso_hom
    (Type w) J₁ J₂ J₃ F e

private theorem pushAssoc (f : C₁ ⥤ C₂) (g : C₂ ⥤ C₃) (h : C₃ ⥤ C₄)
    [f.IsContinuous J₁ J₂] [g.IsContinuous J₂ J₃] [h.IsContinuous J₃ J₄]
    [(f ⋙ g).IsContinuous J₁ J₃] [(g ⋙ h).IsContinuous J₂ J₄]
    [((f ⋙ g) ⋙ h).IsContinuous J₁ J₄] [(f ⋙ g ⋙ h).IsContinuous J₁ J₄] :
    Functor.associator (h.sheafPushforwardContinuous (Type w) J₃ J₄)
      (g.sheafPushforwardContinuous (Type w) J₂ J₃)
      (f.sheafPushforwardContinuous (Type w) J₁ J₂) =
    Functor.sheafPushforwardContinuousIso (Functor.associator f g h).symm (Type w) J₁ J₄ := by
  apply Iso.ext
  ext M U x
  simp
  rfl


section Paste
variable {A₀ A₁ B₀ B₁ C₀ C₁ : Type w}
  [SmallCategory A₀] [SmallCategory A₁] [SmallCategory B₀]
  [SmallCategory B₁] [SmallCategory C₀] [SmallCategory C₁]
  (JA₀ : GrothendieckTopology A₀) (JA₁ : GrothendieckTopology A₁)
  (JB₀ : GrothendieckTopology B₀) (JB₁ : GrothendieckTopology B₁)
  (JC₀ : GrothendieckTopology C₀) (JC₁ : GrothendieckTopology C₁)
  (fa : A₀ ⥤ A₁) (fb : B₀ ⥤ B₁) (fc : C₀ ⥤ C₁)
  (p : A₁ ⥤ B₁) (p' : B₁ ⥤ C₁) (pp : A₁ ⥤ C₁)
  (q : A₀ ⥤ B₀) (q' : B₀ ⥤ C₀) (qq : A₀ ⥤ C₀)
  [fa.IsContinuous JA₀ JA₁] [fb.IsContinuous JB₀ JB₁] [fc.IsContinuous JC₀ JC₁]
  [p.IsContinuous JA₁ JB₁] [p'.IsContinuous JB₁ JC₁] [pp.IsContinuous JA₁ JC₁]
  [q.IsContinuous JA₀ JB₀] [q'.IsContinuous JB₀ JC₀] [qq.IsContinuous JA₀ JC₀]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem pushPaste (sp : pp ≅ p ⋙ p') (sq : qq ≅ q ⋙ q')
    (ep : fa ⋙ p ≅ q ⋙ fb) (ep' : fb ⋙ p' ≅ q' ⋙ fc)
    (epp : fa ⋙ pp ≅ qq ⋙ fc)
    (hsite : epp = isoWhiskerLeft fa sp ≪≫ (Functor.associator fa p p').symm ≪≫
      isoWhiskerRight ep p' ≪≫ Functor.associator q fb p' ≪≫ isoWhiskerLeft q ep' ≪≫
      (Functor.associator q q' fc).symm ≪≫ isoWhiskerRight sq.symm fc) :
    letI := Functor.isContinuous_comp p p' JA₁ JB₁ JC₁
    letI := Functor.isContinuous_comp q q' JA₀ JB₀ JC₀
    letI := Functor.isContinuous_comp fa p JA₀ JA₁ JB₁
    letI := Functor.isContinuous_comp q fb JA₀ JB₀ JB₁
    letI := Functor.isContinuous_comp fb p' JB₀ JB₁ JC₁
    letI := Functor.isContinuous_comp q' fc JB₀ JC₀ JC₁
    letI := Functor.isContinuous_comp fa pp JA₀ JA₁ JC₁
    letI := Functor.isContinuous_comp qq fc JA₀ JC₀ JC₁
    let S := Type w
    let FA := fa.sheafPushforwardContinuous S JA₀ JA₁
    let FB := fb.sheafPushforwardContinuous S JB₀ JB₁
    let FC := fc.sheafPushforwardContinuous S JC₀ JC₁
    let FP := p.sheafPushforwardContinuous S JA₁ JB₁
    let FP' := p'.sheafPushforwardContinuous S JB₁ JC₁
    let FQ := q.sheafPushforwardContinuous S JA₀ JB₀
    let FQ' := q'.sheafPushforwardContinuous S JB₀ JC₀
    let SP := Functor.sheafPushforwardContinuousIso sp S JA₁ JC₁
    let SQ := Functor.sheafPushforwardContinuousIso sq S JA₀ JC₀
    let EP := Functor.sheafPushforwardContinuousIso ep S JA₀ JB₁
    let EP' := Functor.sheafPushforwardContinuousIso ep' S JB₀ JC₁
    let EPP := Functor.sheafPushforwardContinuousIso epp S JA₀ JC₁
    EPP = isoWhiskerRight SP FA ≪≫ Functor.associator FP' FP FA ≪≫
      isoWhiskerLeft FP' EP ≪≫ (Functor.associator FP' FB FQ).symm ≪≫
      isoWhiskerRight EP' FQ ≪≫ Functor.associator FC FQ' FQ ≪≫
      isoWhiskerLeft FC SQ.symm := by
  dsimp only
  letI := Functor.isContinuous_comp p p' JA₁ JB₁ JC₁
  letI := Functor.isContinuous_comp q q' JA₀ JB₀ JC₀
  letI := Functor.isContinuous_comp fa p JA₀ JA₁ JB₁
  letI := Functor.isContinuous_comp q fb JA₀ JB₀ JB₁
  letI := Functor.isContinuous_comp fb p' JB₀ JB₁ JC₁
  letI := Functor.isContinuous_comp q' fc JB₀ JC₀ JC₁
  letI := Functor.isContinuous_comp fa pp JA₀ JA₁ JC₁
  letI := Functor.isContinuous_comp qq fc JA₀ JC₀ JC₁
  letI := Functor.isContinuous_comp (fa ⋙ p) p' JA₀ JB₁ JC₁
  letI := Functor.isContinuous_comp fa (p ⋙ p') JA₀ JA₁ JC₁
  letI := Functor.isContinuous_comp (q ⋙ fb) p' JA₀ JB₁ JC₁
  letI := Functor.isContinuous_comp q (fb ⋙ p') JA₀ JB₀ JC₁
  letI := Functor.isContinuous_comp q (q' ⋙ fc) JA₀ JB₀ JC₁
  letI := Functor.isContinuous_comp (q ⋙ q') fc JA₀ JC₀ JC₁
  have hh := congrArg (fun e => Functor.sheafPushforwardContinuousIso e (Type w) JA₀ JC₁) hsite
  simp only [Stacks.CategoryTheory.Functor.sheafPushforwardContinuousIso_trans,
    ← Stacks.CategoryTheory.Functor.sheafPushforwardContinuousIso_symm] at hh
  have h₁ : Functor.sheafPushforwardContinuousIso (isoWhiskerLeft fa sp) (Type w) JA₀ JC₁ =
      isoWhiskerRight (Functor.sheafPushforwardContinuousIso sp (Type w) JA₁ JC₁)
        (fa.sheafPushforwardContinuous (Type w) JA₀ JA₁) := by
    exact (pushWhiskerLeft (F := fa) (J₁ := JA₀) (J₂ := JA₁) (J₃ := JC₁) sp).symm
  have h₂ : (Functor.sheafPushforwardContinuousIso (Functor.associator fa p p') (Type w) JA₀ JC₁).symm =
      Functor.associator (p'.sheafPushforwardContinuous (Type w) JB₁ JC₁)
        (p.sheafPushforwardContinuous (Type w) JA₁ JB₁)
        (fa.sheafPushforwardContinuous (Type w) JA₀ JA₁) := by
    simpa only [← Stacks.CategoryTheory.Functor.sheafPushforwardContinuousIso_symm] using
      (pushAssoc (J₁ := JA₀) (J₂ := JA₁) (J₃ := JB₁) (J₄ := JC₁) fa p p').symm
  have h₃ : Functor.sheafPushforwardContinuousIso (isoWhiskerRight ep p') (Type w) JA₀ JC₁ =
      isoWhiskerLeft (p'.sheafPushforwardContinuous (Type w) JB₁ JC₁)
        (Functor.sheafPushforwardContinuousIso ep (Type w) JA₀ JB₁) := by
    exact (pushWhiskerRight (G := p') (J₁ := JA₀) (J₂ := JB₁) (J₃ := JC₁) ep).symm
  have h₄ : Functor.sheafPushforwardContinuousIso (Functor.associator q fb p') (Type w) JA₀ JC₁ =
      (Functor.associator (p'.sheafPushforwardContinuous (Type w) JB₁ JC₁)
        (fb.sheafPushforwardContinuous (Type w) JB₀ JB₁)
        (q.sheafPushforwardContinuous (Type w) JA₀ JB₀)).symm := by
    have h := congrArg (fun e => e.symm) (pushAssoc (J₁ := JA₀) (J₂ := JB₀) (J₃ := JB₁) (J₄ := JC₁) q fb p')
    simpa only [Stacks.CategoryTheory.Functor.sheafPushforwardContinuousIso_symm, Iso.symm_symm_eq] using h.symm
  have h₅ : Functor.sheafPushforwardContinuousIso (isoWhiskerLeft q ep') (Type w) JA₀ JC₁ =
      isoWhiskerRight (Functor.sheafPushforwardContinuousIso ep' (Type w) JB₀ JC₁)
        (q.sheafPushforwardContinuous (Type w) JA₀ JB₀) := by
    exact (pushWhiskerLeft (F := q) (J₁ := JA₀) (J₂ := JB₀) (J₃ := JC₁) ep').symm
  have h₆ : (Functor.sheafPushforwardContinuousIso (Functor.associator q q' fc) (Type w) JA₀ JC₁).symm =
      Functor.associator (fc.sheafPushforwardContinuous (Type w) JC₀ JC₁)
        (q'.sheafPushforwardContinuous (Type w) JB₀ JC₀)
        (q.sheafPushforwardContinuous (Type w) JA₀ JB₀) := by
    simpa only [← Stacks.CategoryTheory.Functor.sheafPushforwardContinuousIso_symm] using
      (pushAssoc (J₁ := JA₀) (J₂ := JB₀) (J₃ := JC₀) (J₄ := JC₁) q q' fc).symm
  have h₇ : Functor.sheafPushforwardContinuousIso (isoWhiskerRight sq.symm fc) (Type w) JA₀ JC₁ =
      isoWhiskerLeft (fc.sheafPushforwardContinuous (Type w) JC₀ JC₁)
        (Functor.sheafPushforwardContinuousIso sq (Type w) JA₀ JC₀).symm := by
    simpa only [← Stacks.CategoryTheory.Functor.sheafPushforwardContinuousIso_symm] using
      (pushWhiskerRight (G := fc) (J₁ := JA₀) (J₂ := JC₀) (J₃ := JC₁) sq.symm).symm
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇] at hh
  exact hh
end Paste

end PushforwardCalculus

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u w

namespace SimplicialSpaceEtaleSite
open CategoryTheory CategoryTheory.Functor Limits Opposite TauCeti.AlgebraicGeometry.Spaces
universe v
local notation "P" => pullbackFunctor
local notation "C" => pullbackFunctorCompIso

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackComp_pentagon {K : Type v} [Category.{w} K] {A B D S : Kᵒᵖ ⥤ AlgSpace.{u}}
    (dA : A ⟶ S) (p : B ⟶ A) (p' : D ⟶ B) :
    Functor.isoWhiskerLeft (P dA) (C p p') ≪≫ C dA (p' ≫ p) =
      (Functor.associator (P dA) (P p) (P p')).symm ≪≫
      Functor.isoWhiskerRight (C dA p) (P p') ≪≫ C (p ≫ dA) p' ≪≫
      eqToIso (congrArg P (Category.assoc p' p dA).symm) := by
  apply Iso.ext
  apply NatTrans.ext
  funext V
  have hf :
      (pullbackRightPullbackFstIso ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom)
        V.obj.hom.hom (p'.app V.obj.right).hom).hom ≫
        pullback.fst (((p'.app V.obj.right).hom ≫ (p.app V.obj.right).hom) ≫
          (dA.app V.obj.right).hom) V.obj.hom.hom =
      pullback.fst (p'.app V.obj.right).hom
        (pullback.fst ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom) V.obj.hom.hom) := by
    exact pullbackRightPullbackFstIso_hom_fst _ _ _
  have hs :
      (pullbackRightPullbackFstIso ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom)
        V.obj.hom.hom (p'.app V.obj.right).hom).hom ≫
        pullback.snd (((p'.app V.obj.right).hom ≫ (p.app V.obj.right).hom) ≫
          (dA.app V.obj.right).hom) V.obj.hom.hom =
      pullback.snd (p'.app V.obj.right).hom
        (pullback.fst ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom) V.obj.hom.hom) ≫
        pullback.snd ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom) V.obj.hom.hom := by
    exact pullbackRightPullbackFstIso_hom_snd _ _ _
  have hmapF : ((P p').map ((C dA p).hom.app V)).hom.left.hom ≫
      pullback.fst (p'.app V.obj.right).hom
        (pullback.fst ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom) V.obj.hom.hom) =
      pullback.fst (p'.app V.obj.right).hom
        (pullback.fst (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom)) := by
    exact pullbackFunctor_map_compIso_fst dA p p' V
  have houterF : (pullbackRightPullbackFstIso (p.app ((P dA).obj V).obj.right).hom
      ((P dA).obj V).obj.hom.hom (p'.app ((P dA).obj V).obj.right).hom).hom ≫
      pullback.fst ((p'.app V.obj.right).hom ≫ (p.app V.obj.right).hom)
        (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom) =
      pullback.fst (p'.app V.obj.right).hom
        (pullback.fst (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom)) := by
    exact pullbackFunctor_compIso_outer_fst dA p p' V
  have hmapS : ((P p').map ((C dA p).hom.app V)).hom.left.hom ≫
      pullback.snd (p'.app V.obj.right).hom
        (pullback.fst ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom) V.obj.hom.hom) =
      pullback.snd (p'.app V.obj.right).hom
        (pullback.fst (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom)) ≫
      (pullbackRightPullbackFstIso (dA.app V.obj.right).hom V.obj.hom.hom
        (p.app V.obj.right).hom).hom := by
    exact pullbackFunctor_map_compIso_snd dA p p' V
  have houterS : (pullbackRightPullbackFstIso (p.app ((P dA).obj V).obj.right).hom
      ((P dA).obj V).obj.hom.hom (p'.app ((P dA).obj V).obj.right).hom).hom ≫
      pullback.snd ((p'.app V.obj.right).hom ≫ (p.app V.obj.right).hom)
        (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom) =
      pullback.snd (p'.app V.obj.right).hom
        (pullback.fst (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom)) ≫
      pullback.snd (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom) := by
    exact pullbackRightPullbackFstIso_hom_snd _ _ _
  have hs2 : (pullbackRightPullbackFstIso (dA.app V.obj.right).hom V.obj.hom.hom
      (p.app V.obj.right).hom).hom ≫
      pullback.snd ((p.app V.obj.right).hom ≫ (dA.app V.obj.right).hom) V.obj.hom.hom =
      pullback.snd (p.app V.obj.right).hom (pullback.fst (dA.app V.obj.right).hom V.obj.hom.hom) ≫
      pullback.snd (dA.app V.obj.right).hom V.obj.hom.hom := by
    exact pullbackRightPullbackFstIso_hom_snd _ _ _
  have ha : ((Functor.associator (P dA) (P p) (P p')).symm.hom.app V) = 𝟙 _ := by
    exact Functor.associator_inv_app _ _ _ _
  have htF : ((eqToIso (congrArg P (Category.assoc p' p dA).symm)).hom.app V).hom.left.hom ≫
      pullback.fst (((p'.app V.obj.right).hom ≫ (p.app V.obj.right).hom) ≫
        (dA.app V.obj.right).hom) V.obj.hom.hom =
      pullback.fst ((p'.app V.obj.right).hom ≫ ((p.app V.obj.right).hom ≫
        (dA.app V.obj.right).hom)) V.obj.hom.hom := by
    exact pullbackFunctor_transport_fst (Category.assoc p' p dA).symm V
  have htS : ((eqToIso (congrArg P (Category.assoc p' p dA).symm)).hom.app V).hom.left.hom ≫
      pullback.snd (((p'.app V.obj.right).hom ≫ (p.app V.obj.right).hom) ≫
        (dA.app V.obj.right).hom) V.obj.hom.hom =
      pullback.snd ((p'.app V.obj.right).hom ≫ ((p.app V.obj.right).hom ≫
        (dA.app V.obj.right).hom)) V.obj.hom.hom := by
    exact pullbackFunctor_transport_snd (Category.assoc p' p dA).symm V
  have hmapR : ((P p').map ((C dA p).hom.app V)).hom.right = 𝟙 V.obj.right := by
    change ((C dA p).hom.app V).hom.right = 𝟙 V.obj.right
    exact pullbackFunctorCompIso_hom_app_right dA p V
  have htR := pullbackFunctor_transport_right (Category.assoc p' p dA).symm V
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · apply ObjectProperty.hom_ext
    apply pullback.hom_ext
    · simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
        NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Iso.symm_hom, Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
        Category.comp_id, ObjectProperty.FullSubcategory.comp_hom, Comma.comp_left,
        Category.assoc, pullbackFunctorCompIso_hom_app_left,
        pullbackFunctor_transport_fst, ha] <;>
      simp only [← Category.assoc, htF, htS, hf, hs, hmapF, hmapS, houterF,
        pullbackRightPullbackFstIso_hom_fst, pullbackRightPullbackFstIso_hom_snd]
    · simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
        NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Iso.symm_hom, Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
        Category.comp_id, ObjectProperty.FullSubcategory.comp_hom, Comma.comp_left,
        Category.assoc, pullbackFunctorCompIso_hom_app_left,
        pullbackFunctor_transport_snd, ha] <;>
      simp only [← Category.assoc, htF, htS, hf, hs, hmapF, hmapS, houterF,
        pullbackRightPullbackFstIso_hom_fst, pullbackRightPullbackFstIso_hom_snd, houterS] <;>
      simp only [Category.assoc, hs2]
  · simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Iso.symm_hom, Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
      Category.comp_id, ObjectProperty.FullSubcategory.comp_hom, Comma.comp_right,
      pullbackFunctorCompIso_hom_app_right, hmapR,
      pullbackFunctor_transport_right, ha, htR] <;>
    (change (𝟙 V.obj.right ≫ 𝟙 V.obj.right) = (𝟙 V.obj.right ≫ 𝟙 V.obj.right ≫ 𝟙 V.obj.right); simp)



set_option backward.isDefEq.respectTransparency false in
private theorem transport_whisker_right {K : Type v} [Category.{w} K]
    {A B D : Kᵒᵖ ⥤ AlgSpace.{u}} {f g : B ⟶ A} (h : f = g) (k : D ⟶ B) :
    Functor.isoWhiskerRight (eqToIso (congrArg P h)) (P k) =
    C f k ≪≫ eqToIso (congrArg P (congrArg (fun x => k ≫ x) h)) ≪≫ (C g k).symm := by
  cases h
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem transport_whisker_left {K : Type v} [Category.{w} K]
    {A B D : Kᵒᵖ ⥤ AlgSpace.{u}} {f g : B ⟶ A} (h : f = g) (k : A ⟶ D) :
    Functor.isoWhiskerLeft (P k) (eqToIso (congrArg P h)) =
    C k f ≪≫ eqToIso (congrArg P (congrArg (fun x => x ≫ k) h)) ≪≫ (C k g).symm := by
  cases h
  simp



set_option backward.isDefEq.respectTransparency false in
private theorem pentagon_cancel {K : Type v} [Category.{w} K] {A B D S : Kᵒᵖ ⥤ AlgSpace.{u}}
    (dA : A ⟶ S) (p : B ⟶ A) (p' : D ⟶ B) :
    (Functor.isoWhiskerLeft (P dA) (C p p')).symm ≪≫
      (Functor.associator (P dA) (P p) (P p')).symm ≪≫
      Functor.isoWhiskerRight (C dA p) (P p') =
    C dA (p' ≫ p) ≪≫ (eqToIso (congrArg P (Category.assoc p' p dA).symm)).symm ≪≫
      (C (p ≫ dA) p').symm := by
  let e := Functor.isoWhiskerLeft (P dA) (C p p')
  let t := eqToIso (congrArg P (Category.assoc p' p dA).symm)
  calc
    _ = e.symm ≪≫ ((Functor.associator (P dA) (P p) (P p')).symm ≪≫
          Functor.isoWhiskerRight (C dA p) (P p') ≪≫ C (p ≫ dA) p' ≪≫ t) ≪≫
          t.symm ≪≫ (C (p ≫ dA) p').symm := by simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl] <;> rfl
    _ = e.symm ≪≫ (e ≪≫ C dA (p' ≫ p)) ≪≫ t.symm ≪≫ (C (p ≫ dA) p').symm := by
      rw [← pullbackComp_pentagon dA p p']
    _ = _ := by simp [Iso.trans_assoc, e, t]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem pullbackFunctorCompIso_pasting_coherence {C' : Type v} [Category.{w} C']
    {A B D S T U : C'ᵒᵖ ⥤ AlgSpace.{u}}
    (dA : A ⟶ S) (dB : B ⟶ T) (dC : D ⟶ U)
    (p : B ⟶ A) (p' : D ⟶ B) (pPa : D ⟶ A)
    (q : T ⟶ S) (q' : U ⟶ T) (qPa : U ⟶ S)
    (hp : pPa = p' ≫ p) (hq : qPa = q' ≫ q)
    (wP : p ≫ dA = dB ≫ q) (wP' : p' ≫ dB = dC ≫ q')
    (wPa : pPa ≫ dA = dC ≫ qPa) :
    let EσP := eqToIso (congrArg P hp) ≪≫ (C p p').symm
    let EσQ := eqToIso (congrArg P hq) ≪≫ (C q q').symm
    let EdP := C dA p ≪≫ eqToIso (congrArg P wP) ≪≫ (C q dB).symm
    let EdP' := C dB p' ≪≫ eqToIso (congrArg P wP') ≪≫ (C q' dC).symm
    let Ebig := isoWhiskerLeft (P dA) EσP ≪≫
      (Functor.associator (P dA) (P p) (P p')).symm ≪≫
      isoWhiskerRight EdP (P p') ≪≫
      Functor.associator (P q) (P dB) (P p') ≪≫
      isoWhiskerLeft (P q) EdP' ≪≫
      (Functor.associator (P q) (P q') (P dC)).symm ≪≫
      isoWhiskerRight EσQ.symm (P dC)
    let Eouter := C dA pPa ≪≫ eqToIso (congrArg P wPa) ≪≫ (C qPa dC).symm
    Ebig = Eouter := by
  subst pPa
  subst qPa
  have wpaste : (p' ≫ p) ≫ dA = dC ≫ (q' ≫ q) :=
    (Category.assoc p' p dA).trans
      ((congrArg (fun x => p' ≫ x) wP).trans
        ((Category.assoc p' dB q).symm.trans
          ((congrArg (fun x => x ≫ q) wP').trans (Category.assoc dC q' q))))
  have heq : wPa = wpaste := Subsingleton.elim _ _
  rw [heq]
  dsimp only
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl,
    Functor.isoWhiskerLeft_refl, Functor.isoWhiskerRight_refl]
  simp only [Functor.isoWhiskerRight_trans, Functor.isoWhiskerLeft_trans,
    Iso.symm_symm_eq, ← Functor.isoWhiskerLeft_symm]
  simp only [← Iso.trans_assoc, pentagon_cancel]
  simp only [Iso.trans_assoc, pentagon_cancel]
  rw [transport_whisker_right wP p', transport_whisker_left wP' q]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  have hmid : (C (dB ≫ q) p').symm ≪≫
      Functor.isoWhiskerRight (C q dB).symm (P p') ≪≫
      Functor.associator (P q) (P dB) (P p') ≪≫
      Functor.isoWhiskerLeft (P q) (C dB p') ≪≫ C q (p' ≫ dB) =
      eqToIso (congrArg P (Category.assoc p' dB q).symm) := by
    have hx := congrArg (fun e => e.symm) (pentagon_cancel q dB p')
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Functor.isoWhiskerRight_symm,
      Functor.isoWhiskerLeft_symm, Iso.trans_assoc] at hx
    calc
      _ = (C (dB ≫ q) p').symm ≪≫
          (Functor.isoWhiskerRight (C q dB).symm (P p') ≪≫
            Functor.associator (P q) (P dB) (P p') ≪≫
            Functor.isoWhiskerLeft (P q) (C dB p')) ≪≫ C q (p' ≫ dB) := by
        simp only [Iso.trans_assoc]
      _ = (C (dB ≫ q) p').symm ≪≫
          (C (dB ≫ q) p' ≪≫ eqToIso (congrArg P (Category.assoc p' dB q).symm) ≪≫
            (C q (p' ≫ dB)).symm) ≪≫ C q (p' ≫ dB) := by rw [hx]
      _ = _ := by simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id,
        Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl, Iso.refl_trans]
  let rest := eqToIso (congrArg P (congrArg (fun x => x ≫ q) wP')) ≪≫
    (eqToIso (congrArg P (Category.assoc dC q' q).symm)).symm ≪≫
    (C (q' ≫ q) dC).symm
  have hmidR := congrArg (fun e => e ≪≫ rest) hmid
  simp only [Iso.trans_assoc] at hmidR
  rw [hmidR]
  dsimp only [rest]
  have ht : (eqToIso (congrArg P (Category.assoc p' p dA).symm)).symm ≪≫
      eqToIso (congrArg P (congrArg (fun x => p' ≫ x) wP)) ≪≫
      eqToIso (congrArg P (Category.assoc p' dB q).symm) ≪≫
      eqToIso (congrArg P (congrArg (fun x => x ≫ q) wP')) ≪≫
      (eqToIso (congrArg P (Category.assoc dC q' q).symm)).symm =
      eqToIso (congrArg P wpaste) := by
    simp only [Stacks.CategoryTheory.eqToIso_symm_eq, ← Iso.trans_assoc, eqToIso_trans]
  have hz := congrArg (fun e => C dA (p' ≫ p) ≪≫ e ≪≫ (C (q' ≫ q) dC).symm) ht
  simpa only [← Iso.trans_assoc] using hz


private theorem pushSiteEq {A B : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {a b : A ⟶ B} (h : a = b) :
    letI := (pullbackFunctor_isSiteMorphism a).1
    letI := (pullbackFunctor_isSiteMorphism b).1
    eqToIso (congrArg (fun m => (ringedToposMorphism m (pullbackFunctor_isSiteMorphism m)).geometric.R) h) =
      Functor.sheafPushforwardContinuousIso (eqToIso (congrArg pullbackFunctor h))
        (Type (u + 1)) (topology B) (topology A) := by
  letI := (pullbackFunctor_isSiteMorphism a).1
  letI := (pullbackFunctor_isSiteMorphism b).1
  exact (Stacks.CategoryTheory.Functor.sheafPushforwardContinuousIso_eqToIso
    (topology B) (topology A) (congrArg pullbackFunctor h)
    (congrArg (fun m => (ringedToposMorphism m (pullbackFunctor_isSiteMorphism m)).geometric.R) h)).symm


local notation "R" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem sitePushPaste {A B D S T U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (dA : A ⟶ S) (dB : B ⟶ T) (dC : D ⟶ U)
    (p : B ⟶ A) (p' : D ⟶ B) (pPa : D ⟶ A)
    (q : T ⟶ S) (q' : U ⟶ T) (qPa : U ⟶ S)
    (hp : pPa = p' ≫ p) (hq : qPa = q' ≫ q)
    (wP : p ≫ dA = dB ≫ q) (wP' : p' ≫ dB = dC ≫ q')
    (wPa : pPa ≫ dA = dC ≫ qPa) :
    letI := (pullbackFunctor_isSiteMorphism dA).1
    letI := (pullbackFunctor_isSiteMorphism dB).1
    letI := (pullbackFunctor_isSiteMorphism dC).1
    letI := (pullbackFunctor_isSiteMorphism p).1
    letI := (pullbackFunctor_isSiteMorphism p').1
    letI := (pullbackFunctor_isSiteMorphism pPa).1
    letI := (pullbackFunctor_isSiteMorphism q).1
    letI := (pullbackFunctor_isSiteMorphism q').1
    letI := (pullbackFunctor_isSiteMorphism qPa).1
    letI := (pullbackFunctor_isSiteMorphism (p' ≫ p)).1
    letI := (pullbackFunctor_isSiteMorphism (q' ≫ q)).1
    letI := (pullbackFunctor_isSiteMorphism (p ≫ dA)).1
    letI := (pullbackFunctor_isSiteMorphism (p' ≫ dB)).1
    letI := (pullbackFunctor_isSiteMorphism (pPa ≫ dA)).1
    letI := (pullbackFunctor_isSiteMorphism (dB ≫ q)).1
    letI := (pullbackFunctor_isSiteMorphism (dC ≫ q')).1
    letI := (pullbackFunctor_isSiteMorphism (dC ≫ qPa)).1
    let FdA := (R dA).geometric.R
    let FdB := (R dB).geometric.R
    let FdC := (R dC).geometric.R
    let Fp := (R p).geometric.R
    let Fp' := (R p').geometric.R
    let Fq := (R q).geometric.R
    let Fq' := (R q').geometric.R
    let SP := eqToIso (congrArg (fun m => (R m).geometric.R) hp) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso p p') (Type (u + 1)) (topology A) (topology B) (topology D)).symm
    let SQ := eqToIso (congrArg (fun m => (R m).geometric.R) hq) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso q q') (Type (u + 1)) (topology S) (topology T) (topology U)).symm
    let EP := Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso dA p) (Type (u + 1)) (topology S) (topology A) (topology B) ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) wP) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso q dB) (Type (u + 1)) (topology S) (topology T) (topology B)).symm
    let EP' := Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso dB p') (Type (u + 1)) (topology T) (topology B) (topology D) ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) wP') ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso q' dC) (Type (u + 1)) (topology T) (topology U) (topology D)).symm
    let EPa := Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso dA pPa) (Type (u + 1)) (topology S) (topology A) (topology D) ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) wPa) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso qPa dC) (Type (u + 1)) (topology S) (topology U) (topology D)).symm
    EPa = Functor.isoWhiskerRight SP FdA ≪≫ Functor.associator Fp' Fp FdA ≪≫
      Functor.isoWhiskerLeft Fp' EP ≪≫ (Functor.associator Fp' FdB Fq).symm ≪≫
      Functor.isoWhiskerRight EP' Fq ≪≫ Functor.associator FdC Fq' Fq ≪≫
      Functor.isoWhiskerLeft FdC SQ.symm := by
  dsimp only
  letI := (pullbackFunctor_isSiteMorphism dA).1
  letI := (pullbackFunctor_isSiteMorphism dB).1
  letI := (pullbackFunctor_isSiteMorphism dC).1
  letI := (pullbackFunctor_isSiteMorphism p).1
  letI := (pullbackFunctor_isSiteMorphism p').1
  letI := (pullbackFunctor_isSiteMorphism pPa).1
  letI := (pullbackFunctor_isSiteMorphism q).1
  letI := (pullbackFunctor_isSiteMorphism q').1
  letI := (pullbackFunctor_isSiteMorphism qPa).1
  letI := (pullbackFunctor_isSiteMorphism (p' ≫ p)).1
  letI := (pullbackFunctor_isSiteMorphism (q' ≫ q)).1
  letI := (pullbackFunctor_isSiteMorphism (p ≫ dA)).1
  letI := (pullbackFunctor_isSiteMorphism (p' ≫ dB)).1
  letI := (pullbackFunctor_isSiteMorphism (pPa ≫ dA)).1
  letI := (pullbackFunctor_isSiteMorphism (dB ≫ q)).1
  letI := (pullbackFunctor_isSiteMorphism (dC ≫ q')).1
  letI := (pullbackFunctor_isSiteMorphism (dC ≫ qPa)).1
  letI := Functor.isContinuous_comp (pullbackFunctor dA)
    (pullbackFunctor pPa) (topology _)
    (topology _) (topology _)
  letI := Functor.isContinuous_comp (pullbackFunctor qPa)
    (pullbackFunctor dC) (topology _)
    (topology _) (topology _)
  letI := Functor.isContinuous_comp (pullbackFunctor p)
    (pullbackFunctor p') (topology _)
    (topology _) (topology _)
  letI := Functor.isContinuous_comp (pullbackFunctor q)
    (pullbackFunctor q') (topology _)
    (topology _) (topology _)
  letI := Functor.isContinuous_comp (pullbackFunctor dA)
    (pullbackFunctor p) (topology _)
    (topology _) (topology _)
  letI := Functor.isContinuous_comp (pullbackFunctor q)
    (pullbackFunctor dB) (topology _)
    (topology _) (topology _)
  letI := Functor.isContinuous_comp (pullbackFunctor dB)
    (pullbackFunctor p') (topology _)
    (topology _) (topology _)
  letI := Functor.isContinuous_comp (pullbackFunctor q')
    (pullbackFunctor dC) (topology _)
    (topology _) (topology _)
  let eP := eqToIso (congrArg pullbackFunctor hp) ≪≫
    (pullbackFunctorCompIso p p').symm
  let eQ := eqToIso (congrArg pullbackFunctor hq) ≪≫
    (pullbackFunctorCompIso q q').symm
  let eD := pullbackFunctorCompIso dA p ≪≫
    eqToIso (congrArg pullbackFunctor wP) ≪≫
    (pullbackFunctorCompIso q dB).symm
  let eD' := pullbackFunctorCompIso dB p' ≪≫
    eqToIso (congrArg pullbackFunctor wP') ≪≫
    (pullbackFunctorCompIso q' dC).symm
  let eDa := pullbackFunctorCompIso dA pPa ≪≫
    eqToIso (congrArg pullbackFunctor wPa) ≪≫
    (pullbackFunctorCompIso qPa dC).symm
  have hsite := (pullbackFunctorCompIso_pasting_coherence
    dA dB dC p p' pPa q q' qPa hp hq wP wP' wPa).symm
  have hpush := pushPaste (topology _) (topology _)
    (topology _) (topology _)
    (topology _) (topology _)
    (pullbackFunctor dA) (pullbackFunctor dB)
    (pullbackFunctor dC) (pullbackFunctor p)
    (pullbackFunctor p') (pullbackFunctor pPa)
    (pullbackFunctor q) (pullbackFunctor q')
    (pullbackFunctor qPa) eP eQ eD eD' eDa hsite
  dsimp only [eP, eQ, eD, eD', eDa] at hpush
  simp only [Stacks.CategoryTheory.Functor.sheafPushforwardContinuousIso_trans,
    ← Stacks.CategoryTheory.Functor.sheafPushforwardContinuousIso_symm] at hpush
  simp only [pushComp]
  have hpEq := pushSiteEq hp
  have hqEq := pushSiteEq hq
  have hwPEq := pushSiteEq wP
  have hwP'Eq := pushSiteEq wP'
  have hwPaEq := pushSiteEq wPa
  simp only [hpEq, hqEq, hwPEq, hwP'Eq, hwPaEq]
  exact hpush


end SimplicialSpaceEtaleSite

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem chartCellPastes_of_beta
    {TA RA TB RB TC RC : Type w}
    [Category.{w} TA] [Category.{w} RA] [Category.{w} TB] [Category.{w} RB]
    [Category.{w} TC] [Category.{w} RC]
    {JA : GrothendieckTopology TA} {JB : GrothendieckTopology TB}
    {JC : GrothendieckTopology TC} {KA : GrothendieckTopology RA}
    {KB : GrothendieckTopology RB} {KC : GrothendieckTopology RC}
    {A : Sheaf JA CommRingCat.{w}} {B : Sheaf JB CommRingCat.{w}}
    {C : Sheaf JC CommRingCat.{w}} {A' : Sheaf KA CommRingCat.{w}}
    {B' : Sheaf KB CommRingCat.{w}} {C' : Sheaf KC CommRingCat.{w}}
    {F : Sheaf.RingedToposMorphism A A'} {Fm : Sheaf.RingedToposMorphism B B'}
    {F' : Sheaf.RingedToposMorphism C C'}
    {p : Sheaf.RingedToposMorphism A' C'} {p₁ : Sheaf.RingedToposMorphism A' B'}
    {p₂ : Sheaf.RingedToposMorphism B' C'}
    {q : Sheaf.RingedToposMorphism A C} {q₁ : Sheaf.RingedToposMorphism A B}
    {q₂ : Sheaf.RingedToposMorphism B C}
    {δ : Sheaf.RingedToposMorphism.Iso (F.comp p) (q.comp F')}
    {d₁ : Sheaf.RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm)}
    {d₂ : Sheaf.RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F')}
    {σP : Sheaf.RingedToposMorphism.Iso p (p₁.comp p₂)}
    {σQ : Sheaf.RingedToposMorphism.Iso q (q₁.comp q₂)}
    (hβ : δ.toGeometricIso.beta =
      Functor.isoWhiskerRight σP.toGeometricIso.beta F.geometric.R ≪≫
        Functor.associator p₂.geometric.R p₁.geometric.R F.geometric.R ≪≫
        Functor.isoWhiskerLeft p₂.geometric.R d₁.toGeometricIso.beta ≪≫
        (Functor.associator p₂.geometric.R Fm.geometric.R q₁.geometric.R).symm ≪≫
        Functor.isoWhiskerRight d₂.toGeometricIso.beta q₁.geometric.R ≪≫
        Functor.associator F'.geometric.R q₂.geometric.R q₁.geometric.R ≪≫
        Functor.isoWhiskerLeft F'.geometric.R σQ.toGeometricIso.beta.symm) :
    RingedToposChartCellPastes δ d₁ d₂ σP σQ := by
  obtain ⟨z, hz⟩ := ringedToposChartCellPastes_exists d₁ d₂ σP σQ
  have hzβ : z.toGeometricIso.beta =
      Functor.isoWhiskerRight σP.toGeometricIso.beta F.geometric.R ≪≫
        Functor.associator p₂.geometric.R p₁.geometric.R F.geometric.R ≪≫
        Functor.isoWhiskerLeft p₂.geometric.R d₁.toGeometricIso.beta ≪≫
        (Functor.associator p₂.geometric.R Fm.geometric.R q₁.geometric.R).symm ≪≫
        Functor.isoWhiskerRight d₂.toGeometricIso.beta q₁.geometric.R ≪≫
        Functor.associator F'.geometric.R q₂.geometric.R q₁.geometric.R ≪≫
        Functor.isoWhiskerLeft F'.geometric.R σQ.toGeometricIso.beta.symm := by
    let za : F.geometric.L ⋙ p.geometric.L ≅ q.geometric.L ⋙ F'.geometric.L :=
      z.toGeometricIso.alpha
    let zb : p.geometric.R ⋙ F.geometric.R ≅ F'.geometric.R ⋙ q.geometric.R :=
      z.toGeometricIso.beta
    let pa : p.geometric.L ≅ p₁.geometric.L ⋙ p₂.geometric.L := σP.toGeometricIso.alpha
    let pb : p.geometric.R ≅ p₂.geometric.R ⋙ p₁.geometric.R := σP.toGeometricIso.beta
    let qa : q.geometric.L ≅ q₁.geometric.L ⋙ q₂.geometric.L := σQ.toGeometricIso.alpha
    let qb : q.geometric.R ≅ q₂.geometric.R ⋙ q₁.geometric.R := σQ.toGeometricIso.beta
    let a₁ : F.geometric.L ⋙ p₁.geometric.L ≅ q₁.geometric.L ⋙ Fm.geometric.L :=
      d₁.toGeometricIso.alpha
    let b₁ : p₁.geometric.R ⋙ F.geometric.R ≅ Fm.geometric.R ⋙ q₁.geometric.R :=
      d₁.toGeometricIso.beta
    let a₂ : Fm.geometric.L ⋙ p₂.geometric.L ≅ q₂.geometric.L ⋙ F'.geometric.L :=
      d₂.toGeometricIso.alpha
    let b₂ : p₂.geometric.R ⋙ Fm.geometric.R ≅ F'.geometric.R ⋙ q₂.geometric.R :=
      d₂.toGeometricIso.beta
    have hza : za = Functor.isoWhiskerLeft F.geometric.L pa ≪≫
        (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L).symm ≪≫
        Functor.isoWhiskerRight a₁ p₂.geometric.L ≪≫
        Functor.associator q₁.geometric.L Fm.geometric.L p₂.geometric.L ≪≫
        Functor.isoWhiskerLeft q₁.geometric.L a₂ ≪≫
        (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L).symm ≪≫
        Functor.isoWhiskerRight qa.symm F'.geometric.L :=
      (ringedToposChartCellPastes_iff z d₁ d₂ σP σQ).mp hz
    have hzb : zb = conjugateIsoEquiv (F.geometric.adj.comp p.geometric.adj)
        (q.geometric.adj.comp F'.geometric.adj) za.symm :=
      Sheaf.geometricIso_beta_eq_conjugate z.toGeometricIso
    change zb = Functor.isoWhiskerRight pb F.geometric.R ≪≫
        Functor.associator p₂.geometric.R p₁.geometric.R F.geometric.R ≪≫
        Functor.isoWhiskerLeft p₂.geometric.R b₁ ≪≫
        (Functor.associator p₂.geometric.R Fm.geometric.R q₁.geometric.R).symm ≪≫
        Functor.isoWhiskerRight b₂ q₁.geometric.R ≪≫
        Functor.associator F'.geometric.R q₂.geometric.R q₁.geometric.R ≪≫
        Functor.isoWhiskerLeft F'.geometric.R qb.symm
    rw [hzb, hza]
    simp only [Iso.trans_symm, Functor.isoWhiskerLeft_symm,
      Functor.isoWhiskerRight_symm, Iso.symm_symm_eq,
      Stacks.Mates.conjugateIsoEquiv_isoWhiskerRight]
    rw [Stacks.Mates.conjugateIsoEquiv_trans
      (F.geometric.adj.comp p.geometric.adj)
      (F.geometric.adj.comp (p₁.geometric.adj.comp p₂.geometric.adj))
      (q.geometric.adj.comp F'.geometric.adj)]
    rw [Stacks.Mates.conjugateIsoEquiv_trans
      (F.geometric.adj.comp (p₁.geometric.adj.comp p₂.geometric.adj))
      ((F.geometric.adj.comp p₁.geometric.adj).comp p₂.geometric.adj)
      (q.geometric.adj.comp F'.geometric.adj)]
    rw [Stacks.Mates.conjugateIsoEquiv_trans
      ((F.geometric.adj.comp p₁.geometric.adj).comp p₂.geometric.adj)
      ((q₁.geometric.adj.comp Fm.geometric.adj).comp p₂.geometric.adj)
      (q.geometric.adj.comp F'.geometric.adj)]
    rw [Stacks.Mates.conjugateIsoEquiv_trans
      ((q₁.geometric.adj.comp Fm.geometric.adj).comp p₂.geometric.adj)
      (q₁.geometric.adj.comp (Fm.geometric.adj.comp p₂.geometric.adj))
      (q.geometric.adj.comp F'.geometric.adj)]
    rw [Stacks.Mates.conjugateIsoEquiv_trans
      (q₁.geometric.adj.comp (Fm.geometric.adj.comp p₂.geometric.adj))
      (q₁.geometric.adj.comp (q₂.geometric.adj.comp F'.geometric.adj))
      (q.geometric.adj.comp F'.geometric.adj)]
    rw [Stacks.Mates.conjugateIsoEquiv_trans
      (q₁.geometric.adj.comp (q₂.geometric.adj.comp F'.geometric.adj))
      ((q₁.geometric.adj.comp q₂.geometric.adj).comp F'.geometric.adj)
      (q.geometric.adj.comp F'.geometric.adj)]
    simp only [Stacks.Mates.conjugateIsoEquiv_isoWhiskerLeft,
      Stacks.Mates.conjugateIsoEquiv_isoWhiskerRight]
    have hpb : conjugateIsoEquiv p.geometric.adj
        (p₁.geometric.adj.comp p₂.geometric.adj) pa.symm = pb :=
      (Sheaf.geometricIso_beta_eq_conjugate σP.toGeometricIso).symm
    have hb₁ : conjugateIsoEquiv (F.geometric.adj.comp p₁.geometric.adj)
        (q₁.geometric.adj.comp Fm.geometric.adj) a₁.symm = b₁ :=
      (Sheaf.geometricIso_beta_eq_conjugate d₁.toGeometricIso).symm
    have hb₂ : conjugateIsoEquiv (Fm.geometric.adj.comp p₂.geometric.adj)
        (q₂.geometric.adj.comp F'.geometric.adj) a₂.symm = b₂ :=
      (Sheaf.geometricIso_beta_eq_conjugate d₂.toGeometricIso).symm
    have hqb0 : conjugateIsoEquiv q.geometric.adj
        (q₁.geometric.adj.comp q₂.geometric.adj) qa.symm = qb :=
      (Sheaf.geometricIso_beta_eq_conjugate σQ.toGeometricIso).symm
    have hqb : conjugateIsoEquiv (q₁.geometric.adj.comp q₂.geometric.adj)
        q.geometric.adj qa = qb.symm := by
      simpa only [Iso.symm_symm_eq, hqb0] using
        Stacks.Mates.conjugateIsoEquiv_iso_symm q.geometric.adj
          (q₁.geometric.adj.comp q₂.geometric.adj) qa.symm
    have has₁ : conjugateIsoEquiv
        (F.geometric.adj.comp (p₁.geometric.adj.comp p₂.geometric.adj))
        ((F.geometric.adj.comp p₁.geometric.adj).comp p₂.geometric.adj)
        (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L) =
        Functor.associator p₂.geometric.R p₁.geometric.R F.geometric.R := by
      apply Iso.ext
      exact CategoryTheory.conjugateEquiv_associator_hom
        F.geometric.adj p₁.geometric.adj p₂.geometric.adj
    have has₂ : conjugateIsoEquiv
        ((q₁.geometric.adj.comp Fm.geometric.adj).comp p₂.geometric.adj)
        (q₁.geometric.adj.comp (Fm.geometric.adj.comp p₂.geometric.adj))
        (Functor.associator q₁.geometric.L Fm.geometric.L p₂.geometric.L).symm =
        (Functor.associator p₂.geometric.R Fm.geometric.R q₁.geometric.R).symm := by
      apply Iso.ext
      exact Stacks.CategoryTheory.conjugateEquiv_associator_inv
        q₁.geometric.adj Fm.geometric.adj p₂.geometric.adj
    have has₃ : conjugateIsoEquiv
        (q₁.geometric.adj.comp (q₂.geometric.adj.comp F'.geometric.adj))
        ((q₁.geometric.adj.comp q₂.geometric.adj).comp F'.geometric.adj)
        (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L) =
        Functor.associator F'.geometric.R q₂.geometric.R q₁.geometric.R := by
      apply Iso.ext
      exact CategoryTheory.conjugateEquiv_associator_hom
        q₁.geometric.adj q₂.geometric.adj F'.geometric.adj
    rw [hpb, has₁, hb₁, has₂, hb₂, has₃, hqb]
  have hb : δ.toGeometricIso.beta = z.toGeometricIso.beta := hβ.trans hzβ.symm
  have hc : conjugateIsoEquiv (F.comp p).geometric.adj (q.comp F').geometric.adj
      δ.toGeometricIso.alpha.symm =
      conjugateIsoEquiv (F.comp p).geometric.adj (q.comp F').geometric.adj
        z.toGeometricIso.alpha.symm := by
    simpa only [← Sheaf.geometricIso_beta_eq_conjugate] using hb
  have halpha := (conjugateIsoEquiv (F.comp p).geometric.adj
    (q.comp F').geometric.adj).injective hc
  have heq : δ = z := Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq δ z (by
    simpa only [Iso.symm_symm_eq] using congrArg Iso.symm halpha)
  rw [heq]
  exact hz



namespace SimplicialSpaceEtaleSite

local notation "R" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem chartCellPastes_pinned {A B D S T U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (dA : A ⟶ S) (dB : B ⟶ T) (dC : D ⟶ U)
    (p : B ⟶ A) (p' : D ⟶ B) (pPa : D ⟶ A)
    (q : T ⟶ S) (q' : U ⟶ T) (qPa : U ⟶ S)
    (hp : pPa = p' ≫ p) (hq : qPa = q' ≫ q)
    (wP : p ≫ dA = dB ≫ q) (wP' : p' ≫ dB = dC ≫ q')
    (wPa : pPa ≫ dA = dC ≫ qPa) :
    letI := (pullbackFunctor_isSiteMorphism dA).1
    letI := (pullbackFunctor_isSiteMorphism dB).1
    letI := (pullbackFunctor_isSiteMorphism dC).1
    letI := (pullbackFunctor_isSiteMorphism p).1
    letI := (pullbackFunctor_isSiteMorphism p').1
    letI := (pullbackFunctor_isSiteMorphism pPa).1
    letI := (pullbackFunctor_isSiteMorphism q).1
    letI := (pullbackFunctor_isSiteMorphism q').1
    letI := (pullbackFunctor_isSiteMorphism qPa).1
    letI := (pullbackFunctor_isSiteMorphism (p' ≫ p)).1
    letI := (pullbackFunctor_isSiteMorphism (q' ≫ q)).1
    letI := (pullbackFunctor_isSiteMorphism (p ≫ dA)).1
    letI := (pullbackFunctor_isSiteMorphism (p' ≫ dB)).1
    letI := (pullbackFunctor_isSiteMorphism (pPa ≫ dA)).1
    letI := (pullbackFunctor_isSiteMorphism (dB ≫ q)).1
    letI := (pullbackFunctor_isSiteMorphism (dC ≫ q')).1
    letI := (pullbackFunctor_isSiteMorphism (dC ≫ qPa)).1
    let FdA := (R dA).geometric.R
    let FdB := (R dB).geometric.R
    let FdC := (R dC).geometric.R
    let Fp := (R p).geometric.R
    let Fp' := (R p').geometric.R
    let Fq := (R q).geometric.R
    let Fq' := (R q').geometric.R
    let SP := eqToIso (congrArg (fun m => (R m).geometric.R) hp) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso p p') (Type (u + 1)) (topology A) (topology B) (topology D)).symm
    let SQ := eqToIso (congrArg (fun m => (R m).geometric.R) hq) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso q q') (Type (u + 1)) (topology S) (topology T) (topology U)).symm
    let EP := Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso dA p) (Type (u + 1)) (topology S) (topology A) (topology B) ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) wP) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso q dB) (Type (u + 1)) (topology S) (topology T) (topology B)).symm
    let EP' := Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso dB p') (Type (u + 1)) (topology T) (topology B) (topology D) ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) wP') ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso q' dC) (Type (u + 1)) (topology T) (topology U) (topology D)).symm
    let EPa := Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso dA pPa) (Type (u + 1)) (topology S) (topology A) (topology D) ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) wPa) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso qPa dC) (Type (u + 1)) (topology S) (topology U) (topology D)).symm
    ∀ (δ : Sheaf.RingedToposMorphism.Iso ((R dA).comp (R pPa)) ((R qPa).comp (R dC)))
      (δ₁ : Sheaf.RingedToposMorphism.Iso ((R dA).comp (R p)) ((R q).comp (R dB)))
      (δ₂ : Sheaf.RingedToposMorphism.Iso ((R dB).comp (R p')) ((R q').comp (R dC)))
      (σP : Sheaf.RingedToposMorphism.Iso (R pPa) ((R p).comp (R p')))
      (σQ : Sheaf.RingedToposMorphism.Iso (R qPa) ((R q).comp (R q'))),
      δ.toGeometricIso.beta = EPa → δ₁.toGeometricIso.beta = EP → δ₂.toGeometricIso.beta = EP' →
      σP.toGeometricIso.beta = SP → σQ.toGeometricIso.beta = SQ →
      RingedToposChartCellPastes δ δ₁ δ₂ σP σQ := by
  dsimp only
  intro δ δ₁ δ₂ σP σQ hδ hδ₁ hδ₂ hσP hσQ
  apply chartCellPastes_of_beta
  rw [hδ, hσP, hδ₁, hδ₂, hσQ]
  exact sitePushPaste dA dB dC p p' pPa q q' qPa hp hq wP wP' wPa

public theorem chartCellPastes_pinned_public {A B D S T U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (dA : A ⟶ S) (dB : B ⟶ T) (dC : D ⟶ U)
    (p : B ⟶ A) (p' : D ⟶ B) (pPa : D ⟶ A)
    (q : T ⟶ S) (q' : U ⟶ T) (qPa : U ⟶ S)
    (hp : pPa = p' ≫ p) (hq : qPa = q' ≫ q)
    (wP : p ≫ dA = dB ≫ q) (wP' : p' ≫ dB = dC ≫ q')
    (wPa : pPa ≫ dA = dC ≫ qPa) :
    letI := (pullbackFunctor_isSiteMorphism dA).1
    letI := (pullbackFunctor_isSiteMorphism dB).1
    letI := (pullbackFunctor_isSiteMorphism dC).1
    letI := (pullbackFunctor_isSiteMorphism p).1
    letI := (pullbackFunctor_isSiteMorphism p').1
    letI := (pullbackFunctor_isSiteMorphism pPa).1
    letI := (pullbackFunctor_isSiteMorphism q).1
    letI := (pullbackFunctor_isSiteMorphism q').1
    letI := (pullbackFunctor_isSiteMorphism qPa).1
    letI := (pullbackFunctor_isSiteMorphism (p' ≫ p)).1
    letI := (pullbackFunctor_isSiteMorphism (q' ≫ q)).1
    letI := (pullbackFunctor_isSiteMorphism (p ≫ dA)).1
    letI := (pullbackFunctor_isSiteMorphism (p' ≫ dB)).1
    letI := (pullbackFunctor_isSiteMorphism (pPa ≫ dA)).1
    letI := (pullbackFunctor_isSiteMorphism (dB ≫ q)).1
    letI := (pullbackFunctor_isSiteMorphism (dC ≫ q')).1
    letI := (pullbackFunctor_isSiteMorphism (dC ≫ qPa)).1
    let FdA := (R dA).geometric.R
    let FdB := (R dB).geometric.R
    let FdC := (R dC).geometric.R
    let Fp := (R p).geometric.R
    let Fp' := (R p').geometric.R
    let Fq := (R q).geometric.R
    let Fq' := (R q').geometric.R
    let SP := eqToIso (congrArg (fun m => (R m).geometric.R) hp) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso p p') (Type (u + 1)) (topology A) (topology B) (topology D)).symm
    let SQ := eqToIso (congrArg (fun m => (R m).geometric.R) hq) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso q q') (Type (u + 1)) (topology S) (topology T) (topology U)).symm
    let EP := Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso dA p) (Type (u + 1)) (topology S) (topology A) (topology B) ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) wP) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso q dB) (Type (u + 1)) (topology S) (topology T) (topology B)).symm
    let EP' := Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso dB p') (Type (u + 1)) (topology T) (topology B) (topology D) ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) wP') ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso q' dC) (Type (u + 1)) (topology T) (topology U) (topology D)).symm
    let EPa := Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso dA pPa) (Type (u + 1)) (topology S) (topology A) (topology D) ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) wPa) ≪≫
      (Functor.sheafPushforwardContinuousComp' (pullbackFunctorCompIso qPa dC) (Type (u + 1)) (topology S) (topology U) (topology D)).symm
    ∀ (δ : Sheaf.RingedToposMorphism.Iso ((R dA).comp (R pPa)) ((R qPa).comp (R dC)))
      (δ₁ : Sheaf.RingedToposMorphism.Iso ((R dA).comp (R p)) ((R q).comp (R dB)))
      (δ₂ : Sheaf.RingedToposMorphism.Iso ((R dB).comp (R p')) ((R q').comp (R dC)))
      (σP : Sheaf.RingedToposMorphism.Iso (R pPa) ((R p).comp (R p')))
      (σQ : Sheaf.RingedToposMorphism.Iso (R qPa) ((R q).comp (R q'))),
      δ.toGeometricIso.beta = EPa → δ₁.toGeometricIso.beta = EP → δ₂.toGeometricIso.beta = EP' →
      σP.toGeometricIso.beta = SP → σQ.toGeometricIso.beta = SQ →
      RingedToposChartCellPastes δ δ₁ δ₂ σP σQ :=
  chartCellPastes_pinned dA dB dC p p' pPa q q' qPa hp hq wP wP' wPa

end SimplicialSpaceEtaleSite

private theorem chartCellPastes_cotangentBaseChange
    {C C' Cm E E' Em : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E}
    {M' : GrothendieckTopology E'} {Mm : GrothendieckTopology Em}
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {TA : Sheaf M CommRingCat.{w}}
    {TB : Sheaf M' CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    {F : RingedToposMorphism TA RA} {F' : RingedToposMorphism TB RB}
    {Fm : RingedToposMorphism Tm Bm}
    {p : RingedToposMorphism RA RB} {q : RingedToposMorphism TA TB}
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {q₁ : RingedToposMorphism TA Tm} {q₂ : RingedToposMorphism Tm TB}
    {δ : RingedToposMorphism.Iso (F.comp p) (q.comp F')}
    {d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm)}
    {d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F')}
    {σP : RingedToposMorphism.Iso p (p₁.comp p₂)}
    {σQ : RingedToposMorphism.Iso q (q₁.comp q₂)}
    (hcell : RingedToposChartCellPastes δ d₁ d₂ σP σQ) :
    ringedToposCotangentBaseChange.{w} F F' q p δ =
      (ringedToposPastedPullbackComp p₁ p₂ p σP).inv.app (ringedToposCotangentComplex.{w} F) ≫
        (ringedToposTotalLeftPullback Bm RB p₂).map
          (ringedToposCotangentBaseChange.{w} F Fm q₁ p₁ d₁) ≫
        ringedToposCotangentBaseChange.{w} Fm F' q₂ p₂ d₂ := by
  exact ringedToposCotangentBaseChange_of_ring_paste
    (ringedToposChartCellPastes_baseRingMap hcell)

namespace RelativeDmCotangentPresentationMap

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {X S X' S' X'' S'' : StackInGroupoids.{u}}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
variable {A : RelativeDmCotangentPresentation f}
  {B : RelativeDmCotangentPresentation f'}
  {C : RelativeDmCotangentPresentation f''}
variable {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
  {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
  {e' : StackIso X'' S' (g'.vcomp f') (f''.vcomp h')}
variable (P' : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X'') (S' := S'')
    B C g' h' e')
variable (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
    A B g h e)

set_option hygiene false in
set_option quotPrecheck false in
local notation "CechShA" =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X.toSchPseudofunctor) A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source n).1.2))

set_option hygiene false in
set_option quotPrecheck false in
local notation "CechShB" =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X'.toSchPseudofunctor) B.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X') B.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X') B.source n).1.2))

set_option hygiene false in
set_option quotPrecheck false in
local notation "CechShC" =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X''.toSchPseudofunctor) C.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX''.isAlgebraicStack (𝟙 X''.toSchPseudofunctor)
        (stackIdentity_isRepresentable X'') C.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX''.isAlgebraicStack (𝟙 X''.toSchPseudofunctor)
        (stackIdentity_isRepresentable X'') C.source n).1.2))

variable [hCataA : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf CechShA))]
variable [hCataB : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf CechShB))]
variable [hCataC : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf CechShC))]

set_option profiler true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem concreteChartCellPastes :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idX'' : X''.toSchPseudofunctor ⟶ X''.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let idS'' : S''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdX'' := stackIdentity_isRepresentable X''
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let hIdS'' := stackIdentity_isRepresentable S''
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g g
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
      A.source B.source P.sourceMap P.sourceComm
    let p' := relativeCechSquareSourceMap hX'.isAlgebraicStack hX''.isAlgebraicStack
      idX' idX'' hIdX' hIdX'' g' g'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g').symm)
      B.source C.source P'.sourceMap P'.sourceComm
    let pPa := relativeCechSquareSourceMap hX.isAlgebraicStack hX''.isAlgebraicStack
      idX idX'' hIdX hIdX'' (g'.vcomp g) (g'.vcomp g)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).symm)
      A.source C.source (P'.comp P).sourceMap (P'.comp P).sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm)
      A.base B.base P.baseMap P.baseComm
    let q' := relativeCechSquareSourceMap hS' hS'' idS' idS'' hIdS' hIdS'' h' h'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h').symm)
      B.base C.base P'.baseMap P'.baseComm
    let qPa := relativeCechSquareSourceMap hS hS'' idS idS'' hIdS hIdS''
      (h'.vcomp h) (h'.vcomp h)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (h'.vcomp h)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (h'.vcomp h)).symm)
      A.base C.base (P'.comp P).baseMap (P'.comp P).baseComm
    let dA := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX hIdS hIdX f f
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
      A.base A.source A.chartMap A.chartComm
    let dB := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX' hIdS' hIdX' f' f'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
      B.base B.source B.chartMap B.chartComm
    let dC := relativeCechSquareSourceMap hS'' hX''.isAlgebraicStack idS'' idX'' hIdS'' hIdX'' f'' f''
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f'').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f'').symm)
      C.base C.source C.chartMap C.chartComm
    let dP := (P.totalSquares hX hX' hS hS').1.choose_spec.choose
    let dP' := (P'.totalSquares hX' hX'' hS' hS'').1.choose_spec.choose
    let dPa := ((P'.comp P).totalSquares hX hX'' hS hS'').1.choose_spec.choose
    let σP := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.1.choose
    let σQ := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.2.choose
    RingedToposChartCellPastes dPa dP dP' σP σQ := by
  intro idX idX' idX'' idS idS' idS'' hIdX hIdX' hIdX'' hIdS hIdS' hIdS''
    p p' pPa q q' qPa dA dB dC dP dP' dPa σP σQ
  have hp : pPa = p' ≫ p := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).1
  have hq : qPa = q' ≫ q := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.1
  have hσP := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.1.choose_spec hp
  have hσQ := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.2.choose_spec hq
  have hδP := (P.totalSquares hX hX' hS hS').1.choose_spec.choose_spec
  have hδP' := (P'.totalSquares hX' hX'' hS' hS'').1.choose_spec.choose_spec
  have hδPa := ((P'.comp P).totalSquares hX hX'' hS hS'').1.choose_spec.choose_spec
  apply SimplicialSpaceEtaleSite.chartCellPastes_pinned dA dB dC p p' pPa q q' qPa hp hq
    (P.totalSquares hX hX' hS hS').1.choose
    (P'.totalSquares hX' hX'' hS' hS'').1.choose
    ((P'.comp P).totalSquares hX hX'' hS hS'').1.choose
  · exact hδPa
  · exact hδP
  · exact hδP'
  · exact hσP
  · exact hσQ

set_option profiler true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Pasting coherence for the cotangent base change of the composite chart square: for
composable presentation maps `P` (from `A` to `B` over the square `(g, h, e)`) and `P'`
(from `B` to `C` over `(g', h', e')`), the cotangent base change built from the chart-square
comparison chosen for the composite presentation map `P'.comp P` by `totalSquares` satisfies
the composition coherence of `ringedToposCotangentDescendedMap_comp`: it is the inverse of
the pasted pullback comparison (built from the canonical source-map comparison `σP` of
`relative_dm_cotangent_square_source_map_comp`, pinned there by its direct-image
component: transport along the equality of the composite Čech source map with the
composite of the two factor maps, followed by the inverse of the canonical
nested-pullback comparison for the factors; the chart-square comparisons of `P`, `P'`
and `P'.comp P` are likewise pinned by their direct-image components in
`relative_dm_cotangent_total_square`) applied to the cotangent complex of the
first chart map, followed by the pullback along the primed Čech source comparison of the
first base change, followed by the second base change. -/
@[blueprint "relative_dm_cotangent_chart_map_comp_base_change_paste"]
theorem cotangentMap_comp_pasteBaseChange :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idX'' : X''.toSchPseudofunctor ⟶ X''.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let idS'' : S''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdX'' := stackIdentity_isRepresentable X''
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let hIdS'' := stackIdentity_isRepresentable S''
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g g
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
      A.source B.source P.sourceMap P.sourceComm
    let p' := relativeCechSquareSourceMap hX'.isAlgebraicStack hX''.isAlgebraicStack
      idX' idX'' hIdX' hIdX'' g' g'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g').symm)
      B.source C.source P'.sourceMap P'.sourceComm
    let pPa := relativeCechSquareSourceMap hX.isAlgebraicStack hX''.isAlgebraicStack
      idX idX'' hIdX hIdX'' (g'.vcomp g) (g'.vcomp g)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).symm)
      A.source C.source (P'.comp P).sourceMap (P'.comp P).sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm)
      A.base B.base P.baseMap P.baseComm
    let q' := relativeCechSquareSourceMap hS' hS'' idS' idS'' hIdS' hIdS'' h' h'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h').symm)
      B.base C.base P'.baseMap P'.baseComm
    let qPa := relativeCechSquareSourceMap hS hS'' idS idS'' hIdS hIdS''
      (h'.vcomp h) (h'.vcomp h)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (h'.vcomp h)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (h'.vcomp h)).symm)
      A.base C.base (P'.comp P).baseMap (P'.comp P).baseComm
    let dA := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX hIdS hIdX f f
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
      A.base A.source A.chartMap A.chartComm
    let dB := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX' hIdS' hIdX' f' f'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
      B.base B.source B.chartMap B.chartComm
    let dC := relativeCechSquareSourceMap hS'' hX''.isAlgebraicStack idS'' idX'' hIdS'' hIdX'' f'' f''
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f'').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f'').symm)
      C.base C.source C.chartMap C.chartComm
    let dP := (P.totalSquares hX hX' hS hS').1.choose_spec.choose
    let dP' := (P'.totalSquares hX' hX'' hS' hS'').1.choose_spec.choose
    let dPa := ((P'.comp P).totalSquares hX hX'' hS hS'').1.choose_spec.choose
    let σP := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.1.choose
    ringedToposCotangentBaseChange (Ringed dA) (Ringed dC) (Ringed qPa) (Ringed pPa) dPa =
    (ringedToposPastedPullbackComp (Ringed p) (Ringed p') (Ringed pPa) σP).inv.app
        (ringedToposCotangentComplex.{u + 1} (Ringed dA)) ≫
      (ringedToposTotalLeftPullback CechShB CechShC (Ringed p')).map
        (ringedToposCotangentBaseChange (Ringed dA) (Ringed dB) (Ringed q) (Ringed p) dP) ≫
      ringedToposCotangentBaseChange (Ringed dB) (Ringed dC) (Ringed q') (Ringed p') dP' := by
  intro idX idX' idX'' idS idS' idS'' hIdX hIdX' hIdX'' hIdS hIdS' hIdS''
    p p' pPa q q' qPa dA dB dC dP dP' dPa σP
  let σQ := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.2.choose
  have hcell : RingedToposChartCellPastes dPa dP dP' σP σQ := by
    exact concreteChartCellPastes hX hX' hX'' hS hS' hS'' P' P
  exact chartCellPastes_cotangentBaseChange hcell

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
