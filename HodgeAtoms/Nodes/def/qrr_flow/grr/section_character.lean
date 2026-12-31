module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_push
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.eval_character.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.scheme_power_dup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».qrr_flow.symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
set_option backward.isDefEq.respectTransparency false

/-- A composite pulls back a Cartesian bundle to the iterated pullback on the étale site. -/
theorem qrrFlowGRRBundleComp {A B C : StackInGroupoids.{0}}
    (ha : IsDeligneMumford A) (hb : IsDeligneMumford B) (hc : IsDeligneMumford C)
    (f : StackInGroupoids.Hom A B) (g : StackInGroupoids.Hom B C)
    (h : StackInGroupoids.Hom A C) (e : f.vcomp g = h) (E : StackFiniteLocallyFreeModule C) :
    Nonempty (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g E)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback h E)) := by
  obtain ⟨i⟩ := stackFiniteLocallyFree_toEtale_pullback_iso f hb ha
    (stackFiniteLocallyFree_pullback g E)
  obtain ⟨j⟩ := nonempty_iso_pullback_toEtale_of_twoIso ha hb hc f g h (eqToIso e) E _
    (stackFiniteLocallyFree_toEtale_pullback_iso g hc hb E)
  exact ⟨i.symm ≪≫ j⟩

variable (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (stable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection F n β stable i)

/-- The extra evaluation bundle restricts on the collision section to the old evaluation bundle. -/
theorem qrrFlowGRRSectionBundle (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) :
    let p := schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => F.over.hom) i)
    let p' := schemeStackMap (Limits.WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)
    let ev := evaluationProductMorphism F n β
    let ev' := evaluationProductMorphism F (n+1) β
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback s.hom.left
      (stackFiniteLocallyFree_pullback ev'.left (stackFiniteLocallyFree_pullback p' E))) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left
        (stackFiniteLocallyFree_pullback p E))) := by
  intro p p' ev ev'
  obtain ⟨dup,hd,he⟩ := forgettingMarkedSection_evaluationProduct F n β stable i s
  have h : s.hom.left.vcomp ev'.left = ev.left.vcomp dup.left :=
    congrArg (fun u => u.left) he
  have hd' : dup.left.vcomp p' = p := by
    unfold p'
    rw [hd, ← schemeStackMap_comp_eq]
    have hp := congrArg (fun u : schemePower F.over n ⟶ F.over => u.left)
      (schemePowerDup_proj_zero F.over n i)
    exact congrArg schemeStackMap hp
  have hm := (stableMapDMRealization_dm F n β).1
  have hn := (stableMapDMRealization_dm F (n+1) β).1
  have ht := schemeStack_isDeligneMumford (schemePower F.over n).left
  have ht' := schemeStack_isDeligneMumford (schemePower F.over (n+1)).left
  let G := stackFiniteLocallyFree_pullback p' E
  obtain ⟨a⟩ := qrrFlowGRRBundleComp hm hn ht' s.hom.left ev'.left _ h G
  obtain ⟨b⟩ := qrrFlowGRRBundleComp hm ht ht' ev.left dup.left _ rfl G
  obtain ⟨c⟩ := nonempty_iso_pullback_toEtale_of_twoIso ht ht'
    (schemeStack_isDeligneMumford F.scheme) dup.left p' p (eqToIso hd') E _
    (stackFiniteLocallyFree_toEtale_pullback_iso p' (schemeStack_isDeligneMumford F.scheme) ht' E)
  obtain ⟨d⟩ := stackFiniteLocallyFree_toEtale_pullback_iso dup.left ht' ht G
  obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_pullback_iso ev.left ht hm
    (stackFiniteLocallyFree_pullback dup.left G)
  obtain ⟨f⟩ := stackFiniteLocallyFree_toEtale_pullback_iso ev.left ht hm
    (stackFiniteLocallyFree_pullback p E)
  exact ⟨a ≪≫ b.symm ≪≫ e.symm ≪≫
    (SheafOfModules.restrictScalars (structureSheafComparison _).inv).mapIso
      ((CategoryTheory.Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism ev.left ht hm)).mapIso
        ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).mapIso
          (d.symm ≪≫ c))) ≪≫ f⟩

/-- Projection through a proper section depends only on the étale restriction
of the inserted bundle. -/
theorem qrrFlowGRRProjectRestriction {M N : StackOver (Spec (.of ℂ))}
    (hM : IsSeparatedDMFiniteType M) (hN : IsSeparatedDMFiniteType N)
    (σ : StackOver.Hom M N) (g : StackOver.Hom N M)
    (hs : IsProperMorphismDMStacks hM hN σ) (hp : IsProperMorphismDMStacks hN hM g)
    (ret : Nonempty (((show M.X.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor from σ.left) ≫
        (show N.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from g.left)) ≅
      (show M.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from
        (show StackOver.Hom M M from 𝟙 M.toOver).left)))
    (G : StackFiniteLocallyFreeModule M.X) (H : StackFiniteLocallyFreeModule N.X)
    (r : ℕ) (hg : ∀ x t, (G.pullback x).rank t = r) (hh : ∀ x t, (H.pullback x).rank t = r)
    (iso : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback σ.left H) ≅
      stackFiniteLocallyFree_toEtale G)) (l : ℕ) :
    let S : CH[M] →ₗ[ℚ] CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hM hN σ hs)
    let P : CH[N] →ₗ[ℚ] CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hN hM g hp)
    let T : Module.End ℚ CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter M hM).1 G r hg l m)
    let U : Module.End ℚ CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter N hN).1 H r hh l m)
    ∀ x, P (U (S x)) = T x := by
  intro S P T U x
  have h := qrrFlowGRRMarkedPush hM hN σ g hs hp ret H r hh l x
  obtain ⟨e⟩ := iso
  have he := dmStackChernCharacter_eq_of_toEtale_iso M hM
    (stackFiniteLocallyFree_pullback σ.left H) G r
    (stackFiniteLocallyFree_pullback_rank σ.left H r hh) hg e l
  refine h.trans ?_
  exact congrArg (fun (L : ∀ m : ℤ, rationalChowGroup M.X m →ₗ[ℚ]
      rationalChowGroup M.X (m - (l : ℤ))) =>
    (DirectSum.toModule ℚ ℤ CH[M] fun m => (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp (L m)) x)
      (funext he)

/-- Section push, insertion at zero and forgetting reduce to insertion at the original mark. -/
theorem qrrFlowGRRSectionCharacter (E : StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ) :
    let M := stableMapDMRealization F n β
    let N := stableMapDMRealization F (n+1) β
    let hM := stableMapDMRealization_dm F n β
    let hN := stableMapDMRealization_dm F (n+1) β
    let g := (actualStabilizationStableRange F n β stable).2.val.2.1
    ∀ (hs : IsProperMorphismDMStacks hM hN s.hom) (hp : IsProperMorphismDMStacks hN hM g),
    let S : CH[M] →ₗ[ℚ] CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hM hN s.hom hs)
    let P : CH[N] →ₗ[ℚ] CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hN hM g hp)
    let p := schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => F.over.hom) i)
    let p' := schemeStackMap (Limits.WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)
    let ev := evaluationProductMorphism F n β
    let ev' := evaluationProductMorphism F (n+1) β
    let G := stackFiniteLocallyFree_pullback ev.left (stackFiniteLocallyFree_pullback p E)
    let H := stackFiniteLocallyFree_pullback ev'.left (stackFiniteLocallyFree_pullback p' E)
    let hg := stackFiniteLocallyFree_pullback_rank ev.left _ r (stackFiniteLocallyFree_pullback_rank p E r hr)
    let hh := stackFiniteLocallyFree_pullback_rank ev'.left _ r (stackFiniteLocallyFree_pullback_rank p' E r hr)
    let T : Module.End ℚ CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter M hM).1 G r hg l m)
    let U : Module.End ℚ CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter N hN).1 H r hh l m)
    ∀ x, P (U (S x)) = T x := by
  intro M N hM hN g hs hp S P p p' ev ev' G H hg hh T U x
  exact qrrFlowGRRProjectRestriction hM hN s.hom g hs hp
    (forgettingSection_retraction_iso F n β stable i s) G H r hg hh
    (qrrFlowGRRSectionBundle F n β stable i s E) l x

end HodgeAtoms.Stack
