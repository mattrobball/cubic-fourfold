module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.comparison_iso
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h3_diamond
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.curve_differential

open AlgebraicGeometry

public noncomputable section

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

local notation:max "St" X:max => StackInGroupoids.toSchPseudofunctor X

/-- A differential normalized by the inverse curve comparison and transported
to a common base is the normalized differential for the resulting family. -/
theorem forgettingNormalizedDifferential
    {Y S : Scheme.{u}} (p : Y ⟶ S) [Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hS : IsDeligneMumford (schemeStack S))
    (bS bS' : SmoothAtlas (St (schemeStack S)))
    {M B U C T D V Z : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hT : IsDeligneMumford T) (hV : IsDeligneMumford V)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hD : IsAlgebraicStack D) (hZ : IsAlgebraicStack Z)
    {f : St M ⟶ St B} {r : St U ⟶ St C} {d : St T ⟶ St D} {l : St V ⟶ St Z}
    {π : St U ⟶ St M} {q : St C ⟶ St B} {g : St T ⟶ St M} {h : St D ⟶ St B}
    {k : St V ⟶ St U} {a : St Z ⟶ St C} {t : St V ⟶ St T} {z : St Z ⟶ St D}
    {e : π ≫ f ≅ r ≫ q} {b : g ≫ f ≅ d ≫ h}
    {w : k ≫ r ≅ l ≫ a} {s : t ≫ d ≅ l ≫ z}
    (α : k ≫ π ≅ t ≫ g) (β : a ≫ q ≅ z ≫ h)
    (A : RelativeDmCotangentPresentation f) (P : RelativeDmCotangentPresentation d)
    (hr : IsRepresentableWith (fun _ _ _ => True) r)
    (hl : IsRepresentableWith (fun _ _ _ => True) l)
    (aC : SmoothAtlas (St C)) (aZ : SmoothAtlas (St Z))
    (bC : St C ⟶ St (schemeStack S)) (bZ : St Z ⟶ St (schemeStack S))
    (F : St U ⟶ St (schemeStack Y)) (G : St V ⟶ St (schemeStack Y))
    (eF : F ≫ schemeStackMap p ≅ r ≫ bC) (eG : G ≫ schemeStackMap p ≅ l ≫ bZ)
    (top : G ≅ k ≫ F) (bottom : bZ ≅ a ≫ bC)
    (coh : whiskerRightIso α f ≪≫
        ((α_ t g f) ≪≫ whiskerLeftIso t b ≪≫ (α_ t d h).symm ≪≫
          whiskerRightIso s h ≪≫ (α_ l z h)) =
      ((α_ k π f) ≪≫ whiskerLeftIso k e ≪≫ (α_ k r q).symm ≪≫
        whiskerRightIso w q ≪≫ (α_ l a q)) ≪≫ whiskerLeftIso l β) :
    let R := RelativeDmCotangentPresentation.ofSmoothAtlas (f := r) hU hC aC
    let L := RelativeDmCotangentPresentation.ofSmoothAtlas (f := l) hV hZ aZ
    let θ := (dmDerivedPullbackCompIso g t hM hT hV).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hV α).symm ≪≫ dmDerivedPullbackCompIso π k hM hU hV
    let c := (RelativeDmCotangentDescent hM hU hB hC f r π q e A R).val
    let j := (RelativeDmCotangentDescent hM hT hB hD f d g h b A P).val
    let J := dmStackDerivedPullback k hU hV
    let c' := θ.hom.app (A.cotangentObject hM hB) ≫ J.map c
    let cV := (RelativeDmCotangentDescent hT hV hD hZ d l t z s P L).val
    let δ := (smoothTargetRelativeDifferential p hY hS bS hU hC r hr aC bC F eF).val
    let δ' := (smoothTargetRelativeDifferential p hY hS bS' hV hZ l hl aZ bZ G eG).val
    ∀ [IsIso c'] [IsIso cV], ∃ i : (Arrow.mk δ').left ≅ J.obj (Arrow.mk δ).left,
      i.hom ≫ ((J.map δ ≫ inv c') ≫ (dmStackDerivedPullback t hT hV).map j) =
        δ' ≫ inv cV := by
  intro R L θ c j J c' cV δ δ' hc hv
  obtain ⟨i, hi⟩ := smoothTargetRelativeDifferential_change_curve p hY hS bS' bS
    hV hU hZ hC l hl r hr aZ aC bZ G bC F eG eF k a w top bottom
  have hd := forgettingCotangentDiamond hM hU hT hV hB hC hD hZ
    (e := e) (b := b) (w := w) (s := s) α β A R P L coh
  let v := (RelativeDmCotangentDescent hU hV hC hZ r l k a w R L).val
  change c' ≫ v = (dmStackDerivedPullback t hT hV).map j ≫ cV at hd
  refine ⟨i, ?_⟩
  apply (cancel_mono cV).mp
  simp only [Category.assoc, ← hd, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
  exact hi

end HodgeAtoms.Stack
