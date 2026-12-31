module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.comparison_iso
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public noncomputable section

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

local notation:max "St" X:max => StackInGroupoids.toSchPseudofunctor X

/-- Cotangent descent along the base and then the curve agrees with descent
along the curve and then the base, using the specified comparison of pullbacks. -/
theorem forgettingCotangentDiamond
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
    (A : RelativeDmCotangentPresentation f) (R : RelativeDmCotangentPresentation r)
    (P : RelativeDmCotangentPresentation d) (L : RelativeDmCotangentPresentation l)
    (coh : whiskerRightIso α f ≪≫
        ((α_ t g f) ≪≫ whiskerLeftIso t b ≪≫ (α_ t d h).symm ≪≫
          whiskerRightIso s h ≪≫ (α_ l z h)) =
      ((α_ k π f) ≪≫ whiskerLeftIso k e ≪≫ (α_ k r q).symm ≪≫
        whiskerRightIso w q ≪≫ (α_ l a q)) ≪≫ whiskerLeftIso l β) :
    let θ := (dmDerivedPullbackCompIso g t hM hT hV).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hV α).symm ≪≫ dmDerivedPullbackCompIso π k hM hU hV
    let c := (RelativeDmCotangentDescent hM hU hB hC f r π q e A R).val
    let j := (RelativeDmCotangentDescent hM hT hB hD f d g h b A P).val
    let v := (RelativeDmCotangentDescent hU hV hC hZ r l k a w R L).val
    let cV := (RelativeDmCotangentDescent hT hV hD hZ d l t z s P L).val
    (θ.hom.app (A.cotangentObject hM hB) ≫ (dmStackDerivedPullback k hU hV).map c) ≫ v =
      (dmStackDerivedPullback t hT hV).map j ≫ cV := by
  intro θ c j v cV
  have ht := relativeDmCotangentDescent_val_transport hM hV hB hZ
    (A := A) (A' := L) α β coh
  rw [relativeDmCotangentDescent_comp hM hT hV hB hD hZ (e := b) (e' := s) A P L,
      relativeDmCotangentDescent_comp hM hU hV hB hC hZ (e := e) (e' := w) A R L] at ht
  dsimp only [θ, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  simp only [Category.assoc]
  rw [← ht, Iso.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
