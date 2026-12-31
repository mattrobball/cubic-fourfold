module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightProjectorSplitting
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.weight_sum

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

set_option quotPrecheck false in
local notation "Dsm" X:max => DerivedCategory (DifferentialStackModules X)

/-- For the trivial action of a rank-one split torus, the moving summand of a complex is a retract of
the complex, and the corresponding projector is the complement of the weight-zero projector. -/
theorem exists_movingRetraction {S : Scheme.{u}}
    {F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)}
    {hF : IsDeligneMumford (StackOver.ofSlice F.val F.property.1 F.property.2).X}
    {K : Dsm (StackOver.ofSlice F.val F.property.1 F.property.2).X}
    {δ : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin 1))).X hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin 1))) F) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin 1)))
        ⟨(StackOver.ofSlice F.val F.property.1 F.property.2).X,
         (StackOver.ofSlice F.val F.property.1 F.property.2).toBase⟩ hF)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin 1))).X
        ⟨(StackOver.ofSlice F.val F.property.1 F.property.2).X,
         (StackOver.ofSlice F.val F.property.1 F.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin 1)))
        ⟨(StackOver.ofSlice F.val F.property.1 F.property.2).X,
         (StackOver.ofSlice F.val F.property.1 F.property.2).toBase⟩ hF)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin 1))).X)
        (StackOver.ofSlice F.val F.property.1 F.property.2).toBase))}
    (W : SplitTorusWeightSummandsObjData 1 F hF K δ) :
    ∃ ρ : K ⟶ W.movingCoproduct.cocone.pt, W.movingIncl ≫ ρ = 𝟙 _ ∧
      ρ ≫ W.movingIncl = 𝟙 K - derivedWeightProjector 1 F hF K δ 1 := by
  classical
  have hb := splitTorusWeightSummands_biprod_desc_isIso W
  let b := biprod.desc (W.split 1).i W.movingIncl
  have hr : (W.split 1).r = derivedWeightProjector 1 F hF K δ 1 ≫ (W.split 1).r := by
    rw [← W.split_r_i, Category.assoc, (W.split 1).retract, Category.comp_id]
  have hmr : W.movingIncl ≫ (W.split 1).r = 0 := by
    apply W.movingCoproduct.isColimit.hom_ext
    rintro ⟨χ⟩
    have hi : (W.split χ.down.1).i =
        (W.split χ.down.1).i ≫ derivedWeightProjector 1 F hF K δ χ.down.1 := by
      rw [← W.split_r_i, (W.split χ.down.1).retract_assoc]
    have h0 : derivedWeightProjector 1 F hF K δ χ.down.1 ≫ derivedWeightProjector 1 F hF K δ 1 =
        0 := (derivedWeightProjector_comp 1 F hF δ χ.down.1 1).trans
          (ite_eq_right (fun h => χ.down.2 h.symm))
    rw [comp_zero, ← Category.assoc, W.movingι_incl χ, hi, hr, Category.assoc, reassoc_of% h0,
      zero_comp, comp_zero]
  have hbr : b ≫ (W.split 1).r = biprod.fst := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, (W.split 1).retract, biprod.inl_fst]
    · rw [biprod.inr_desc_assoc, hmr, biprod.inr_fst]
  have hinr : biprod.inr ≫ b = W.movingIncl := biprod.inr_desc _ _
  refine ⟨inv b ≫ biprod.snd, ?_, ?_⟩
  · rw [← hinr, Category.assoc, IsIso.hom_inv_id_assoc, biprod.inr_snd]
  · rw [← cancel_epi b, Category.assoc, IsIso.hom_inv_id_assoc, Preadditive.comp_sub,
      Category.comp_id, ← W.split_r_i, reassoc_of% hbr]
    apply biprod.hom_ext'
    · rw [biprod.inl_snd_assoc, zero_comp, Preadditive.comp_sub, biprod.inl_fst_assoc,
        biprod.inl_desc, sub_self]
    · rw [biprod.inr_snd_assoc, Preadditive.comp_sub, biprod.inr_fst_assoc, zero_comp,
        biprod.inr_desc, sub_zero]

end HodgeAtoms
