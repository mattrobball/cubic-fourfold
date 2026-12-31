module
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_retract

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- On an ordering cover, transport the fixed resolution and its separating point
operator across an identification with the pullback of the ambient complex. -/
theorem bigJFixed_pull_point_retract {S : Scheme.{0}} (Q : FppfSliceStack S)
    (hM : IsDeligneMumford (OnBase Q).X) (K : D[(OnBase Q).X]) :
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let hG := groupSchemeActionProduct_isDeligneMumford G (OnBase Q) hM
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase Q) hM
    ∀ (e : EquivariantActionGroupoidDescent S G.X hM (trivialDmStackGroupAction G Q)
        K hG (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _))
      (W : SplitTorusWeightSummandsObjData 1 Q hM K e)
      {N : D[(OnBase Q).X]} (_β : N ≅ W.summand 1)
      (t : Over.mk (𝟙 S) ⟶ G.X)
      (σ : StackInGroupoids.Hom (OnBase Q).X (groupSchemeActionProduct G.X (OnBase Q)).X)
      (c : trivialActionDescentPullback 1 Q hM ⋙ dmStackDerivedPullback σ hG hM ≅ 𝟭 D[(OnBase Q).X]),
    σ.vcomp (TauCeti.Stack.twoFiberProduct.fst (schemeOverStack G.X).toBase (OnBase Q).toBase) =
        (OnBase Q).toBase.vcomp (schemeStackMap t.left) →
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1)) →
    ∀ {U : StackInGroupoids.{0}} (hU : IsDeligneMumford U) (q : StackInGroupoids.Hom U (OnBase Q).X),
    let L := dmStackDerivedPullback q hM hU
    ∀ {V : D[U]} (cmp : V ≅ L.obj K),
    let d := cmp.hom ≫ L.map (bigJFixed_pointAction Q hM K e σ c - 𝟙 _) ≫ cmp.inv
    ∃ P : Retract (L.obj N) V,
      P.r ≫ P.i = cmp.hom ≫ L.map (derivedWeightProjector 1 Q hM K e 1) ≫ cmp.inv ∧
      P.i ≫ d = 0 ∧ d ≫ P.r = 0 ∧ IsIso (d + P.r ≫ P.i) := by
  intro G hG hGG e W N β t σ c fst ht U hU q L V cmp d
  have : L.Additive := dmStackDerivedPullback_additive q hM hU
  obtain ⟨hi,hr,hu⟩ := bigJFixed_point_inverse Q hM K e σ c
    (fun χ ne => bigJFixed_point_unit (OnBase Q) hM hG t σ fst _ χ (ht χ ne))
  let E := derivedWeightProjector 1 Q hM K e 1
  let b := bigJFixed_pointAction Q hM K e σ c - 𝟙 _
  let R := β.retract.trans (W.split 1)
  let P := (R.map L).trans cmp.symm.retract
  have hp : P.r ≫ P.i = cmp.hom ≫ L.map E ≫ cmp.inv := by
    change (cmp.hom ≫ L.map ((W.split 1).r ≫ β.inv)) ≫
      (L.map (β.hom ≫ (W.split 1).i) ≫ cmp.inv) = _
    rw [Category.assoc, ← Category.assoc (L.map _), ← L.map_comp,
      Category.assoc, Iso.inv_hom_id_assoc, W.split_r_i]
  refine ⟨P,hp,?_,?_,?_⟩
  · have hz : (P.r ≫ P.i) ≫ d = 0 := by
      rw [hp]
      change (_ ≫ _ ≫ _) ≫ cmp.hom ≫ L.map b ≫ cmp.inv = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (L.map E),
        ← L.map_comp, show E ≫ b = 0 from hi, L.map_zero, Limits.zero_comp, Limits.comp_zero]
    simpa only [← Category.assoc, P.retract, Category.id_comp, Limits.comp_zero] using congrArg (P.i ≫ ·) hz
  · have hz : d ≫ P.r ≫ P.i = 0 := by
      rw [hp]
      change (cmp.hom ≫ L.map b ≫ cmp.inv) ≫ _ = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (L.map b),
        ← L.map_comp, show b ≫ E = 0 from hr, L.map_zero, Limits.zero_comp, Limits.comp_zero]
    simpa only [Category.assoc, P.retract, Category.comp_id, Limits.zero_comp] using congrArg (· ≫ P.r) hz
  · rw [hp]
    change IsIso ((cmp.hom ≫ L.map b ≫ cmp.inv) + (cmp.hom ≫ L.map E ≫ cmp.inv))
    rw [← Preadditive.comp_add, ← Preadditive.add_comp, ← L.map_add]
    have : IsIso (b + E) := hu
    infer_instance
end HodgeAtoms.Stack
