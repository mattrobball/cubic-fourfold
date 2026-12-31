module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u


/-- Under the scheme-stack comparison, proper pushforward of rational Chow classes
along a morphism of schemes agrees with the scheme Chow pushforward. -/
@[blueprint "scheme_stack_chow_proper_pushforward"]
theorem schemeStack_chowProperPushforward
    (K : Type u) [Field K] (X Z : Over (Spec (.of K)))
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Z.left]
    [hXft : LocallyOfFiniteType X.hom] [hZft : LocallyOfFiniteType Z.hom]
    (p : X ⟶ Z) [IsProper p.left] (k : ℤ) :
    letI : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
    letI : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := hXft
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
    letI : p.left.IsOver (Spec (.of K)) := ⟨Over.w p⟩
    let XS : StackOver (Spec (.of K)) := ⟨schemeStack X.left, schemeStackMap X.hom⟩
    let ZS : StackOver (Spec (.of K)) := ⟨schemeStack Z.left, schemeStackMap Z.hom⟩
    let eX := (exists_addEquiv_chowGroup_schemeStack K X.left k).choose
    let eZ := (exists_addEquiv_chowGroup_schemeStack K Z.left k).choose
    ∀ (hX : IsDeligneMumford XS.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack XS ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack XS)
      (hZ : IsDeligneMumford ZS.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack ZS ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack ZS)
      (q : StackOver.Hom XS ZS) (_ : q.left = schemeStackMap p.left)
      (hq : IsProperMorphismDMStacks hX hZ q)
      (a : rationalChowGroup XS.X k),
      LinearMap.lTensor ℚ eZ.toAddMonoidHom.toIntLinearMap (chowProperPushforward K k hX hZ q hq a) =
        LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map K p.left).toIntLinearMap
          (LinearMap.lTensor ℚ eX.toAddMonoidHom.toIntLinearMap a) := by
  intro XS ZS eX eZ hX hZ q hqp hq a
  let : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
  let : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  let : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := hXft
  let : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
  let : p.left.IsOver (Spec (.of K)) := ⟨Over.w p⟩
  -- the rational Chow comparison, on classes of basis cycles, is the class of the basis comparison
  have hA : ∀ (Y : StackOver (Spec (.of K)))
      (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (z : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k),
      (rationalChowQuotientComparison Y hY k).exists.choose (Submodule.Quotient.mk z) =
        LinearMap.lTensor ℚ (ChowGroup.cycleClass (X := Y.X) (n := k)).toIntLinearMap
          ((rationalCycleBasisComparison Y hY k).choose z) := by
    intro Y hY z
    classical
    let qY : cyclesOfDimension Y.X k →ₗ[ℤ] ChowGroup Y.X k :=
      ChowGroup.cycleClass.toIntLinearMap
    have key : (rationalChowQuotientComparison Y hY k).exists.choose.toLinearMap ∘ₗ
          (rationalEquivalenceSubspace K Y hY k).mkQ =
        qY.baseChange ℚ ∘ₗ (rationalCycleBasisComparison Y hY k).choose.toLinearMap := by
      apply Finsupp.lhom_ext
      intro W c
      obtain ⟨U, t, ht, hts⟩ := W.1.etaleAtlas_exists
      obtain ⟨ξ, α, hξ, huni, hα, hgen⟩ :=
        (rationalCycleBasisComparison Y hY k).choose_spec W U t ht hts
      obtain ⟨ξ', α', hξ', hα', hgen'⟩ :=
        (rationalChowQuotientComparison Y hY k).exists.choose_spec.2 W U t ht hts
      have hpoint : ξ' = ξ := huni ξ' (hξ'.trans hξ.symm)
      subst ξ'
      have hcycle : α' = α := Subtype.ext (hα'.trans hα.symm)
      subst α'
      have hs : Finsupp.single W c = c • Finsupp.single W (1 : ℚ) := by simp
      rw [hs, map_smul, map_smul]
      congr 1
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply]
      rw [hgen', hgen, LinearMap.baseChange_tmul]
      rfl
    have := LinearMap.congr_fun key z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply] at this
    rw [this, LinearMap.baseChange_eq_lTensor]
  -- reduce to the class of a rational basis cycle
  obtain ⟨z, rfl⟩ : ∃ z, (rationalChowQuotientComparison XS hX k).exists.choose
      (Submodule.Quotient.mk z) = a := by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (rationalEquivalenceSubspace K XS hX k)
      ((rationalChowQuotientComparison XS hX k).exists.choose.symm a)
    exact ⟨y, by rw [← Submodule.mkQ_apply, hy, LinearEquiv.apply_symm_apply]⟩
  have hL : chowProperPushforward K k hX hZ q hq
      ((rationalChowQuotientComparison XS hX k).exists.choose (Submodule.Quotient.mk z)) =
      (rationalChowQuotientComparison ZS hZ k).exists.choose
        (Submodule.Quotient.mk (cyclePushforward hX hZ q hq k z)) := by
    simp only [chowProperPushforward, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Submodule.mapQ_apply]
  rw [hL, hA ZS hZ, hA XS hX]
  have child := schemeStack_cyclePushforward_tensor K X Z p k hX hZ q hqp hq z
  -- the scheme-stack Chow comparisons on classes of cycles
  have hZq : eZ.toAddMonoidHom.toIntLinearMap ∘ₗ
        (ChowGroup.cycleClass (X := ZS.X) (n := k)).toIntLinearMap =
      (TauCeti.AlgebraicGeometry.Chow.cycleClass (X := Z.left) (k := k)).toIntLinearMap ∘ₗ
        (exists_addEquiv_cyclesOfDimension_schemeStack Z.left k).choose.toAddMonoidHom.toIntLinearMap := by
    refine LinearMap.ext fun α => ?_
    exact (exists_addEquiv_chowGroup_schemeStack K Z.left k).choose_spec α _
      ((exists_addEquiv_cyclesOfDimension_schemeStack Z.left k).choose_spec α)
  have hXq : (HodgeAtoms.Chow.ChowGroup.map K p.left).toIntLinearMap ∘ₗ
        eX.toAddMonoidHom.toIntLinearMap ∘ₗ
        (ChowGroup.cycleClass (X := XS.X) (n := k)).toIntLinearMap =
      (TauCeti.AlgebraicGeometry.Chow.cycleClass (X := Z.left) (k := k)).toIntLinearMap ∘ₗ
        (TauCeti.AlgebraicGeometry.Chow.cyclesMap K p.left).toIntLinearMap ∘ₗ
        (exists_addEquiv_cyclesOfDimension_schemeStack X.left k).choose.toAddMonoidHom.toIntLinearMap := by
    refine LinearMap.ext fun α => ?_
    have h := (exists_addEquiv_chowGroup_schemeStack K X.left k).choose_spec α _
      ((exists_addEquiv_cyclesOfDimension_schemeStack X.left k).choose_spec α)
    change HodgeAtoms.Chow.ChowGroup.map K p.left (eX (ChowGroup.cycleClass α)) = _
    rw [h, HodgeAtoms.Chow.ChowGroup.map_cycleClass]
    rfl
  have hL2 := congrArg (fun f => LinearMap.lTensor ℚ f
    ((rationalCycleBasisComparison ZS hZ k).choose (cyclePushforward hX hZ q hq k z))) hZq
  have hR2 := congrArg (fun f => LinearMap.lTensor ℚ f
    ((rationalCycleBasisComparison XS hX k).choose z)) hXq
  simp only [LinearMap.lTensor_comp_apply] at hL2 hR2
  rw [hL2, hR2, child]

end HodgeAtoms.Stack
