module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.evaluation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import TauCeti.Algebra.Homology.Bifunctor.Basic


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat
import StacksFrontier.Homology.TensorComplex.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.dualTruncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.strictBounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.singleDualPairing

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Limits (IsZero)
open TauCeti.SheafOfModules (ringCatSheaf)



namespace HodgeAtoms.Stack

universe u w


theorem bijective_postcomp_of_pairing {B : Type*} [Category* B] [MonoidalCategory B] [MonoidalClosed B]
    {P K D Y I T : B} (p : K ≅ P) (e : D ⟶ (ihom P).obj T)
    {S : Type*} (f : S → (Y ⟶ D)) (hf : Function.Bijective f)
    (g : S → (K ⊗ Y ⟶ I)) (hg : Function.Bijective g) (j : T ≅ I)
    (h : ∀ s, (p.hom ⊗ₘ f s) ≫ uncurry e = g s ≫ j.inv) :
    Function.Bijective (fun a : Y ⟶ D => a ≫ e) := by
  let E := ((ihom.adjunction P).homEquiv Y T).symm.trans
    ((asIso (p.hom ▷ Y)).symm.homCongr j)
  have he (s : S) : E (f s ≫ e) = g s := by
    change (p.hom ▷ Y) ≫ uncurry (f s ≫ e) ≫ j.hom = _
    rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc, ← tensorHom_def,
      h, Category.assoc, j.inv_hom_id, Category.comp_id]
  have hh : (fun a : Y ⟶ D => a ≫ e) =
      E.symm ∘ g ∘ (Equiv.ofBijective f hf).symm := by
    funext a
    obtain ⟨s, rfl⟩ := hf.2 a
    let a' := Equiv.ofBijective f hf
    change f s ≫ e = E.symm (g (a'.symm (a' s)))
    rw [Equiv.symm_apply_apply, ← he, Equiv.symm_apply_apply]
  rw [hh]
  exact E.symm.bijective.comp (hg.comp (Equiv.ofBijective f hf).symm.bijective)

/-- For a module in degree n the signed evaluation computes the derived dual
through degree -n. -/
theorem isIso_truncLE_singleDualEvaluation
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (n : ℤ) (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) [P.IsStrictlyLE n] [P.IsStrictlyGE n] :
    letI := derived_monoidal_structure R
    letI := (derivedSheafMonoidalClosed R).some
    let Q := DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))
    ∀ (e : Q.obj ((sheafCochainDual R).obj (op P)) ⟶ (ihom (Q.obj P)).obj (𝟙_ _)),
    isDerivedCochainDualEvaluation R P e →
    IsIso ((DerivedCategory.TStructure.t.truncLE (-n)).map e) := by
  intro Q e he
  let := derived_monoidal_structure R
  let := (derivedSheafMonoidalClosed R).some
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  let D := (sheafCochainDual R).obj (op P)
  let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
  have : CochainComplex.IsStrictlyGE I 0 := by
    apply (CochainComplex.isStrictlyGE_iff _ _).2
    exact fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ A) i (by omega)
  have : D.IsStrictlyGE (-n) := by
    apply (CochainComplex.isStrictlyGE_iff _ _).2
    intro i hi
    let a : D.X i ≅ (ihom (P.X (-i))).obj (𝟙_ A) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
    apply IsZero.of_iso _ a
    rw [IsZero.iff_id_eq_zero]
    apply uncurry_injective
    exact ((tensorRight _).map_isZero (P.isZero_of_isStrictlyLE n (-i) (by omega))).eq_of_src _ _
  obtain ⟨K,p,hK,fK,-,hp⟩ := boundedAboveFlatResolution R P n
    (fun i hi => P.isZero_of_isStrictlyLE n i hi)
  have : K.IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff _ _).2 hK
  apply isIso_truncLE_of_postcomp
  intro Z hZ
  let W := Q.objPreimage Z
  let iW := Q.objObjPreimageIso Z
  have : W.IsLE (-n) := (DerivedCategory.isLE_Q_obj_iff W (-n)).1
    (DerivedCategory.TStructure.t.isLE_of_iso iW.symm (-n))
  obtain ⟨Y,y,hY,fY,-,hy⟩ := boundedAboveFlatResolution R (W.truncLE (-n)) (-n)
    (fun i hi => (W.truncLE (-n)).isZero_of_isStrictlyLE (-n) i hi)
  have : Y.IsStrictlyLE (-n) := (CochainComplex.isStrictlyLE_iff _ _).2 hY
  let iY : Q.obj Y ≅ Z := asIso (Q.map y) ≪≫ asIso (Q.map (W.ιTruncLE (-n))) ≪≫ iW
  suffices h : Function.Bijective (fun a : Q.obj Y ⟶ Q.obj D => a ≫ e) by
    have hh := ((iY.homCongr (Iso.refl _)).bijective.comp h).comp
      (iY.symm.homCongr (Iso.refl _)).bijective
    simpa [Function.comp_def, Iso.homCongr] using hh
  have : CochainComplex.IsStrictlyLE (HomologicalComplex.tensorObj K Y) 0 :=
    by simpa only [add_neg_cancel] using Stacks.TotalTensorComplex.tensor_isStrictlyLE K Y n (-n)
  obtain ⟨ev, hev⟩ := boundedCochainDual_evaluationMap R P
  have hv := fun i => (hev i).trans (congrArg (fun t => ((-1 : ℤ) ^ i.natAbs) • t)
      (ihom_ev_eqToHom (congrArg P.X (Int.neg_neg i)) _).symm)
  have hk := And.intro (FlatKResolution.bounded_above_flat R K n hK fK) fK
  have hy' := And.intro (FlatKResolution.bounded_above_flat R Y (-n) hY fY) fY
  let m := ringedSiteDerivedFlatTensorIso R K Y hk hy'
  have hg := (m.symm.homCongr (Iso.refl _)).bijective.comp
    ((bijective_Q_map_of_strict_bounds (HomologicalComplex.tensorObj K Y) I 0).comp
      (bijective_singleDualPairing R n P K Y p ev hv))
  apply bijective_postcomp_of_pairing (asIso (Q.map p)) e _ (bijective_Q_map_of_strict_bounds Y D (-n)) _ hg
    ((DerivedCategory.quotientCompQhIso A).app I)
  intro f
  simp only [Function.comp_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id, Category.assoc]
  exact isDerivedCochainDualEvaluation_pairing R P e he K Y hk hy' p f ev hv

end HodgeAtoms.Stack
