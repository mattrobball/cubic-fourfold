module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.projective_holomorphic_line_bundle_algebraizes.pushforward_preserves_invertibility

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Transport of invertibility from TauCeti holomorphic modules on the complex points to
modules over the Hironaka structure sheaf, compatibly with analytification. -/
@[blueprint "evaluation_pullback_transport"]
theorem evaluationPullbackTransport
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (S : SheafOfModules.{0}
      ((sheafCompose
        (Opens.grothendieckTopology
          ↑(complexPointLocallyRingedSpace Y d).toPresheafedSpace)
        (forget₂ CommRingCat RingCat)).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    [TauCeti.SheafOfModules.IsInvertible S] :
    ∃ N : SheafOfModules.{0} (complexPointLocallyRingedSpace Y d).ringSheaf,
      TauCeti.SheafOfModules.IsInvertible N ∧
        ∀ (F : Y.left.Modules)
          (_ : (complexPointEvaluationHom Y d).pullbackModules.obj F ≅ N),
          Nonempty (analytificationOfModule Y d F ≅ S) := by
  let X := complexPointLocallyRingedSpace Y d
  let b := complexPointEvaluationHom Y d
  let K := Opens.grothendieckTopology ↑X.toPresheafedSpace
  let R : Sheaf K RingCat :=
    (sheafCompose K (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
  let τ : R ≅ X.ringSheaf :=
    (sheafCompose K (forget₂ CommRingCat RingCat)).mapIso
      (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint Y))
  let push := SheafOfModules.pushforward.{0} (F := 𝟭 _) (S := R) (R := X.ringSheaf) τ.hom
  let pushInv := SheafOfModules.pushforward.{0} (F := 𝟭 _) (S := X.ringSheaf) (R := R) τ.inv
  have hAdj : push ⊣ pushInv := by
    refine SheafOfModules.pushforwardPushforwardAdj (S := R) (R := X.ringSheaf)
      Adjunction.id τ.hom τ.inv ?_ ?_
    · change 𝟙 _ = τ.inv.hom ≫ τ.hom.hom
      exact congrArg (fun f : X.ringSheaf ⟶ X.ringSheaf => f.hom) τ.inv_hom_id.symm
    · rw [Adjunction.id_unit, NatTrans.op_id]
      calc
        _ = τ.hom.hom ≫ τ.inv.hom ≫ 𝟙 R.obj :=
          congrArg (fun t : R.obj ⟶ R.obj => τ.hom.hom ≫ τ.inv.hom ≫ t)
            (Functor.whiskerRight_id' (G := (𝟭 (Opens ↑X.toPresheafedSpace)).op) R.obj)
        _ = 𝟙 R.obj := by
          rw [Category.comp_id]
          exact congrArg (fun f : R ⟶ R => f.hom) τ.hom_inv_id
  have hφ : ∀ V : Opens ↑X.toPresheafedSpace,
      Function.Bijective (ConcreteCategory.hom (τ.inv.hom.app (op V))) :=
    fun V => (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have hlift : ∀ {ι : Type} (U : ι → Opens ↑X.toPresheafedSpace),
      (Opens.grothendieckTopology ↑X.toPresheafedSpace).CoversTop U →
        ∃ V : ι → Opens ↑X.toPresheafedSpace,
          (Opens.grothendieckTopology ↑X.toPresheafedSpace).CoversTop V ∧
            ∀ i, (𝟭 (Opens ↑X.toPresheafedSpace)).obj (V i) ≤ U i :=
    fun U hU => ⟨U, hU, fun _ => le_rfl⟩
  have hNinv : TauCeti.SheafOfModules.IsInvertible (pushInv.obj S) := by
    show TauCeti.SheafOfModules.IsInvertible
      ((SheafOfModules.pushforward.{0} (F := 𝟭 _) (S := X.ringSheaf) (R := R) τ.inv).obj S)
    exact pushforward_preserves_invertibility (S := X.ringSheaf) (R := R)
      (𝟭 (Opens ↑X.toPresheafedSpace)) τ.inv hφ S hlift
  letI : (CategoryTheory.Equivalence.refl :
      (Opens ↑X.toPresheafedSpace) ≌ (Opens ↑X.toPresheafedSpace)).functor.IsContinuous K K :=
    inferInstanceAs ((𝟭 (Opens ↑X.toPresheafedSpace)).IsContinuous K K)
  letI : (CategoryTheory.Equivalence.refl :
      (Opens ↑X.toPresheafedSpace) ≌ (Opens ↑X.toPresheafedSpace)).inverse.IsContinuous K K :=
    inferInstanceAs ((𝟭 (Opens ↑X.toPresheafedSpace)).IsContinuous K K)
  have hH1 : Functor.whiskerRight
        (NatTrans.op (CategoryTheory.Equivalence.refl :
          (Opens ↑X.toPresheafedSpace) ≌ (Opens ↑X.toPresheafedSpace)).counit)
        X.ringSheaf.obj
      = τ.inv.hom ≫ (CategoryTheory.Equivalence.refl :
          (Opens ↑X.toPresheafedSpace) ≌ (Opens ↑X.toPresheafedSpace)).inverse.op.whiskerLeft
          τ.hom.hom := by
    have h1 : Functor.whiskerRight
        (NatTrans.op (CategoryTheory.Equivalence.refl :
          (Opens ↑X.toPresheafedSpace) ≌ (Opens ↑X.toPresheafedSpace)).counit)
        X.ringSheaf.obj = 𝟙 X.ringSheaf.obj :=
      Functor.whiskerRight_id' _
    rw [h1]
    apply NatTrans.ext
    funext U
    exact congrArg (fun f : X.ringSheaf ⟶ X.ringSheaf => f.hom.app U) τ.inv_hom_id.symm
  have hH2 : τ.hom.hom ≫ ((CategoryTheory.Equivalence.refl :
        (Opens ↑X.toPresheafedSpace) ≌ (Opens ↑X.toPresheafedSpace)).functor.op.whiskerLeft
        τ.inv.hom ≫ Functor.whiskerRight
        (NatTrans.op (CategoryTheory.Equivalence.refl :
          (Opens ↑X.toPresheafedSpace) ≌ (Opens ↑X.toPresheafedSpace)).unit) R.obj)
      = 𝟙 R.obj := by
    have h2 : Functor.whiskerRight
        (NatTrans.op (CategoryTheory.Equivalence.refl :
          (Opens ↑X.toPresheafedSpace) ≌ (Opens ↑X.toPresheafedSpace)).unit)
        R.obj = 𝟙 R.obj :=
      Functor.whiskerRight_id' _
    rw [h2]
    apply NatTrans.ext
    funext U
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.comp_id]
    exact congrArg (fun f : R ⟶ R => f.hom.app U) τ.hom_inv_id
  let eqv := SheafOfModules.pushforwardPushforwardEquivalence (J := K) (K := K)
    (S := R) (R := X.ringSheaf)
    (CategoryTheory.Equivalence.refl :
      (Opens ↑X.toPresheafedSpace) ≌ (Opens ↑X.toPresheafedSpace)) τ.hom τ.inv hH1 hH2
  refine ⟨pushInv.obj S, hNinv, ?_⟩
  intro F h
  let : pushInv.IsRightAdjoint := hAdj.isRightAdjoint
  let : (PresheafOfModules.pushforward.{0} b.toRingSheafHom.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{0} b.toRingSheafHom).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  have hComp := (SheafOfModules.pullbackComp.{0} (G := 𝟭 _) (K' := K) (R' := R)
    b.toRingSheafHom τ.inv).app F
  let M := b.pullbackModules.obj F
  have hChange := (Adjunction.leftAdjointUniq
    (SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _)
      (S := X.ringSheaf) (R := R) τ.inv) hAdj).app M
  rw [(analytificationOfModule_eq_pullback_evaluation_inv Y d F).2]
  exact ⟨(hChange.symm ≪≫ hComp).symm ≪≫ push.mapIso h ≪≫ eqv.counitIso.app S⟩

end HodgeAtoms
