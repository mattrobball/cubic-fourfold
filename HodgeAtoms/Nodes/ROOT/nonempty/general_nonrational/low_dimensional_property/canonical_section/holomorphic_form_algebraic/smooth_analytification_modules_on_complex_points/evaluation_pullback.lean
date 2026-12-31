module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier_public.analytificationOfModule

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The two holomorphic structure sheaves give isomorphic underlying abelian sheaves of
modules after pullback along regular evaluation. -/
@[blueprint "complex_point_evaluation_pullback_abelian_iso"]
theorem complexPointEvaluationPullbackAbelianIso
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (F : Y.left.Modules) :
    Nonempty
      (((SheafOfModules.toSheaf _).obj ((complexPointEvaluationHom Y m).pullbackModules.obj F)) ≅
        (SheafOfModules.toSheaf _).obj (analytificationOfModule Y m F)) := by
  let X := complexPointLocallyRingedSpace Y m
  let b := complexPointEvaluationHom Y m
  let K := Opens.grothendieckTopology ↑X.toPresheafedSpace
  let R : Sheaf K RingCat :=
    (sheafCompose K (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))
  let τ : R ≅ X.ringSheaf :=
    (sheafCompose K (forget₂ CommRingCat RingCat)).mapIso
      (holomorphicStructureSheafHironakaIso (E := Fin m → ℂ) (ComplexPoint Y))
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
  have hForget : (SheafOfModules.toSheaf _).obj M ≅
      (SheafOfModules.toSheaf _).obj (push.obj M) :=
    Iso.refl _
  rw [(analytificationOfModule_eq_pullback_evaluation_inv Y m F).2]
  exact ⟨hForget ≪≫ (SheafOfModules.toSheaf _).mapIso (hChange.symm ≪≫ hComp)⟩

end HodgeAtoms
