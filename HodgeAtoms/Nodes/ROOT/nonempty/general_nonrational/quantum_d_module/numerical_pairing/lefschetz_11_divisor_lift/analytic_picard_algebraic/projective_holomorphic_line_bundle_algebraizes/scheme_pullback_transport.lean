module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.projective_analytification_complex_points_homeomorph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.projective_holomorphic_line_bundle_algebraizes.pushforward_preserves_invertibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_locally_ringed_space

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Transport of invertibility from modules over the complex-point structure sheaf to
modules over Oka's analytification structure sheaf, compatibly with analytification. -/
@[blueprint "scheme_pullback_transport"]
theorem schemePullbackTransport
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom)
    [IsProjective Y.hom]
    (N : SheafOfModules.{0} (complexPointLocallyRingedSpace Y d).ringSheaf)
    [TauCeti.SheafOfModules.IsInvertible N] :
    ∃ M : SheafOfModules.{0} (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.ringSheaf,
      TauCeti.SheafOfModules.IsInvertible M ∧
        ∀ (F : Y.left.Modules)
          (_ : (ComplexAnalytic.analytificationModules
            (schemeLFTOfOverComplex Y hLFT)).obj F ≅ M),
          Nonempty ((complexPointEvaluationHom Y d).pullbackModules.obj F ≅ N) := by
  obtain ⟨e, he⟩ := projectiveAnalytificationComplexPointsHomeomorph Y hLFT
  let T := schemeLFTOfOverComplex Y hLFT
  let a : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace ⟶
      Y.left.toLocallyRingedSpace := ComplexAnalytic.analytificationπLRS T
  let b := complexPointEvaluationHom Y d
  obtain ⟨i, hi, -⟩ := smoothComplexPointComparisonIso Y d hLFT e he
  have hi : i.hom ≫ b = a := hi
  let qiso : complexPointLocallyRingedSpace Y d ≅
      (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace := i.symm
  let q := qiso.hom
  have hqiso : IsIso q := qiso.isIso_hom
  have hqa : q ≫ a = b := by
    calc q ≫ a = q ≫ (i.hom ≫ b) := congrArg (q ≫ ·) hi.symm
      _ = b := i.inv_hom_id_assoc b
  have hφ : ∀ V : Opens ↑(ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.toPresheafedSpace,
      Function.Bijective (ConcreteCategory.hom (q.toRingSheafHom.hom.app (op V))) := by
    intro V
    haveI hqiso' : IsIso q := hqiso
    let q' : (complexPointLocallyRingedSpace Y d).toPresheafedSpace ⟶
        (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.toPresheafedSpace :=
      (LocallyRingedSpace.forgetToSheafedSpace ⋙
        SheafedSpace.forgetToPresheafedSpace).map q
    haveI : IsIso q' := inferInstance
    haveI : IsIso q.c := PresheafedSpace.c_isIso_of_iso q'
    have happ : IsIso (q.c.app (op V)) := inferInstance
    haveI : IsIso ((forget₂ CommRingCat.{0} RingCat.{0}).map (q.c.app (op V))) :=
      inferInstance
    have hcomp : q.toRingSheafHom.hom.app (op V) =
        (forget₂ CommRingCat.{0} RingCat.{0}).map (q.c.app (op V)) := rfl
    rw [hcomp]
    exact ConcreteCategory.bijective_of_isIso _
  have hlift : ∀ {ι : Type} (U : ι → Opens ↑(complexPointLocallyRingedSpace Y d).toPresheafedSpace),
      (Opens.grothendieckTopology _).CoversTop U →
      ∃ V : ι → Opens ↑(ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.toPresheafedSpace,
        (Opens.grothendieckTopology _).CoversTop V ∧
          ∀ i, (Opens.map q.base).obj (V i) ≤ U i := by
    intro ι U hU
    have hUcover : TopologicalSpace.IsOpenCover U :=
      (Opens.coversTop_iff _ U).mp hU
    have hU' : ∀ x : ↑(complexPointLocallyRingedSpace Y d).toPresheafedSpace,
        ∃ i, x ∈ U i := by
      intro x
      have hx : x ∈ iSup U := by
        rw [hUcover]
        exact Opens.mem_top x
      exact Opens.mem_iSup.mp hx
    refine ⟨fun i => (Opens.map qiso.inv.base).obj (U i), ?_, ?_⟩
    · rw [Opens.coversTop_iff]
      show TopologicalSpace.IsOpenCover _
      unfold TopologicalSpace.IsOpenCover
      apply eq_top_iff.mpr
      intro x _
      rw [Opens.mem_iSup]
      obtain ⟨i, hi⟩ := hU' (qiso.inv.base x)
      exact ⟨i, (Opens.mem_map).mpr hi⟩
    · intro i x hx
      rw [Opens.mem_map, Opens.mem_map] at hx
      have hpt : qiso.inv.base (qiso.hom.base x) = x := by simp
      rw [hpt] at hx
      exact hx
  have hMinv : TauCeti.SheafOfModules.IsInvertible
      ((SheafOfModules.pushforward q.toRingSheafHom).obj N) :=
    pushforward_preserves_invertibility (Opens.map q.base) q.toRingSheafHom hφ N hlift
  refine ⟨(SheafOfModules.pushforward q.toRingSheafHom).obj N, hMinv, ?_⟩
  intro F eF
  have idPull (X : LocallyRingedSpace.{0}) :
      (𝟙 X : X ⟶ X).pullbackModules ≅ 𝟭 _ :=
    SheafOfModules.pullbackId X.ringSheaf
  let eqv0 := CategoryTheory.Equivalence.mk i.hom.pullbackModules i.inv.pullbackModules
    (LocallyRingedSpace.Hom.pullbackModulesComp i.inv i.hom ≪≫
      LocallyRingedSpace.Hom.pullbackModulesCongr i.inv_hom_id ≪≫ idPull _).symm
    (LocallyRingedSpace.Hom.pullbackModulesComp i.hom i.inv ≪≫
      LocallyRingedSpace.Hom.pullbackModulesCongr i.hom_inv_id ≪≫ idPull _)
  let eqv := eqv0.symm
  have h1 : b.pullbackModules.obj F ≅
      q.pullbackModules.obj (a.pullbackModules.obj F) :=
    (LocallyRingedSpace.Hom.pullbackModulesCongr hqa.symm ≪≫
      (LocallyRingedSpace.Hom.pullbackModulesComp q a).symm).app F
  have h2 : q.pullbackModules.obj (a.pullbackModules.obj F) ≅
      q.pullbackModules.obj ((SheafOfModules.pushforward q.toRingSheafHom).obj N) :=
    q.pullbackModules.mapIso eF
  have h3 : q.pullbackModules.obj ((SheafOfModules.pushforward q.toRingSheafHom).obj N) ≅
      q.pullbackModules.obj (i.hom.pullbackModules.obj N) :=
    q.pullbackModules.mapIso ((q.pullbackModulesAdj.rightAdjointUniq eqv.toAdjunction).app N)
  have h4 : q.pullbackModules.obj (i.hom.pullbackModules.obj N) ≅ N :=
    eqv.counitIso.app N
  exact ⟨h1 ≪≫ h2 ≪≫ h3 ≪≫ h4⟩

end HodgeAtoms
