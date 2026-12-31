module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.affine_quasicoherent_sections.stalk_localization
public import Hironaka.Algebra.RegularSmooth.Stalk
public import Mathlib.Basic.Complex.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace KaehlerDifferential

/-- The stalk of the actual differential sheaf is the module of differentials
of the local ring, with the structure morphism's complex algebra structure.
The comparison carries the germ of the sheaf derivation to the differential of
the germ. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.sheaf_stalk_comparison.stalk_localization_comparison"]
theorem stalk_localization_comparison
    (X : Scheme) (f : X ⟶ Spec (.of ℂ)) (x : X) :
    ∃ e : (@TopCat.Presheaf.stalk Ab _ _ _
        (show PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) from
          (Scheme.Modules.toPresheafOfModules X).obj (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ)).presheaf x)
        ≃ₗ[X.presheaf.stalk x]
          (@KaehlerDifferential ℂ (X.presheaf.stalk x) _ _ (f.stalkAlgebra x)),
      ∀ (V : X.Opens) (hx : x ∈ V) (s : Γ(X, V)),
        e (@TopCat.Presheaf.germ Ab _ _ _
          ((Scheme.Modules.toPresheafOfModules X).obj (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ)).presheaf V x hx
          ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op V) s)) =
          (@D ℂ (X.presheaf.stalk x) _ _ (f.stalkAlgebra x))
            (X.presheaf.germ V x hx s) := by
  classical
  let Ω := (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ)
  let := f.stalkAlgebra x
  let : Module (X.presheaf.stalk x) (Ω.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) Ω.val x
  let : Ω.IsQuasicoherent := kahler_differentials_quasicoherent X f
  obtain ⟨a, ha, hn⟩ := kahler_affine_comparison_natural X f
  have affine (U : X.affineOpens) (hxU : x ∈ (U : X.Opens)) :
      ∃ E : Ω.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄ℂ],
        ∀ s : Γ(X, (U : X.Opens)),
          E (Ω.presheaf.germ (U : X.Opens) x hxU
            ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op (U : X.Opens)) s)) =
          D ℂ (X.presheaf.stalk x) (X.presheaf.germ (U : X.Opens) x hxU s) := by
    let := f.hironaka_sectionsAlgebra (U : X.Opens)
    let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    let := f.isScalarTower_sectionsAlgebra_stalk (U : X.Opens) hxU
    let : Module Γ(X, (U : X.Opens)) (Ω.presheaf.stalk x) :=
      Module.compHom _ (X.presheaf.germ (U : X.Opens) x hxU).hom
    let : IsScalarTower Γ(X, (U : X.Opens)) (X.presheaf.stalk x)
        (Ω.presheaf.stalk x) := IsScalarTower.of_compHom _ _ _
    let := U.2.isLocalization_stalk ⟨x, hxU⟩
    obtain ⟨er, hp, her, g, hg, hloc, rest⟩ := stalk_localization U.2 Ω ⟨x, hxU⟩
    let := hloc
    let aU : Γ(Ω, (U : X.Opens)) ≃ₗ[Γ(X, (U : X.Opens))] Ω[Γ(X, (U : X.Opens))⁄ℂ] := by
      let e : ModuleCat.of Γ(X, (U : X.Opens)) Γ(Ω, (U : X.Opens)) ≅
          ModuleCat.of Γ(X, (U : X.Opens)) Ω[Γ(X, (U : X.Opens))⁄ℂ] := a U
      exact e.toLinearEquiv
    let k : Γ(Ω, (U : X.Opens)) →ₗ[Γ(X, (U : X.Opens))]
        Ω[X.presheaf.stalk x⁄ℂ] :=
      (KaehlerDifferential.map ℂ ℂ Γ(X, (U : X.Opens)) (X.presheaf.stalk x)).comp
        aU.toLinearMap
    have hk : IsLocalizedModule (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl k :=
      (IsLocalizedModule.comp_iff_of_bijective_right _
        aU.toLinearMap aU.bijective).mpr inferInstance
    let := hk
    let E₀ := IsLocalizedModule.linearEquiv
      (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl g k
    let E : Ω.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄ℂ] :=
      E₀.extendScalarsOfIsLocalization
        (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.stalk x)
    refine ⟨E, ?_⟩
    intro s
    change E₀ (Ω.presheaf.germ (U : X.Opens) x hxU _) = _
    have hgs (m : Γ(Ω, (U : X.Opens))) :
        g m = Ω.presheaf.germ (U : X.Opens) x hxU m := hg m
    erw [← hgs, IsLocalizedModule.linearEquiv_apply]
    change KaehlerDifferential.map ℂ ℂ Γ(X, (U : X.Opens)) (X.presheaf.stalk x)
      ((a U).hom.hom ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d s)) = _
    erw [ha U s]
    exact KaehlerDifferential.map_D ℂ ℂ Γ(X, (U : X.Opens)) (X.presheaf.stalk x) s
  obtain ⟨U, hU, hxU, hUtop⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let Ua : X.affineOpens := ⟨U, hU⟩
  obtain ⟨E, hE⟩ := affine Ua hxU
  refine ⟨E, ?_⟩
  intro V hxV s
  obtain ⟨W, hW, hxW, hWUV⟩ :=
    exists_isAffineOpen_mem_and_subset (U := U ⊓ V) (x := x) ⟨hxU, hxV⟩
  let Wa : X.affineOpens := ⟨W, hW⟩
  obtain ⟨EW, hEW⟩ := affine Wa hxW
  have hWU : W ≤ U := fun y hy ↦ (hWUV hy).1
  have hWV : W ≤ V := fun y hy ↦ (hWUV hy).2
  let := f.hironaka_sectionsAlgebra U
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let := f.isScalarTower_sectionsAlgebra_stalk U hxU
  let : Module Γ(X, U) (Ω.presheaf.stalk x) :=
    Module.compHom _ (X.presheaf.germ U x hxU).hom
  let : IsScalarTower Γ(X, U) (X.presheaf.stalk x) (Ω.presheaf.stalk x) :=
    IsScalarTower.of_compHom _ _ _
  let := hU.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨er, hp, her, g, hg, hloc, rest⟩ := stalk_localization hU Ω ⟨x, hxU⟩
  let := hloc
  have hgs (m : Γ(Ω, U)) : g m = Ω.presheaf.germ U x hxU m := hg m
  let l : Ω.presheaf.stalk x →ₗ[Γ(X, U)] Ω[X.presheaf.stalk x⁄ℂ] :=
    E.toLinearMap.restrictScalars Γ(X, U)
  let lw : Ω.presheaf.stalk x →ₗ[Γ(X, U)] Ω[X.presheaf.stalk x⁄ℂ] :=
    EW.toLinearMap.restrictScalars Γ(X, U)
  have hcomp : l.comp g = lw.comp g := by
    let aU : Γ(Ω, U) ≃ₗ[Γ(X, U)] Ω[Γ(X, U)⁄ℂ] := by
      let e : ModuleCat.of Γ(X, U) Γ(Ω, U) ≅ ModuleCat.of Γ(X, U) Ω[Γ(X, U)⁄ℂ] := a Ua
      exact e.toLinearEquiv
    have hd : (l.comp g).comp aU.symm.toLinearMap =
        (lw.comp g).comp aU.symm.toLinearMap := by
      apply Derivation.liftKaehlerDifferential_unique
      ext t
      have haU : aU ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op U) t) = D ℂ Γ(X, U) t :=
        ha Ua t
      have hai : aU.symm (D ℂ Γ(X, U) t) =
          (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op U) t :=
        aU.symm_apply_eq.mpr haU.symm
      change l (g (aU.symm (D ℂ Γ(X, U) t))) = lw (g (aU.symm (D ℂ Γ(X, U) t)))
      erw [hai, hgs]
      change E (Ω.presheaf.germ U x hxU ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d t)) =
        EW (Ω.presheaf.germ U x hxU ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d t))
      have hder : Ω.presheaf.germ U x hxU ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d t) =
          Ω.presheaf.germ W x hxW
            ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op W) (X.presheaf.map (homOfLE hWU).op t)) := by
        have hres := Ω.presheaf.germ_res_apply (homOfLE hWU) x hxW
          ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op U) t)
        have hdmap := (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d_map (homOfLE hWU).op t
        exact hres.symm.trans (congrArg (Ω.presheaf.germ W x hxW) hdmap.symm)
      calc
        _ = D ℂ (X.presheaf.stalk x) (X.presheaf.germ U x hxU t) := hE t
        _ = D ℂ (X.presheaf.stalk x)
            (X.presheaf.germ W x hxW (X.presheaf.map (homOfLE hWU).op t)) :=
          congrArg (D ℂ (X.presheaf.stalk x))
            (X.presheaf.germ_res_apply (homOfLE hWU) x hxW t).symm
        _ = EW (Ω.presheaf.germ W x hxW
            ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op W) (X.presheaf.map (homOfLE hWU).op t))) :=
          (hEW _).symm
        _ = _ := congrArg EW hder.symm
    ext m
    have hm := DFunLike.congr_fun hd (aU m)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hm
  have heq : l = lw := IsLocalizedModule.ext
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl g
    (IsLocalizedModule.map_units
      (KaehlerDifferential.map ℂ ℂ Γ(X, U) (X.presheaf.stalk x))) hcomp
  have hderV : Ω.presheaf.germ V x hxV ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d s) =
      Ω.presheaf.germ W x hxW
        ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op W) (X.presheaf.map (homOfLE hWV).op s)) := by
    have hres := Ω.presheaf.germ_res_apply (homOfLE hWV) x hxW
      ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op V) s)
    have hdmap := (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d_map (homOfLE hWV).op s
    exact hres.symm.trans (congrArg (Ω.presheaf.germ W x hxW) hdmap.symm)
  change E (Ω.presheaf.germ V x hxV ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d s)) = _
  calc
    _ = EW (Ω.presheaf.germ V x hxV ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d s)) :=
      DFunLike.congr_fun heq _
    _ = EW (Ω.presheaf.germ W x hxW
        ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op W) (X.presheaf.map (homOfLE hWV).op s))) :=
      congrArg EW hderV
    _ = D ℂ (X.presheaf.stalk x)
        (X.presheaf.germ W x hxW (X.presheaf.map (homOfLE hWV).op s)) := hEW _
    _ = _ := congrArg (D ℂ (X.presheaf.stalk x))
      (X.presheaf.germ_res_apply (homOfLE hWV) x hxW s)
