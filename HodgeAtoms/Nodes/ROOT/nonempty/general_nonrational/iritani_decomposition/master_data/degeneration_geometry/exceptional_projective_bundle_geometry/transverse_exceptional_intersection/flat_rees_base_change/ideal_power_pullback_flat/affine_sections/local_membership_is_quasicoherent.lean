module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Hironaka.Scheme.Modules.IdealSheafFinite

open AlgebraicGeometry CategoryTheory Opposite

universe u

public section

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.flat_rees_base_change.ideal_power_pullback_flat.affine_sections.local_membership_is_quasicoherent"]
theorem HodgeAtoms.affine_sections_local_membership_is_quasicoherent
    {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (K : (SheafOfModules.unit Y.ringCatSheaf).Submodule)
    (F : Y.Modules) (hFK : F = K.toSheafOfModules)
    (hK : ∀ (W : Y.Opens) (s : Γ(Y, W)), s ∈ K.toSubmodule.obj (op W) ↔
      ∀ (U : Y.affineOpens) (h : U.1 ≤ W),
        Y.presheaf.map (homOfLE h).op s ∈ I.ideal U ^ m) :
    F.IsQuasicoherent ∧
      ∀ (U : Y.affineOpens),
        ∃ e : Γ(F, U.1) ≃ₗ[Γ(Y, U)] ↥(I.ideal U ^ m),
          ∀ x, ((eqToHom hFK ≫ K.ι).val.app (op U.1)) (e.symm x) = x.1 := by
  let J := I ^ m
  have hsub : K.toSubmodule = J.toSubmodule := by
    apply PresheafOfModules.Submodule.ext
    intro W
    ext s
    change (s ∈ K.obj W) ↔ ∀ (U : Y.affineOpens) (h : U.1 ≤ W.unop),
      Y.presheaf.map (homOfLE h).op s ∈ J.ideal U
    constructor
    · intro hs
      simpa [J, Scheme.IdealSheafData.ideal_pow] using (hK W.unop s).mp hs
    · intro hs
      apply (hK W.unop s).mpr
      simpa [J, Scheme.IdealSheafData.ideal_pow] using hs
  subst F
  clear hK
  cases K
  cases hsub
  constructor
  · have hqcOver (U : Y.affineOpens) :
        (J.toModules.over (U : Y.Opens)).IsQuasicoherent := by
      let hU : IsAffineOpen (U : Y.Opens) := U.2
      have hqcSpec : (J.toModules.restrict hU.fromSpec).IsQuasicoherent :=
        (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
          (J.isIso_fromTildeΓ_toModules hU)
      have hcomp : hU.isoSpec.hom ≫ hU.fromSpec = U.1.ι := by
        simp only [IsAffineOpen.fromSpec, ← Category.assoc, Iso.hom_inv_id,
          Category.id_comp]
      let α := ((Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app
        J.toModules).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr hcomp).app J.toModules
      have hqcOpen : (J.toModules.restrict U.1.ι).IsQuasicoherent := by
        have hqcNested :
            ((J.toModules.restrict hU.fromSpec).restrict hU.isoSpec.hom).IsQuasicoherent :=
          @Scheme.Modules.isQuasicoherent_restrictFunctor _ _ hU.isoSpec.hom inferInstance
            (J.toModules.restrict hU.fromSpec) hqcSpec
        exact (SheafOfModules.isQuasicoherent (U : Y.Opens).toScheme.ringCatSheaf).prop_of_iso
          α hqcNested
      let phiU := ((U : Y.Opens).sheafRestrictSheafEquivOver.app
        Y.ringCatSheaf).inv
      have hphiU : IsIso phiU :=
        (((U : Y.Opens).sheafRestrictSheafEquivOver.app
          Y.ringCatSheaf).isIso_inv)
      have hcont : (U : Y.Opens).overEquivalence.functor.IsContinuous
          ((Opens.grothendieckTopology Y).over (U : Y.Opens))
          (Opens.grothendieckTopology (↥(U : Y.Opens))) := inferInstance
      have hcontOver (V : Over (U : Y.Opens)) :
          (Over.post (X := V) (U : Y.Opens).overEquivalence.functor).IsContinuous
            (((Opens.grothendieckTopology Y).over (U : Y.Opens)).over V)
            ((Opens.grothendieckTopology (↥(U : Y.Opens))).over
              ((U : Y.Opens).overEquivalence.functor.obj V)) :=
        Functor.isContinuous_iff_coverPreserving.mpr
          ((CoverPreserving.of_isContinuous (U : Y.Opens).overEquivalence.functor
            ((Opens.grothendieckTopology Y).over (U : Y.Opens))
            (Opens.grothendieckTopology (↥(U : Y.Opens)))).overPost V)
      have hqcPush :
          ((SheafOfModules.pushforward phiU).obj
            (J.toModules.restrict U.1.ι)).IsQuasicoherent :=
        @SheafOfModules.isQuasicoherent_pushforward_of_isLeftAdjoint
          _ _ _ _ _ _ _ _ _ _ _ _ _
          (U : Y.Opens).overEquivalence.functor inferInstance inferInstance phiU
          ((U : Y.Opens).sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf)
          inferInstance hphiU hcontOver inferInstance inferInstance
          (J.toModules.restrict U.1.ι) hqcOpen
      let e := Scheme.Modules.overEquiv (U : Y.Opens)
      have eBack : (SheafOfModules.pushforward phiU).obj
          (J.toModules.restrict U.1.ι) ≅ J.toModules.over (U : Y.Opens) :=
        e.inverse.mapIso ((Scheme.Modules.overFunctorEquiv (U : Y.Opens)).app J.toModules).symm ≪≫
          (e.unitIso.app (J.toModules.over (U : Y.Opens))).symm
      exact (SheafOfModules.isQuasicoherent
        (Y.ringCatSheaf.over (U : Y.Opens))).prop_of_iso eBack hqcPush
    have hcover :=
      (Opens.coversTop_iff Y (fun U : Y.affineOpens => (U : Y.Opens))).mpr <|
        TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top Y)
    let D (U : Y.affineOpens) :
        (J.toModules.over (U : Y.Opens)).QuasicoherentData :=
      (hqcOver U).nonempty_quasicoherentData.some
    exact (SheafOfModules.QuasicoherentData.bind J.toModules
      (fun U : Y.affineOpens => (U : Y.Opens)) hcover D).isQuasicoherent
  · intro U
    refine ⟨J.toModulesSectionsEquiv U, ?_⟩
    intro x
    change ((J.toModulesSectionsEquiv U).symm x).val = (x : Γ(Y, U))
    have hcoe := J.coe_toModulesSectionsEquiv U ((J.toModulesSectionsEquiv U).symm x)
    rw [← hcoe]
    exact congrArg Subtype.val ((J.toModulesSectionsEquiv U).apply_symm_apply x)


