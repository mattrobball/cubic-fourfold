module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone
public import Hironaka.Scheme.BlowUp.Transform.StrictTransform
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
public import Hironaka.Scheme.Modules.IdealSheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.NormalCone.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.invertibleSheaf_iso_obj
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.center_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.ideal_sum

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Module identification step for `product_exceptional_comparison`.

The pullback of the centre ideal `K.toModules` along `Z ⟶ X × ℙ¹` is
`F ⊞ 𝒪_Z`, with inverse components the inclusion of the `I`-summand
(through the bidual identification of `F` with the conormal sheaf of `Z`
in `X`) and the inclusion of the `J`-summand (through a trivialisation of
the pulled-back `J` ideal). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.product_exceptional_comparison_module_iso"]
theorem HodgeAtoms.deformation_exceptional_bundle_product_exceptional_comparison_module_iso
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let slice : X ⟶ pullback fX p :=
      pullback.lift (𝟙 X) (fX ≫ zero) (by
        change 𝟙 X ≫ fX = (fX ≫ zero) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
        rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let J := slice.ker
    let K := I.comap (pullback.fst fX p) ⊔ J
    let N : Scheme.Modules _ := SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj
    let O := 𝟙_ I.subscheme.Modules
    let F : Scheme.Modules _ := SheafOfModules.dual N
    ∀ [Smooth (pullback.fst fX p)],
      ∀ (eZ : K.subscheme ≅ I.subscheme),
        eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p →
      ∀ (hιZ : eZ.inv ≫ K.subschemeι = I.subschemeι ≫ slice),
        ∃ eb : (Scheme.Hom.conormal I.subschemeι).obj ≅ F,
          eb.hom = TauCeti.doubleDualMap (Scheme.Hom.conormal I.subschemeι).obj ∧
          ∃ eJ : (Scheme.Modules.pullback (eZ.inv ≫ K.subschemeι)).obj J.toModules ≅ O,
            let inclJK : J.toModules ⟶ K.toModules :=
              (HodgeAtoms.sheafToModulesIso J).inv ≫ J.sheafHomOfLE le_sup_right ≫
                (HodgeAtoms.sheafToModulesIso K).hom
            let inclJ : O ⟶ (Scheme.Modules.pullback (eZ.inv ≫ K.subschemeι)).obj
                K.toModules :=
              eJ.inv ≫ (Scheme.Modules.pullback (eZ.inv ≫ K.subschemeι)).map inclJK
            let inclAK : (I.comap (pullback.fst fX p)).toModules ⟶ K.toModules :=
              (HodgeAtoms.sheafToModulesIso (I.comap (pullback.fst fX p))).inv ≫
                (I.comap (pullback.fst fX p)).sheafHomOfLE le_sup_left ≫
                  (HodgeAtoms.sheafToModulesIso K).hom
            let iso1 : (Scheme.Modules.pullback (pullback.fst fX p)).obj I.toModules ≅
                (I.comap (pullback.fst fX p)).toModules :=
              ((Scheme.Modules.pullback (pullback.fst fX p)).mapIso
                (HodgeAtoms.sheafToModulesIso I)).symm ≪≫
                asIso (I.pullbackSheafHom (pullback.fst fX p)) ≪≫
                  HodgeAtoms.sheafToModulesIso (I.comap (pullback.fst fX p))
            let inclAiso : (Scheme.Modules.pullback slice).obj
                (I.comap (pullback.fst fX p)).toModules ≅ I.toModules :=
              (Scheme.Modules.pullback slice).mapIso iso1.symm ≪≫
                asIso ((Scheme.Modules.pullbackComp slice (pullback.fst fX p)).hom.app
                  I.toModules) ≪≫
                eqToIso (congrArg (fun g => (Scheme.Modules.pullback g).obj I.toModules)
                  (pullback.lift_fst (𝟙 X) (fX ≫ zero) _)) ≪≫
                asIso ((Scheme.Modules.pullbackId X).hom.app I.toModules)
            let inclA : F ⟶ (Scheme.Modules.pullback (eZ.inv ≫ K.subschemeι)).obj
                K.toModules :=
              eb.inv ≫ (Scheme.Hom.conormalObjIsoPullbackKer I.subschemeι).hom ≫
                eqToHom (congrArg
                  (fun D : X.IdealSheafData =>
                    (Scheme.Modules.pullback I.subschemeι).obj D.sheaf)
                  (Scheme.IdealSheafData.ker_subschemeι I)) ≫
                ((Scheme.Modules.pullback I.subschemeι).mapIso
                  (HodgeAtoms.sheafToModulesIso I)).hom ≫
                ((Scheme.Modules.pullback I.subschemeι).mapIso inclAiso.symm).hom ≫
                (Scheme.Modules.pullback I.subschemeι).map
                  ((Scheme.Modules.pullback slice).map inclAK) ≫
                (Scheme.Modules.pullbackComp I.subschemeι slice).hom.app K.toModules ≫
                (Scheme.Modules.pullbackCongr hιZ).inv.app K.toModules
            ∃ Ψ2 : (Scheme.Modules.pullback (eZ.inv ≫ K.subschemeι)).obj K.toModules ≅
                F ⊞ O,
              biprod.inl ≫ Ψ2.inv = inclA ∧ biprod.inr ≫ Ψ2.inv = inclJ := by
  extract_lets p slice J K N O F inclJK inclAK iso1 inclAiso
  intro _hSmooth eZ heZ hιZ
  obtain ⟨_, eb, heb⟩ :=
    HodgeAtoms.finite_locally_free_conormal_bidualevaluation_iso
      X I.subscheme I.subschemeι r fX fZ hcompat hr hcodim
  have hfst : slice ≫ pullback.fst fX p = 𝟙 X := pullback.lift_fst _ _ _
  have hslice_snd : slice ≫ pullback.snd fX p = fX ≫ zero :=
    pullback.lift_snd _ _ _
  let α : I.subscheme ⟶ pullback fX p := eZ.inv ≫ K.subschemeι
  let ψ : X ⟶ pullback (pullback.snd fX p) zero :=
    pullback.lift slice fX hslice_snd
  have hψ_fst : ψ ≫ pullback.fst (pullback.snd fX p) zero = slice :=
    pullback.lift_fst _ _ _
  have hψ_snd : ψ ≫ pullback.snd (pullback.snd fX p) zero = fX :=
    pullback.lift_snd _ _ _
  let φ : pullback (pullback.snd fX p) zero ⟶ X :=
    pullback.fst (pullback.snd fX p) zero ≫ pullback.fst fX p
  have houter : pullback.fst (pullback.snd fX p) zero ≫ pullback.snd fX p =
      pullback.snd (pullback.snd fX p) zero ≫ zero := pullback.condition
  have hprod : pullback.fst fX p ≫ fX = pullback.snd fX p ≫ p :=
    pullback.condition
  have hφfX : φ ≫ fX = pullback.snd (pullback.snd fX p) zero := by
    calc
      φ ≫ fX = pullback.fst (pullback.snd fX p) zero ≫
          (pullback.fst fX p ≫ fX) := by simp [φ, Category.assoc]
      _ = pullback.fst (pullback.snd fX p) zero ≫
          (pullback.snd fX p ≫ p) := by rw [hprod]
      _ = (pullback.fst (pullback.snd fX p) zero ≫
          pullback.snd fX p) ≫ p := by rw [Category.assoc]
      _ = (pullback.snd (pullback.snd fX p) zero ≫ zero) ≫ p := by rw [houter]
      _ = pullback.snd (pullback.snd fX p) zero := by
        rw [Category.assoc, hzero, Category.comp_id]
  have hφslice : φ ≫ slice = pullback.fst (pullback.snd fX p) zero := by
    apply pullback.hom_ext
    · calc
        (φ ≫ slice) ≫ pullback.fst fX p = φ ≫ (slice ≫ pullback.fst fX p) := by
          rw [Category.assoc]
        _ = φ ≫ 𝟙 X := by rw [hfst]
        _ = φ := Category.comp_id _
        _ = pullback.fst (pullback.snd fX p) zero ≫ pullback.fst fX p := rfl
    · calc
        (φ ≫ slice) ≫ pullback.snd fX p = φ ≫ (slice ≫ pullback.snd fX p) := by
          rw [Category.assoc]
        _ = φ ≫ (fX ≫ zero) := by rw [hslice_snd]
        _ = (φ ≫ fX) ≫ zero := (Category.assoc _ _ _).symm
        _ = pullback.snd (pullback.snd fX p) zero ≫ zero := by rw [hφfX]
        _ = pullback.fst (pullback.snd fX p) zero ≫ pullback.snd fX p := houter.symm
  have hψφ : ψ ≫ φ = 𝟙 X := by
    calc
      ψ ≫ φ = (ψ ≫ pullback.fst (pullback.snd fX p) zero) ≫ pullback.fst fX p := by
        simp [φ, Category.assoc]
      _ = slice ≫ pullback.fst fX p := by rw [hψ_fst]
      _ = 𝟙 X := hfst
  have hφψ : φ ≫ ψ = 𝟙 (pullback (pullback.snd fX p) zero) := by
    apply pullback.hom_ext
    · calc
        (φ ≫ ψ) ≫ pullback.fst (pullback.snd fX p) zero = φ ≫ slice := by
          rw [Category.assoc, hψ_fst]
        _ = pullback.fst (pullback.snd fX p) zero := hφslice
    · calc
        (φ ≫ ψ) ≫ pullback.snd (pullback.snd fX p) zero = φ ≫ fX := by
          rw [Category.assoc, hψ_snd]
        _ = pullback.snd (pullback.snd fX p) zero := hφfX
  haveI hψiso : IsIso ψ := ⟨φ, hψφ, hφψ⟩
  have hcomm : CommSq slice fX (pullback.snd fX p) zero := ⟨hslice_snd⟩
  have hsq : IsPullback slice fX (pullback.snd fX p) zero :=
    CategoryTheory.IsPullback.of_iso_pullback hcomm (asIso ψ) hψ_fst hψ_snd
  have hJ : J = zero.ker.comap (pullback.snd fX p) :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback zero hsq
  haveI hp : SmoothOfRelativeDimension 1 p :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  let U : (ProjectiveSpace (Fin 2) (Spec (.of ℂ))).Opens := ⊤
  haveI : SmoothOfRelativeDimension 1 (U.ι ≫ p) := inferInstance
  have hzeroCartier : zero.ker.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id zero hzero U (by
      intro x hx
      exact Set.mem_univ _)
  let L0 : TauCeti.AlgebraicGeometry.InvertibleSheaf (Spec (.of ℂ)) :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback zero).obj
      hzeroCartier.toInvertibleSheaf
  have hLfree : Module.Free ℂ (AlgebraicGeometry.moduleSpecΓFunctor.obj L0.obj) :=
    Module.Free.of_divisionRing ℂ _
  obtain ⟨eL⟩ :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_iso_trivial_iff_free L0).2 hLfree
  obtain ⟨eLobj⟩ := HodgeAtoms.invertibleSheaf_iso_obj L0
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (Spec (.of ℂ))) eL
  have hL0 : L0.obj = (Scheme.Modules.pullback zero).obj zero.ker.sheaf := by
    simp [L0]
  let e0 : (Scheme.Modules.pullback zero).obj zero.ker.sheaf ≅
      𝟙_ (Spec (.of ℂ)).Modules :=
    (eqToIso hL0.symm) ≪≫ eLobj ≪≫
      TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit (Spec (.of ℂ))
  have hα : α ≫ pullback.snd fX p = fZ ≫ zero := by
    calc
      α ≫ pullback.snd fX p = (I.subschemeι ≫ slice) ≫ pullback.snd fX p :=
        congrArg (fun g => g ≫ pullback.snd fX p) hιZ
      _ = (I.subschemeι ≫ fX) ≫ zero := by
        rw [Category.assoc, hslice_snd, ← Category.assoc]
      _ = fZ ≫ zero := by rw [hcompat]
  let eJ : (Scheme.Modules.pullback α).obj J.toModules ≅ O :=
    (Scheme.Modules.pullback α).mapIso (HodgeAtoms.sheafToModulesIso J).symm ≪≫
      (Scheme.IdealSheafData.pullbackCompComapSheafIso zero.ker
        (pullback.snd fX p) α hJ.symm).symm ≪≫
      eqToIso (congrArg (fun g => (Scheme.Modules.pullback g).obj zero.ker.sheaf) hα) ≪≫
      (asIso ((Scheme.Modules.pullbackComp fZ zero).inv.app zero.ker.sheaf)) ≪≫
      (Scheme.Modules.pullback fZ).mapIso e0 ≪≫
      Scheme.Modules.pullbackObjUnitIso fZ
  refine ⟨eb, heb, eJ, ?_⟩
  extract_lets inclJ inclA
  let A := I.comap (pullback.fst fX p)
  let V := pullback fZ p
  let h : V ⟶ pullback fX p :=
    pullback.lift (pullback.fst fZ p ≫ I.subschemeι) (pullback.snd fZ p) (by
      rw [Category.assoc, hcompat, pullback.condition])
  let v : I.subscheme ⟶ V :=
    pullback.lift (𝟙 I.subscheme) (fZ ≫ zero) (by
      change 𝟙 I.subscheme ≫ fZ = (fZ ≫ zero) ≫ p
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  have hVfst : h ≫ pullback.fst fX p = pullback.fst fZ p ≫ I.subschemeι :=
    pullback.lift_fst _ _ _
  have hVsnd : h ≫ pullback.snd fX p = pullback.snd fZ p :=
    pullback.lift_snd _ _ _
  have hvfst : v ≫ pullback.fst fZ p = 𝟙 I.subscheme := pullback.lift_fst _ _ _
  have hvsnd : v ≫ pullback.snd fZ p = fZ ≫ zero := pullback.lift_snd _ _ _
  have hAlphaFst : α ≫ pullback.fst fX p = I.subschemeι := by
    calc
      α ≫ pullback.fst fX p = (I.subschemeι ≫ slice) ≫ pullback.fst fX p := by
        change (eZ.inv ≫ K.subschemeι) ≫ pullback.fst fX p = _
        rw [hιZ]
      _ = I.subschemeι := by rw [Category.assoc, hfst, Category.comp_id]
  have hv : α = v ≫ h := by
    apply pullback.hom_ext
    · calc
        α ≫ pullback.fst fX p = I.subschemeι := hAlphaFst
        _ = (v ≫ pullback.fst fZ p) ≫ I.subschemeι := by
          rw [hvfst, Category.id_comp]
        _ = v ≫ (pullback.fst fZ p ≫ I.subschemeι) := by rw [Category.assoc]
        _ = v ≫ (h ≫ pullback.fst fX p) := by rw [hVfst]
        _ = (v ≫ h) ≫ pullback.fst fX p := by rw [Category.assoc]
    · calc
        α ≫ pullback.snd fX p = fZ ≫ zero := hα
        _ = v ≫ pullback.snd fZ p := by rw [hvsnd]
        _ = v ≫ (h ≫ pullback.snd fX p) := by rw [hVsnd]
        _ = (v ≫ h) ≫ pullback.snd fX p := by rw [Category.assoc]
  have hJ0 : J.comap slice = ⊥ :=
    (Scheme.IdealSheafData.le_ker_iff_comap_eq_bot J slice).mp le_rfl
  letI : Flat (slice ≫ pullback.fst fX p) := hfst ▸ (inferInstance : Flat (𝟙 X))
  have hAmono : Mono ((Scheme.Modules.pullback slice).map A.sheafι) :=
    HodgeAtoms.mono_pullback_comap_sheafι I (pullback.fst fX p) slice
  letI : Flat (h ≫ pullback.snd fX p) :=
    hVsnd ▸ (inferInstance : Flat (pullback.snd fZ p))
  have hJmono : Mono ((Scheme.Modules.pullback h).map J.sheafι) := by
    rw [hJ]
    exact HodgeAtoms.mono_pullback_comap_sheafι zero.ker (pullback.snd fX p) h
  have hA0 : A.comap h = ⊥ := by
    calc
      A.comap h = I.comap (h ≫ pullback.fst fX p) :=
        (Scheme.IdealSheafData.comap_comp I h (pullback.fst fX p)).symm
      _ = I.comap (pullback.fst fZ p ≫ I.subschemeι) := by rw [hVfst]
      _ = (I.comap I.subschemeι).comap (pullback.fst fZ p) := by
        exact Scheme.IdealSheafData.comap_comp I (pullback.fst fZ p) I.subschemeι
      _ = ⊥ := by
        rw [Scheme.IdealSheafData.comap_subschemeι_eq_bot,
          Scheme.IdealSheafData.comap_bot]
  let econ : (Scheme.Hom.conormal I.subschemeι).obj ≅
      (Scheme.Modules.pullback I.subschemeι).obj I.toModules :=
    (Scheme.Hom.conormalObjIsoPullbackKer I.subschemeι) ≪≫
      eqToIso (congrArg
        (fun D : X.IdealSheafData =>
          (Scheme.Modules.pullback I.subschemeι).obj D.sheaf)
        (Scheme.IdealSheafData.ker_subschemeι I)) ≪≫
      (Scheme.Modules.pullback I.subschemeι).mapIso (HodgeAtoms.sheafToModulesIso I)
  let aModule : F ≅ (Scheme.Modules.pullback α).obj A.toModules :=
    eb.symm ≪≫ econ ≪≫
      (Scheme.Modules.pullback I.subschemeι).mapIso inclAiso.symm ≪≫
      asIso ((Scheme.Modules.pullbackComp I.subschemeι slice).hom.app A.toModules) ≪≫
      asIso ((Scheme.Modules.pullbackCongr hιZ).inv.app A.toModules)
  let a : F ≅ (Scheme.Modules.pullback α).obj A.sheaf :=
    aModule ≪≫ (Scheme.Modules.pullback α).mapIso (HodgeAtoms.sheafToModulesIso A).symm
  let b : O ≅ (Scheme.Modules.pullback α).obj J.sheaf :=
    eJ.symm ≪≫ (Scheme.Modules.pullback α).mapIso (HodgeAtoms.sheafToModulesIso J).symm
  let c : (Scheme.Modules.pullback α).obj K.sheaf ≅
      (Scheme.Modules.pullback α).obj K.toModules :=
    (Scheme.Modules.pullback α).mapIso (HodgeAtoms.sheafToModulesIso K)
  have hecon : econ.hom =
      (Scheme.Hom.conormalObjIsoPullbackKer I.subschemeι).hom ≫
        eqToHom (congrArg
          (fun D : X.IdealSheafData =>
            (Scheme.Modules.pullback I.subschemeι).obj D.sheaf)
          (Scheme.IdealSheafData.ker_subschemeι I)) ≫
        (Scheme.Modules.pullback I.subschemeι).map (HodgeAtoms.sheafToModulesIso I).hom := rfl
  have htransport :
      (Scheme.Modules.pullbackComp I.subschemeι slice).hom.app A.toModules ≫
          (Scheme.Modules.pullbackCongr hιZ).inv.app A.toModules ≫
          (Scheme.Modules.pullback α).map inclAK =
        (Scheme.Modules.pullback I.subschemeι).map
            ((Scheme.Modules.pullback slice).map inclAK) ≫
          (Scheme.Modules.pullbackComp I.subschemeι slice).hom.app K.toModules ≫
          (Scheme.Modules.pullbackCongr hιZ).inv.app K.toModules := by
    calc
      _ = (Scheme.Modules.pullbackComp I.subschemeι slice).hom.app A.toModules ≫
          ((Scheme.Modules.pullback (I.subschemeι ≫ slice)).map inclAK ≫
            (Scheme.Modules.pullbackCongr hιZ).inv.app K.toModules) := by
        exact congrArg
          (fun k => (Scheme.Modules.pullbackComp I.subschemeι slice).hom.app A.toModules ≫ k)
          ((Scheme.Modules.pullbackCongr hιZ).inv.naturality inclAK).symm
      _ = ((Scheme.Modules.pullbackComp I.subschemeι slice).hom.app A.toModules ≫
            (Scheme.Modules.pullback (I.subschemeι ≫ slice)).map inclAK) ≫
          (Scheme.Modules.pullbackCongr hιZ).inv.app K.toModules :=
        (Category.assoc _ _ _).symm
      _ = (((Scheme.Modules.pullback I.subschemeι).map
            ((Scheme.Modules.pullback slice).map inclAK)) ≫
          (Scheme.Modules.pullbackComp I.subschemeι slice).hom.app K.toModules) ≫
          (Scheme.Modules.pullbackCongr hιZ).inv.app K.toModules := by
        rw [← (Scheme.Modules.pullbackComp I.subschemeι slice).hom.naturality inclAK,
          Functor.comp_map]
      _ = (Scheme.Modules.pullback I.subschemeι).map
            ((Scheme.Modules.pullback slice).map inclAK) ≫
          (Scheme.Modules.pullbackComp I.subschemeι slice).hom.app K.toModules ≫
          (Scheme.Modules.pullbackCongr hιZ).inv.app K.toModules :=
        Category.assoc _ _ _
  have hAincl :
      (Scheme.Modules.pullback α).map (HodgeAtoms.sheafToModulesIso A).inv ≫
          (Scheme.Modules.pullback α).map (A.sheafHomOfLE le_sup_left) ≫
          (Scheme.Modules.pullback α).map (HodgeAtoms.sheafToModulesIso K).hom =
        (Scheme.Modules.pullback α).map inclAK := by
    calc
      _ = (Scheme.Modules.pullback α).map
          ((HodgeAtoms.sheafToModulesIso A).inv ≫ A.sheafHomOfLE le_sup_left ≫
            (HodgeAtoms.sheafToModulesIso K).hom) := by
        rw [← Functor.map_comp, ← Functor.map_comp]
      _ = (Scheme.Modules.pullback α).map inclAK := rfl
  have hJincl :
      (Scheme.Modules.pullback α).map (HodgeAtoms.sheafToModulesIso J).inv ≫
          (Scheme.Modules.pullback α).map (J.sheafHomOfLE le_sup_right) ≫
          (Scheme.Modules.pullback α).map (HodgeAtoms.sheafToModulesIso K).hom =
        (Scheme.Modules.pullback α).map inclJK := by
    calc
      _ = (Scheme.Modules.pullback α).map
          ((HodgeAtoms.sheafToModulesIso J).inv ≫ J.sheafHomOfLE le_sup_right ≫
            (HodgeAtoms.sheafToModulesIso K).hom) := by
        rw [← Functor.map_comp, ← Functor.map_comp]
      _ = (Scheme.Modules.pullback α).map inclJK := rfl
  set_option backward.isDefEq.respectTransparency false in
  have haModuleFactor : aModule.hom ≫ (Scheme.Modules.pullback α).map inclAK = inclA := by
    calc
      _ = (eb.symm.hom ≫ econ.hom ≫
          (Scheme.Modules.pullback I.subschemeι).map inclAiso.symm.hom ≫
          (Scheme.Modules.pullbackComp I.subschemeι slice).hom.app A.toModules ≫
          (Scheme.Modules.pullbackCongr hιZ).inv.app A.toModules) ≫
          (Scheme.Modules.pullback α).map inclAK := rfl
      _ = inclA := by
        dsimp [inclA]
        rw [hecon]
        simp only [Category.assoc]
        rw [htransport]
  have haFactor :
      a.hom ≫ (Scheme.Modules.pullback α).map (A.sheafHomOfLE le_sup_left) ≫ c.hom = inclA := by
    dsimp [a, c]
    calc
      _ = aModule.hom ≫ (Scheme.Modules.pullback α).map inclAK :=
        congrArg (fun k => aModule.hom ≫ k) hAincl
      _ = inclA := haModuleFactor
  have hbFactor :
      b.hom ≫ (Scheme.Modules.pullback α).map (J.sheafHomOfLE le_sup_right) ≫ c.hom = inclJ := by
    dsimp [b, c]
    calc
      _ = eJ.inv ≫ (Scheme.Modules.pullback α).map inclJK :=
        congrArg (fun k => eJ.inv ≫ k) hJincl
      _ = inclJ := rfl
  have hsum : IsIso (biprod.desc
      (a.hom ≫ (Scheme.Modules.pullback α).map (A.sheafHomOfLE le_sup_left) ≫ c.hom)
      (b.hom ≫ (Scheme.Modules.pullback α).map (J.sheafHomOfLE le_sup_right) ≫ c.hom)) :=
    HodgeAtoms.pullbackIdealSum_isIso A J slice I.subschemeι h v α hιZ hv
      hAmono hJ0 hJmono hA0 a b c
  have hdesc : biprod.desc inclA inclJ = biprod.desc
      (a.hom ≫ (Scheme.Modules.pullback α).map (A.sheafHomOfLE le_sup_left) ≫ c.hom)
      (b.hom ≫ (Scheme.Modules.pullback α).map (J.sheafHomOfLE le_sup_right) ≫ c.hom) := by
    apply biprod.hom_ext'
    · simpa only [biprod.inl_desc] using haFactor.symm
    · simpa only [biprod.inr_desc] using hbFactor.symm
  haveI : IsIso (biprod.desc inclA inclJ) := by
    rw [hdesc]
    exact hsum
  refine ⟨(asIso (biprod.desc inclA inclJ)).symm, ?_, ?_⟩
  · change biprod.inl ≫ biprod.desc inclA inclJ = inclA
    exact biprod.inl_desc _ _
  · change biprod.inr ≫ biprod.desc inclA inclJ = inclJ
    exact biprod.inr_desc _ _

/-- The centre inclusion over `Z` is the slice inclusion: for `eZ` as in
`product_exceptional_comparison`, `eZ.inv ≫ K.subschemeι = I.subschemeι ≫ slice`. -/
theorem HodgeAtoms.deformation_exceptional_bundle_product_exceptional_comparison_center_inclusion
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let slice : X ⟶ pullback fX p :=
      pullback.lift (𝟙 X) (fX ≫ zero) (by
        change 𝟙 X ≫ fX = (fX ≫ zero) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
        rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let J := slice.ker
    let K := I.comap (pullback.fst fX p) ⊔ J
    ∀ (eZ : K.subscheme ≅ I.subscheme),
      eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p →
      eZ.inv ≫ K.subschemeι = I.subschemeι ≫ slice := by
  extract_lets p slice J K
  intro eZ heZ
  have hfst : slice ≫ pullback.fst fX p = 𝟙 X := pullback.lift_fst _ _ _
  have hslice_snd : slice ≫ pullback.snd fX p = fX ≫ zero :=
    pullback.lift_snd _ _ _
  obtain ⟨eX, heX, -, -⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_center_comparison I fX zero hzero
  have hret : eX.inv = J.subschemeι ≫ pullback.fst fX p := by
    have hsec : eX.hom ≫ J.subschemeι ≫ pullback.fst fX p = 𝟙 X := by
      rw [← Category.assoc, heX, hfst]
    have hsec' : eX.hom ≫ (J.subschemeι ≫ pullback.fst fX p) = 𝟙 X := by
      rw [← Category.assoc]; exact hsec
    calc eX.inv
        = eX.inv ≫ 𝟙 X := (Category.comp_id _).symm
      _ = eX.inv ≫ (eX.hom ≫ (J.subschemeι ≫ pullback.fst fX p)) := by rw [hsec']
      _ = (eX.inv ≫ eX.hom) ≫ (J.subschemeι ≫ pullback.fst fX p) :=
          (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ (J.subschemeι ≫ pullback.fst fX p) := by rw [eX.inv_hom_id]
      _ = J.subschemeι ≫ pullback.fst fX p := Category.id_comp _
  have hJιslice : J.subschemeι = eX.inv ≫ slice := by
    calc J.subschemeι
        = eX.inv ≫ eX.hom ≫ J.subschemeι := by
          rw [← Category.assoc, eX.inv_hom_id, Category.id_comp]
      _ = eX.inv ≫ slice := by rw [heX]
  have hkerle : J.subschemeι.ker ≤ K.subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
    exact le_sup_right
  let ℓ : K.subscheme ⟶ J.subscheme :=
    IsClosedImmersion.lift J.subschemeι K.subschemeι hkerle
  have hℓ : ℓ ≫ J.subschemeι = K.subschemeι :=
    IsClosedImmersion.lift_fac J.subschemeι K.subschemeι hkerle
  have hℓfst : ℓ ≫ eX.inv = K.subschemeι ≫ pullback.fst fX p := by
    rw [hret, ← Category.assoc, hℓ]
  have hsndK : K.subschemeι ≫ pullback.snd fX p =
      (K.subschemeι ≫ pullback.fst fX p) ≫ fX ≫ zero := by
    calc K.subschemeι ≫ pullback.snd fX p
        = (ℓ ≫ J.subschemeι) ≫ pullback.snd fX p := by rw [hℓ]
      _ = ℓ ≫ J.subschemeι ≫ pullback.snd fX p := Category.assoc _ _ _
      _ = ℓ ≫ ((eX.inv ≫ slice) ≫ pullback.snd fX p) := by rw [hJιslice]
      _ = ℓ ≫ (eX.inv ≫ slice ≫ pullback.snd fX p) := by rw [Category.assoc]
      _ = ℓ ≫ (eX.inv ≫ (fX ≫ zero)) := by rw [hslice_snd]
      _ = (ℓ ≫ eX.inv) ≫ (fX ≫ zero) := (Category.assoc _ _ _).symm
      _ = (K.subschemeι ≫ pullback.fst fX p) ≫ (fX ≫ zero) := by rw [hℓfst]
  have hfstZ : (eZ.inv ≫ K.subschemeι) ≫ pullback.fst fX p = I.subschemeι := by
    calc (eZ.inv ≫ K.subschemeι) ≫ pullback.fst fX p
        = eZ.inv ≫ (K.subschemeι ≫ pullback.fst fX p) := Category.assoc _ _ _
      _ = eZ.inv ≫ (eZ.hom ≫ I.subschemeι) := by rw [← heZ]
      _ = I.subschemeι := by
          rw [← Category.assoc, eZ.inv_hom_id, Category.id_comp]
  apply pullback.hom_ext
  · calc (eZ.inv ≫ K.subschemeι) ≫ pullback.fst fX p
        = I.subschemeι := hfstZ
      _ = (I.subschemeι ≫ slice) ≫ pullback.fst fX p := by
          rw [Category.assoc, hfst, Category.comp_id]
  · calc (eZ.inv ≫ K.subschemeι) ≫ pullback.snd fX p
        = eZ.inv ≫ (K.subschemeι ≫ pullback.snd fX p) := Category.assoc _ _ _
      _ = eZ.inv ≫ ((K.subschemeι ≫ pullback.fst fX p) ≫ fX ≫ zero) := by
          rw [hsndK]
      _ = ((eZ.inv ≫ K.subschemeι) ≫ pullback.fst fX p) ≫ fX ≫ zero := by
          simp only [Category.assoc]
      _ = I.subschemeι ≫ fX ≫ zero := by
          rw [hfstZ]
      _ = (I.subschemeι ≫ slice) ≫ pullback.snd fX p := by
          simp only [Category.assoc, hslice_snd]
