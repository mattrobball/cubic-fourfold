module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.Map
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart_aux
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart.degree_one

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The pullback symmetric power comparison, read on presheaf symmetric powers:
transporting a presheaf symmetric power element along the section pullback agrees
with the comparison applied to the pulled-back sheafified element. -/
private theorem quadraticVeroneseBaseChangeChart_hT {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    (ν : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) D.obj.val (Opposite.op (U : X.Opens))) →ₛₗ[((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)] (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) ((Scheme.Modules.pullback f).obj D.obj).val (Opposite.op (V : Y.Opens))))
    (hνdef : ν = f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU) : ∀ xh : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) D.obj.val
      (Opposite.op (U : X.Opens))).symmetricPower 2,
    PresheafOfModules.Hom.app' (R := Y.presheaf)
        (SheafOfModules.symmetricPowerUnit 2 ((Scheme.Modules.pullback f).obj D.obj))
        (Opposite.op (V : Y.Opens))
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ν 2 xh)
      = ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj).app (V : Y.Opens)
        (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
          (U : X.Opens) (V : Y.Opens) hVU
          (PresheafOfModules.Hom.app' (R := X.presheaf)
            (SheafOfModules.symmetricPowerUnit 2 D.obj) (Opposite.op (U : X.Opens)) xh)) := by
  intro xh
  set μ :=
    (ModuleCat.semilinearMapAddEquiv
      ((TauCeti.SheafOfModules.commRingCatHom f.toRingCatSheafHom).app
        (Opposite.op (U : X.Opens))).hom
      (PresheafOfModulesOfCommRing.obj (R := X.presheaf) D.obj.val (Opposite.op (U : X.Opens)))
      (PresheafOfModulesOfCommRing.obj (R := Y.presheaf)
        ((Scheme.Modules.pullback f).obj D.obj).val
          (Opposite.op (f ⁻¹ᵁ (U : X.Opens))))).symm
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app D.obj).val.app
        (Opposite.op (U : X.Opens))) with hμdef
  set ψ2 :=
    (ModuleCat.semilinearMapAddEquiv (Y.presheaf.map (homOfLE hVU).op).hom
      (PresheafOfModulesOfCommRing.obj (R := Y.presheaf)
        ((Scheme.Modules.pullback f).obj D.obj).val (Opposite.op (f ⁻¹ᵁ (U : X.Opens))))
      (PresheafOfModulesOfCommRing.obj (R := Y.presheaf)
        ((Scheme.Modules.pullback f).obj D.obj).val
          (Opposite.op (V : Y.Opens)))).symm
      (((Scheme.Modules.pullback f).obj D.obj).val.map (homOfLE hVU).op) with hψ2def
  have hμψ : ∀ t : ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj D.obj), ψ2 (μ t) = ν t := by
    intro t
    have e1 : μ t = f.pullbackSections D.obj (U : X.Opens) t := by
      rw [hμdef]
      exact (ModuleCat.semilinearMapAddEquiv_symm_apply_apply _ _ _ _ t).trans
        (Scheme.Hom.pullbackSections_apply f D.obj (U : X.Opens) t).symm
    have e2 : ∀ z : ((Scheme.Modules.sectionsFunctor (f ⁻¹ᵁ (U : X.Opens))).obj ((Scheme.Modules.pullback f).obj D.obj)),
        ψ2 z = ((Scheme.Modules.pullback f).obj D.obj).presheaf.map (homOfLE hVU).op z := by
      intro z
      rw [hψ2def]
      exact ModuleCat.semilinearMapAddEquiv_symm_apply_apply _ _ _ _ z
    erw [e1, e2, hνdef]
    exact (Scheme.Hom.pullbackSectionsLE_apply f D.obj (U : X.Opens) (V : Y.Opens) hVU t).symm
  have hχ : ∀ r : Γ(X, (U : X.Opens)),
      (Y.presheaf.map (homOfLE hVU).op).hom
          (((TauCeti.SheafOfModules.commRingCatHom f.toRingCatSheafHom).app
            (Opposite.op (U : X.Opens))).hom r) =
        (f.appLE (U : X.Opens) (V : Y.Opens) hVU).hom r := fun r => rfl
  have hrestr : (((PresheafOfModulesOfCommRing.symmetricPower 2).obj
        ((Scheme.Modules.pullback f).obj D.obj).val).map (homOfLE hVU).op)
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ μ 2 xh)
      = TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ν 2 xh := by
    apply Subtype.ext
    rw [PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply,
      TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply]
    erw [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply]
    have hc := SymmetricAlgebra.mapₛₗ_comp_mapₛₗ μ ψ2 ν hχ hμψ
    exact DFunLike.congr_fun hc xh.val
  have stepA := quadraticVeroneseBaseChangeChart_unit f 2 D.obj (U : X.Opens) xh
  have step1 : f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
        (U : X.Opens) (V : Y.Opens) hVU
        (PresheafOfModules.Hom.app' (R := X.presheaf)
          (SheafOfModules.symmetricPowerUnit 2 D.obj) (Opposite.op (U : X.Opens)) xh) =
      (((SheafOfModules.symmetricPower X.sheaf 2 ⋙ Scheme.Modules.pullback f).obj
          D.obj).presheaf.map (homOfLE hVU).op)
        (f.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj) (U : X.Opens)
          (PresheafOfModules.Hom.app' (R := X.presheaf)
            (SheafOfModules.symmetricPowerUnit 2 D.obj) (Opposite.op (U : X.Opens)) xh)) :=
    Scheme.Hom.pullbackSectionsLE_apply f _ (U : X.Opens) (V : Y.Opens) hVU _
  have step24 : ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj).app
        (V : Y.Opens)
        (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
          (U : X.Opens) (V : Y.Opens) hVU
          (PresheafOfModules.Hom.app' (R := X.presheaf)
            (SheafOfModules.symmetricPowerUnit 2 D.obj) (Opposite.op (U : X.Opens)) xh)) =
      (((SheafOfModules.symmetricPower Y.sheaf 2).obj
          ((Scheme.Modules.pullback f).obj D.obj)).val.map (homOfLE hVU).op)
        (PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit 2 ((Scheme.Modules.pullback f).obj D.obj))
          (Opposite.op (f ⁻¹ᵁ (U : X.Opens)))
          (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ μ 2 xh)) := by
    exact (congrArg _ step1).trans
      ((Scheme.Modules.Hom.naturality_apply
        ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj) (homOfLE hVU)
        (f.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj) (U : X.Opens)
          (PresheafOfModules.Hom.app' (R := X.presheaf)
            (SheafOfModules.symmetricPowerUnit 2 D.obj) (Opposite.op (U : X.Opens)) xh))).trans
        (congrArg _ stepA))
  have step4 : (((SheafOfModules.symmetricPower Y.sheaf 2).obj
          ((Scheme.Modules.pullback f).obj D.obj)).val.map (homOfLE hVU).op)
        (PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit 2 ((Scheme.Modules.pullback f).obj D.obj))
          (Opposite.op (f ⁻¹ᵁ (U : X.Opens)))
          (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ μ 2 xh)) =
      PresheafOfModules.Hom.app' (R := Y.presheaf)
        (SheafOfModules.symmetricPowerUnit 2 ((Scheme.Modules.pullback f).obj D.obj))
        (Opposite.op (V : Y.Opens))
        ((((PresheafOfModulesOfCommRing.symmetricPower 2).obj
            ((Scheme.Modules.pullback f).obj D.obj).val).map (homOfLE hVU).op)
          (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ μ 2 xh)) :=
    (PresheafOfModules.naturality_apply
      (SheafOfModules.symmetricPowerUnit 2 ((Scheme.Modules.pullback f).obj D.obj))
      (homOfLE hVU).op _).symm
  exact (step24.trans (step4.trans (congrArg _ hrestr))).symm

/-- The symmetric power unit over an open intertwines the presheaf symmetric power
map of a module map with the sheaf symmetric power map. -/
private theorem quadraticVeroneseBaseChangeChart_hpeel {Y : Scheme} (V : Y.affineOpens)
    {M N : Y.Modules} (φ : M ⟶ N)
    (w : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val
      (Opposite.op (V : Y.Opens))).symmetricPower 2) :
    PresheafOfModules.Hom.app' (R := Y.presheaf) (SheafOfModules.symmetricPowerUnit 2 N)
        (Opposite.op (V : Y.Opens))
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
          ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).map φ).hom 2 w) =
      Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower Y.sheaf 2).map φ) (V : Y.Opens)
        (PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit 2 M) (Opposite.op (V : Y.Opens)) w) := by
  have hpres : (((PresheafOfModulesOfCommRing.symmetricPower 2).map φ.val).app'
        (Opposite.op (V : Y.Opens)) w) =
      TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
        ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).map φ).hom 2 w := by
    apply Subtype.ext
    rw [PresheafOfModules.Hom.app', PresheafOfModulesOfCommRing.symmetricPower_map_app]
    erw [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply]
    exact (ModuleCat.symmetricPower.coe_map_apply _ 2 w).trans
      (DFunLike.congr_fun (SymmetricAlgebra.mapₛₗ_eq_map _).symm w.val)
  have hunitnat : ∀ {M N : Y.Modules} (φ : M ⟶ N)
      (w : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val
        (Opposite.op (V : Y.Opens))).symmetricPower 2),
      ((SheafOfModules.symmetricPower Y.sheaf 2).map φ).val.app (Opposite.op (V : Y.Opens))
          (PresheafOfModules.Hom.app' (R := Y.presheaf)
            (SheafOfModules.symmetricPowerUnit 2 M) (Opposite.op (V : Y.Opens)) w) =
        PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit 2 N) (Opposite.op (V : Y.Opens))
          (((PresheafOfModulesOfCommRing.symmetricPower 2).map φ.val).app'
            (Opposite.op (V : Y.Opens)) w) := by
    intro M N φ w
    have hnat := SheafOfModules.symmetricPowerUnit_naturality 2 φ
    have h := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app (Opposite.op (V : Y.Opens))) hnat) w
    simp only [PresheafOfModules.Hom.app', PresheafOfModules.comp_app] at h ⊢
    exact h.symm
  rw [← hpres]
  exact (hunitnat φ w).symm

/-- The degree-two pullback formula on the sheafified symmetric power unit:
the unit applied to the homogeneous transport of a section equals the canonical
comparison applied to the pulled-back section. -/
private theorem quadraticVeroneseBaseChangeChart_hunitm {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (Df : QuasicoherentSheaf Y)
    (hDf : (QuasicoherentSheaf.pullback f).obj D = Df)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    (c : (Scheme.Modules.pullback f).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj) ≅ ((SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj))
    (hc : c.hom = ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj) ≫
      eqToHom (congrArg (fun M : Y.Modules => (SheafOfModules.symmetricPower Y.sheaf 2).obj M)
        ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
          (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))))
    (s : Γ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, (U : X.Opens)))
    (ν : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) D.obj.val (Opposite.op (U : X.Opens))) →ₛₗ[(f.appLE (U : X.Opens) (V : Y.Opens) hVU).hom] (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) ((Scheme.Modules.pullback f).obj D.obj).val (Opposite.op (V : Y.Opens))))
    (hνdef : ν = f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU)
    (L1 : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) ((Scheme.Modules.pullback f).obj D.obj).val (Opposite.op (V : Y.Opens))) →ₗ[Γ(Y, (V : Y.Opens))] (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) ((QuasicoherentSheaf.pullback f).obj D).obj.val (Opposite.op (V : Y.Opens))))
    (hL1def : L1 = ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).map (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm)).hom)
    (L2 : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) ((QuasicoherentSheaf.pullback f).obj D).obj.val (Opposite.op (V : Y.Opens))) →ₗ[Γ(Y, (V : Y.Opens))] (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) Df.obj.val (Opposite.op (V : Y.Opens))))
    (hL2def : L2 = ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).map (eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf))).hom)
    (m : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) D.obj.val (Opposite.op (U : X.Opens))) →ₛₗ[((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)] (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) Df.obj.val (Opposite.op (V : Y.Opens))))
    (hmdef : m = L2.comp (L1.comp ν)) : PresheafOfModules.Hom.app' (R := Y.presheaf)
      (SheafOfModules.symmetricPowerUnit 2 Df.obj) (Opposite.op (V : Y.Opens))
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ m 2
        ((Scheme.Modules.symmetricPowerSectionsIso D.obj U.2 2).inv s))
    = c.hom.app (V : Y.Opens)
        (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
          (U : X.Opens) (V : Y.Opens) hVU s) := by
  set xh : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) D.obj.val
      (Opposite.op (U : X.Opens))).symmetricPower 2 :=
    (Scheme.Modules.symmetricPowerSectionsIso D.obj U.2 2).inv s with hxhdef
  have hsunit : PresheafOfModules.Hom.app' (R := X.presheaf)
        (SheafOfModules.symmetricPowerUnit 2 D.obj) (Opposite.op (U : X.Opens)) xh = s := by
    have h2 : PresheafOfModules.Hom.app' (R := X.presheaf)
          (SheafOfModules.symmetricPowerUnit 2 D.obj) (Opposite.op (U : X.Opens))
          ((Scheme.Modules.symmetricPowerSectionsIso D.obj U.2 2).inv s) =
        (Scheme.Modules.symmetricPowerSectionsIso D.obj U.2 2).hom
          ((Scheme.Modules.symmetricPowerSectionsIso D.obj U.2 2).inv s) :=
      (SheafOfModules.symmetricPowerUnit_app (R := X.sheaf) 2 D.obj
        (Opposite.op (U : X.Opens)) _).trans
        (Scheme.Modules.symmetricPowerSectionsIso_hom_apply D.obj U.2 2 _).symm
    rw [hxhdef, h2]
    erw [Iso.inv_hom_id_apply]
  have hcompL : TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ m 2 xh =
      TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ L2 2
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ L1 2
          (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ν 2 xh)) := by
    apply Subtype.ext
    have hc1 := SymmetricAlgebra.mapₛₗ_comp_mapₛₗ ν
      L1
      (L1.comp ν)
      (fun r => by exact rfl) (fun t => rfl)
    have hc2 := SymmetricAlgebra.mapₛₗ_comp_mapₛₗ (L1.comp ν) L2 m
      (fun r => by exact rfl) (fun t => by rw [hmdef]; rfl)
    calc ↑(TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ m 2 xh)
        = SymmetricAlgebra.mapₛₗ m ↑xh :=
          TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply m 2 xh
      _ = SymmetricAlgebra.mapₛₗ L2 (SymmetricAlgebra.mapₛₗ L1
            (SymmetricAlgebra.mapₛₗ ν ↑xh)) :=
          (DFunLike.congr_fun hc2 ↑xh).symm.trans
            (congrArg (SymmetricAlgebra.mapₛₗ L2) (DFunLike.congr_fun hc1 ↑xh).symm)
      _ = ↑(TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ L2 2
            (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ L1 2
              (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ν 2 xh))) := by
          rw [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply,
            TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply,
            TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply]
  rw [hcompL, hL2def, hL1def]
  erw [quadraticVeroneseBaseChangeChart_hpeel V (eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf)) _]
  erw [quadraticVeroneseBaseChangeChart_hpeel V (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm) _]
  erw [quadraticVeroneseBaseChangeChart_hT f D U V hVU ν hνdef xh]; rw [hsunit]
  have hmapφ : (SheafOfModules.symmetricPower Y.sheaf 2).map
        (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm) ≫
        (SheafOfModules.symmetricPower Y.sheaf 2).map
          (eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf)) =
      eqToHom (congrArg (fun M : Y.Modules => (SheafOfModules.symmetricPower Y.sheaf 2).obj M)
        ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
          (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))) := by
    calc (SheafOfModules.symmetricPower Y.sheaf 2).map
            (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm) ≫
          (SheafOfModules.symmetricPower Y.sheaf 2).map
            (eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf))
        = (SheafOfModules.symmetricPower Y.sheaf 2).map
            ((eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm) ≫
              (eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf))) :=
          (CategoryTheory.Functor.map_comp _ _ _).symm
      _ = (SheafOfModules.symmetricPower Y.sheaf 2).map
            (eqToHom ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
              (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))) := by
          rw [← eqToHom_trans (QuasicoherentSheaf.pullback_obj_obj f D).symm (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf)]
      _ = eqToHom (congrArg (fun M : Y.Modules => (SheafOfModules.symmetricPower Y.sheaf 2).obj M)
            ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
              (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))) :=
          eqToHom_map _ _
  exact (congrArg (fun ψ => Scheme.Modules.Hom.app ψ (V : Y.Opens)
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj)
      (V : Y.Opens)
      (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
        (U : X.Opens) (V : Y.Opens) hVU s))) hmapφ).trans
    (congrArg (fun ψ => Scheme.Modules.Hom.app ψ (V : Y.Opens)
      (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
        (U : X.Opens) (V : Y.Opens) hVU s)) hc).symm

/-- The level-two pullback formula for `Sym D` on sections, for the canonical
symmetric-power comparison. -/
theorem quadraticVeroneseBaseChangeChart_H1 {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (Df : QuasicoherentSheaf Y)
    (hDf : (QuasicoherentSheaf.pullback f).obj D = Df)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    (c : (Scheme.Modules.pullback f).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj) ≅ ((SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj))
    (hc : c.hom = ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj) ≫
      eqToHom (congrArg (fun M : Y.Modules => (SheafOfModules.symmetricPower Y.sheaf 2).obj M)
        ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
          (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))))
    (s : Γ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, (U : X.Opens))) :
    (((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom.hom.hom 2).app (V : Y.Opens)
        ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
            ((gradedSymmetricAlgebra X).obj D) 2).symm).app (V : Y.Opens)
          (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj D).obj.X 2)
            (U : X.Opens) (V : Y.Opens) hVU
            ((eqToHom (gradedSymmetricAlgebra_obj_obj_X D 2).symm).app (U : X.Opens) s))) =
      (eqToHom (gradedSymmetricAlgebra_obj_obj_X Df 2).symm).app (V : Y.Opens)
        (c.hom.app (V : Y.Opens)
          (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
            (U : X.Opens) (V : Y.Opens) hVU s)) := by
  haveI : ((Scheme.Modules.pullback f).obj D.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback f D.obj
  set ν : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) D.obj.val (Opposite.op (U : X.Opens))) →ₛₗ[(f.appLE (U : X.Opens) (V : Y.Opens) hVU).hom]
      (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) ((Scheme.Modules.pullback f).obj D.obj).val (Opposite.op (V : Y.Opens))) :=
    f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU with hνdef
  set L1 : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf)
        ((Scheme.Modules.pullback f).obj D.obj).val (Opposite.op (V : Y.Opens))) →ₗ[Γ(Y, (V : Y.Opens))]
      (PresheafOfModulesOfCommRing.obj (R := Y.presheaf)
        ((QuasicoherentSheaf.pullback f).obj D).obj.val (Opposite.op (V : Y.Opens))) :=
    ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).map
      (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm)).hom with hL1def
  set L2 : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf)
        ((QuasicoherentSheaf.pullback f).obj D).obj.val (Opposite.op (V : Y.Opens))) →ₗ[Γ(Y, (V : Y.Opens))]
      (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) Df.obj.val (Opposite.op (V : Y.Opens))) :=
    ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).map
      (eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf))).hom with hL2def
  set m : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) D.obj.val (Opposite.op (U : X.Opens))) →ₛₗ[((Y.presheaf.map (homOfLE hVU).op).hom.comp
        (f.app (U : X.Opens)).hom)] (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) Df.obj.val (Opposite.op (V : Y.Opens))) :=
    L2.comp (L1.comp ν) with hmdef
  have hm' : ∀ t : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) D.obj.val (Opposite.op (U : X.Opens))), m t =
      Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm ≫
          eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf)) (V : Y.Opens)
        (f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU t) := by
    intro t
    rw [hmdef]
    simp only [LinearMap.comp_apply]
    rfl
  have hKA := quadraticVeroneseBaseChangeChart_KA f D Df hDf U V hVU m hm'
  have hhir : ∀ x, (SymmetricAlgebra.hironakaGradedMap
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m) x =
      SymmetricAlgebra.mapₛₗ m x := by
    let _ := SymmetricAlgebra.algebraOfRingHom
      (N := (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) Df.obj.val
        (Opposite.op (V : Y.Opens))))
      ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)
    intro x
    induction x using SymmetricAlgebra.induction with
    | algebraMap r =>
        exact ((SymmetricAlgebra.lift (SymmetricAlgebra.ιₛₗ
            ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m)).commutes r).trans
          (SymmetricAlgebra.mapₛₗ_algebraMap _ r).symm
    | ι mm =>
        exact (SymmetricAlgebra.lift_ι_apply _ mm).trans
          (SymmetricAlgebra.mapₛₗ_ι _ mm).symm
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hP2 : ∀ y : Γ(((gradedSymmetricAlgebra X).obj D).obj.X 2, (U : X.Opens)),
      ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫
          eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp
          (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
            ((gradedSymmetricAlgebra X).obj D) hVU)) (DirectSum.of _ 2 y) =
        DirectSum.of _ 2
          ((((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫
              eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom.hom.hom 2).app (V : Y.Opens)
            ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
                ((gradedSymmetricAlgebra X).obj D) 2).symm).app (V : Y.Opens)
              (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj D).obj.X 2)
                (U : X.Opens) (V : Y.Opens) hVU y))) := by
    intro y
    simp only [GradedRingHom.comp_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSections_of,
      CommMon.gradedSectionsGradedHom_apply]
    exact CommMon.gradedSectionsMap_of _ _ _ _
  have hR : (gradedSymmetricAlgebraSectionsEquiv D U.2).symm
        (DirectSum.of _ 2 ((eqToHom (gradedSymmetricAlgebra_obj_obj_X D 2).symm).app
          (U : X.Opens) s))
      = ((Scheme.Modules.symmetricPowerSectionsIso D.obj U.2 2).inv s).val := by
    erw [gradedSymmetricAlgebraSectionsEquiv_symm_of]
    have htmp : ((Scheme.Modules.sectionsFunctor (U : X.Opens)).map
          (eqToHom (gradedSymmetricAlgebra_obj_obj_X D 2)))
        ((eqToHom (gradedSymmetricAlgebra_obj_obj_X D 2).symm).app (U : X.Opens) s) = s :=
      Scheme.Modules.eqToHom_app_eqToHom_symm_app _ _ _
    rw [htmp]
  have hkey : (gradedSymmetricAlgebraSectionsEquiv Df V.2).symm
        (DirectSum.of _ 2
          ((((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫
              eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom.hom.hom 2).app (V : Y.Opens)
            ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
                ((gradedSymmetricAlgebra X).obj D) 2).symm).app (V : Y.Opens)
              (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj D).obj.X 2)
                (U : X.Opens) (V : Y.Opens) hVU
                ((eqToHom (gradedSymmetricAlgebra_obj_obj_X D 2).symm).app (U : X.Opens) s)))))
      = SymmetricAlgebra.mapₛₗ m
          (((Scheme.Modules.symmetricPowerSectionsIso D.obj U.2 2).inv s).val) := by
    have h := DFunLike.congr_fun hKA (DirectSum.of _ 2
      ((eqToHom (gradedSymmetricAlgebra_obj_obj_X D 2).symm).app (U : X.Opens) s))
    simp only [GradedRingHom.comp_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSections_of,
      CommMon.gradedSectionsGradedHom_apply] at h
    erw [CommMon.gradedSectionsMap_of] at h
    erw [hhir] at h
    have e1 : ∀ z, (Stack.symmetricAlgebraSectionsGradedHomInv Df (V : Y.Opens) V.2) z =
        (gradedSymmetricAlgebraSectionsEquiv Df V.2).symm z := fun z => rfl
    have e2 : ∀ z, (Stack.symmetricAlgebraSectionsGradedHomInv D (U : X.Opens) U.2) z =
        (gradedSymmetricAlgebraSectionsEquiv D U.2).symm z := fun z => rfl
    rw [e1, e2, hR] at h
    exact h
  have hT := quadraticVeroneseBaseChangeChart_hT f D U V hVU ν hνdef
  have hunitm := quadraticVeroneseBaseChangeChart_hunitm f D Df hDf U V hVU c hc s ν hνdef L1 hL1def L2 hL2def m hmdef
  have hss : (((Scheme.Modules.symmetricPowerSectionsIso Df.obj V.2 2).inv)
        (c.hom.app (V : Y.Opens)
          (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
            (U : X.Opens) (V : Y.Opens) hVU s))).val
      = SymmetricAlgebra.mapₛₗ m
          (((Scheme.Modules.symmetricPowerSectionsIso D.obj U.2 2).inv s).val) := by
    have hinv : (Scheme.Modules.symmetricPowerSectionsIso Df.obj V.2 2).inv
          (c.hom.app (V : Y.Opens)
            (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
              (U : X.Opens) (V : Y.Opens) hVU s)) =
        TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ m 2
          ((Scheme.Modules.symmetricPowerSectionsIso D.obj U.2 2).inv s) := by
      have h1 : (Scheme.Modules.symmetricPowerSectionsIso Df.obj V.2 2).hom
            (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ m 2
              ((Scheme.Modules.symmetricPowerSectionsIso D.obj U.2 2).inv s)) =
          (Scheme.Modules.symmetricPowerSectionsIso Df.obj V.2 2).hom
            ((Scheme.Modules.symmetricPowerSectionsIso Df.obj V.2 2).inv
              (c.hom.app (V : Y.Opens)
                (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
                  (U : X.Opens) (V : Y.Opens) hVU s))) := by
        erw [Iso.inv_hom_id_apply]
        exact ((SheafOfModules.symmetricPowerUnit_app (R := Y.sheaf) 2 Df.obj
            (Opposite.op (V : Y.Opens)) _).trans
          (Scheme.Modules.symmetricPowerSectionsIso_hom_apply Df.obj V.2 2 _).symm).symm.trans
          hunitm
      have h2 := congrArg (Scheme.Modules.symmetricPowerSectionsIso Df.obj V.2 2).inv h1
      erw [Iso.inv_hom_id_apply, Iso.hom_inv_id_apply] at h2
      exact h2.symm
    rw [hinv]
    erw [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply]
  apply quadraticVeroneseBaseChangeChart_eqToHom_app_injective (gradedSymmetricAlgebra_obj_obj_X Df 2) (V : Y.Opens)
  have hval2 : (((Scheme.Modules.symmetricPowerSectionsIso Df.obj V.2 2).inv
        ((eqToHom (gradedSymmetricAlgebra_obj_obj_X Df 2)).app (V : Y.Opens)
          ((((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫
              eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom.hom.hom 2).app
            (V : Y.Opens)
            ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
                ((gradedSymmetricAlgebra X).obj D) 2).symm).app (V : Y.Opens)
              (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj D).obj.X 2)
                (U : X.Opens) (V : Y.Opens) hVU
                ((eqToHom (gradedSymmetricAlgebra_obj_obj_X D 2).symm).app
                  (U : X.Opens) s)))))).val) =
      (((Scheme.Modules.symmetricPowerSectionsIso Df.obj V.2 2).inv
        (c.hom.app (V : Y.Opens)
          (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
            (U : X.Opens) (V : Y.Opens) hVU s))).val) := by
    erw [hss, ← hkey, gradedSymmetricAlgebraSectionsEquiv_symm_of]
    rfl
  have hval := Subtype.ext hval2
  have h3 := congrArg (Scheme.Modules.symmetricPowerSectionsIso Df.obj V.2 2).hom hval
  erw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at h3
  exact h3.trans (Scheme.Modules.eqToHom_app_eqToHom_symm_app _ _ _).symm

end HodgeAtoms
