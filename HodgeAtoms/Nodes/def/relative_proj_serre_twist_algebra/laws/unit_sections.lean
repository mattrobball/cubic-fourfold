module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.laws.unit_comp_pi
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.laws.pushforward_unit_app
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- On a chart over an affine open of the base, the degree-zero gluing projection of the
canonical relative twisting-sheaf unit is the affine degree-zero unit applied to the
section restricted to the chart. -/
theorem relativeProjTwistingSheafUnit_pi_app
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (U : S.AffineZariskiSite) (W : (A.obj.relativeProj).Opens) (r : Γ(A.obj.relativeProj, W)) :
    ((A.obj.relativeProjTwistingSheafGlueData 0).π U).app W
        ((relativeProjTwistingSheafUnit A).app W r) =
      Proj.sectionsLinearEquivTwistingSheafZero (A.obj.gradedSectionsGrading U.toOpens)
        (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W)
        ((CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U).app W r) := by
  have hkey := relativeProjTwistingSheafUnit_comp_pi A ⟨U.toOpens, U.property⟩
  have happ := ConcreteCategory.congr_hom
    (congrArg (fun φ => Scheme.Modules.Hom.app (X := A.obj.relativeProj) φ W) hkey) r
  refine happ.trans ?_
  show (Scheme.Modules.Hom.app
        ((Scheme.Modules.pushforward
          (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor
            ⟨U.toOpens, U.property⟩)).map
          (Proj.unitIsoTwistingSheafZero
            (A.obj.gradedSectionsGrading
              (Scheme.AffineZariskiSite.toOpens ⟨U.toOpens, U.property⟩))).hom) W)
      ((Scheme.Modules.Hom.app
        (SheafOfModules.unitToPushforwardObjUnit
          (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor
            ⟨U.toOpens, U.property⟩).toRingCatSheafHom) W) r) = _
  refine (pushforward_map_app_apply
    (f := CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor
      ⟨U.toOpens, U.property⟩)
    (Proj.unitIsoTwistingSheafZero
      (A.obj.gradedSectionsGrading
        (Scheme.AffineZariskiSite.toOpens ⟨U.toOpens, U.property⟩))).hom W
    ((Scheme.Modules.Hom.app
      (SheafOfModules.unitToPushforwardObjUnit
        (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor
          ⟨U.toOpens, U.property⟩).toRingCatSheafHom) W) r)).trans ?_
  refine (Proj.unitIsoTwistingSheafZero_hom_app_apply _ _).trans ?_
  exact congrArg (Proj.sectionsLinearEquivTwistingSheafZero (A.obj.gradedSectionsGrading U.toOpens)
      (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W))
    (SheafOfModules.unitToPushforwardObjUnit_val_app_apply
      (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor
        ⟨U.toOpens, U.property⟩).toRingCatSheafHom r)

/-- Left unit law for sections of the canonical relative twisting-sheaf multiplication,
checked on the affine charts. -/
theorem relativeProjTwistingSheafUnit_leftUnit_sections
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (n : ℤ) (W : (A.obj.relativeProj).Opens)
    (t : Γ(A.obj.relativeProjTwistingSheaf n, W)) (r : Γ(A.obj.relativeProj, W)) :
    A.obj.relativeProjTwistingSheafMul W 0 n ((relativeProjTwistingSheafUnit A).app W r) t =
      (eqToHom (congrArg A.obj.relativeProjTwistingSheaf (zero_add n).symm)).app W (r • t) := by
  have hπcast : ∀ {d d' : ℤ} (h : d = d') (U : S.AffineZariskiSite)
      (W : (A.obj.relativeProj).Opens) (z : Γ(A.obj.relativeProjTwistingSheaf d, W)),
      ((A.obj.relativeProjTwistingSheafGlueData d').π U).app W
          ((eqToHom (congrArg A.obj.relativeProjTwistingSheaf h)).app W z) =
        (eqToHom (congrArg (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.toOpens)) h)).app
          (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W)
          (((A.obj.relativeProjTwistingSheafGlueData d).π U).app W z) := by
    intro d d' h U W z
    cases h
    rfl
  have hvalcast : ∀ {d d' : ℤ} (h : d = d') (U : S.AffineZariskiSite)
      (W : (A.obj.relativeProj).Opens)
      (s : Γ(Proj.twistingSheaf (A.obj.gradedSectionsGrading U.toOpens) d,
        CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W))
      (x : CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W),
      ((eqToHom (congrArg (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.toOpens)) h)).app
        (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W) s).val x =
        s.val x := by
    intro d d' h U W s x
    cases h
    rfl
  apply (A.obj.relativeProjTwistingSheafGlueData (0 + n)).π_ext
  intro U
  have hπ1 := CategoryTheory.CommMon.π_app_relativeProjTwistingSheafMul (A := A.obj) U
    ((relativeProjTwistingSheafUnit A).app W r) t
  refine (hπ1.trans (congrArg (fun s => Proj.twistingSheaf.mul
      (A.obj.gradedSectionsGrading U.toOpens)
      (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W) 0 n s
      (((A.obj.relativeProjTwistingSheafGlueData n).π U).app W t))
    (relativeProjTwistingSheafUnit_pi_app A U W r))).trans ?_
  apply Proj.twistingSheaf.ext
  intro y
  refine (Proj.mul_sectionsLinearEquivTwistingSheafZero_apply _ _ y).trans ?_
  refine (hvalcast (zero_add n).symm U W _ y).symm.trans ?_
  exact congrArg (fun s => s.val y) ((hπcast (zero_add n).symm U W (r • t)).trans
    (congrArg _ (Scheme.Modules.Hom.app_smul _ r t))).symm

/-- Right unit law for sections of the canonical relative twisting-sheaf multiplication,
checked on the affine charts. -/
theorem relativeProjTwistingSheafUnit_rightUnit_sections
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (n : ℤ) (W : (A.obj.relativeProj).Opens)
    (t : Γ(A.obj.relativeProjTwistingSheaf n, W)) (r : Γ(A.obj.relativeProj, W)) :
    A.obj.relativeProjTwistingSheafMul W n 0 t ((relativeProjTwistingSheafUnit A).app W r) =
      (eqToHom (congrArg A.obj.relativeProjTwistingSheaf (add_zero n).symm)).app W (r • t) := by
  have hπcast : ∀ {d d' : ℤ} (h : d = d') (U : S.AffineZariskiSite)
      (W : (A.obj.relativeProj).Opens) (z : Γ(A.obj.relativeProjTwistingSheaf d, W)),
      ((A.obj.relativeProjTwistingSheafGlueData d').π U).app W
          ((eqToHom (congrArg A.obj.relativeProjTwistingSheaf h)).app W z) =
        (eqToHom (congrArg (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.toOpens)) h)).app
          (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W)
          (((A.obj.relativeProjTwistingSheafGlueData d).π U).app W z) := by
    intro d d' h U W z
    cases h
    rfl
  have hvalcast : ∀ {d d' : ℤ} (h : d = d') (U : S.AffineZariskiSite)
      (W : (A.obj.relativeProj).Opens)
      (s : Γ(Proj.twistingSheaf (A.obj.gradedSectionsGrading U.toOpens) d,
        CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W))
      (x : CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W),
      ((eqToHom (congrArg (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.toOpens)) h)).app
        (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W) s).val x =
        s.val x := by
    intro d d' h U W s x
    cases h
    rfl
  apply (A.obj.relativeProjTwistingSheafGlueData (n + 0)).π_ext
  intro U
  have hπ1 := CategoryTheory.CommMon.π_app_relativeProjTwistingSheafMul (A := A.obj) U t
    ((relativeProjTwistingSheafUnit A).app W r)
  refine (hπ1.trans (congrArg (fun s => Proj.twistingSheaf.mul
      (A.obj.gradedSectionsGrading U.toOpens)
      (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ W) n 0
      (((A.obj.relativeProjTwistingSheafGlueData n).π U).app W t) s)
    (relativeProjTwistingSheafUnit_pi_app A U W r))).trans ?_
  apply Proj.twistingSheaf.ext
  intro y
  refine (Proj.twistingSheaf.mul_apply _ _ y).trans ?_
  refine (congrArg₂ (· * ·) (Eq.refl _)
    (Proj.sectionsLinearEquivTwistingSheafZero_apply_apply _ _ y)).trans ?_
  refine (mul_comm _ _).trans ?_
  refine (Proj.twistingSheaf.smul_apply _ _ y).symm.trans ?_
  refine (hvalcast (add_zero n).symm U W _ y).symm.trans ?_
  exact congrArg (fun s => s.val y) ((hπcast (add_zero n).symm U W (r • t)).trans
    (congrArg _ (Scheme.Modules.Hom.app_smul _ r t))).symm

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
