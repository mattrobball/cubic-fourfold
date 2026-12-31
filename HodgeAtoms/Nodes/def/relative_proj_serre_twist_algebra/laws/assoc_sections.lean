module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- Associativity for sections of the canonical relative twisting-sheaf multiplication,
checked on the affine charts. -/
theorem relativeProjTwistingSheaf_assoc_sections
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (n m k : ℤ) (W : (A.obj.relativeProj).Opens)
    (s : Γ(A.obj.relativeProjTwistingSheaf n, W)) (t : Γ(A.obj.relativeProjTwistingSheaf m, W))
    (r : Γ(A.obj.relativeProjTwistingSheaf k, W)) :
    A.obj.relativeProjTwistingSheafMul W (n + m) k
        (A.obj.relativeProjTwistingSheafMul W n m s t) r =
      (eqToHom (congrArg A.obj.relativeProjTwistingSheaf (add_assoc n m k).symm)).app W
        (A.obj.relativeProjTwistingSheafMul W n (m + k) s
          (A.obj.relativeProjTwistingSheafMul W m k t r)) := by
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
  apply (A.obj.relativeProjTwistingSheafGlueData ((n + m) + k)).π_ext
  intro U
  have hπ1 := CategoryTheory.CommMon.π_app_relativeProjTwistingSheafMul (A := A.obj) U
    (A.obj.relativeProjTwistingSheafMul W n m s t) r
  have hπ2 := CategoryTheory.CommMon.π_app_relativeProjTwistingSheafMul (A := A.obj) U s t
  have hπ3 := CategoryTheory.CommMon.π_app_relativeProjTwistingSheafMul (A := A.obj) U s
    (A.obj.relativeProjTwistingSheafMul W m k t r)
  have hπ4 := CategoryTheory.CommMon.π_app_relativeProjTwistingSheafMul (A := A.obj) U t r
  rw [hπcast (add_assoc n m k).symm U W, hπ1, hπ2, hπ3, hπ4]
  apply Proj.twistingSheaf.ext
  intro y
  refine (Proj.twistingSheaf.mul_assoc_apply _ _ _ y).trans ?_
  exact (hvalcast (add_assoc n m k).symm U W _ y).symm

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
