module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.omegaBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.projChartDefs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.projectiveTwistStep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.projectiveTwistPullbackWedge

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

/-- The chosen top differential isomorphism of projective space commutes with base change of the
coefficient ring. -/
theorem projectiveSpaceDifferentialTwist_baseChange
    {R M R' M' : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing R'] [AddCommGroup M'] [Module R' M']
    (n : ℕ) (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M')
    (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    (hθ : ∀ m : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ m)) :
    let A := homogeneousSubmodule R M
    let P := Proj A
    let A' := homogeneousSubmodule R' M'
    let P' := Proj A'
    let h := Proj.map ψ hψ
    let Ω : P.Modules := (schemeDifferentialPair (projToSpec R M)).1
    let Ω' : P'.Modules := (schemeDifferentialPair (projToSpec R' M')).1
    let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let T' := Proj.twistingSheaf A' (-(n + 1 : ℤ))
    let e := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
    let e' := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose
    (pullback h).mapIso e ≪≫
        @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _) =
      @asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison h n).app Ω) inferInstance ≪≫
        (SheafOfModules.exteriorPower P'.sheaf n).mapIso (omegaBaseChangeIso φ ψ hψ sqP) ≪≫ e' := by
  intro A P A' P' h Ω Ω' T T' e e'
  let θtwist : (pullback h).obj T ≅ T' :=
    @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _)
  let C : (pullback h).obj ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≅
      (SheafOfModules.exteriorPower P'.sheaf n).obj Ω' :=
    @asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison h n).app Ω) inferInstance ≪≫
      (SheafOfModules.exteriorPower P'.sheaf n).mapIso (omegaBaseChangeIso φ ψ hψ sqP)
  let F : (SheafOfModules.exteriorPower P'.sheaf n).obj Ω' ≅ T' :=
    C.symm ≪≫ (pullback h).mapIso e ≪≫ θtwist
  have hF_norm : ProjTwistChartNorm n b' F := by
    intro i
    let U := projChartU n b i
    let U' := projChartU n b' i
    have hpre : h ⁻¹ᵁ U = U' := by
      dsimp only [U, U', projChartU, h]
      rw [Proj.map_preimage_basicOpen]
      exact congrArg (fun z => Proj.basicOpen (homogeneousSubmodule R' M') z) (hψb (ULift.up i))
    have hle : U' ≤ h ⁻¹ᵁ U := le_of_eq hpre.symm
    have hC := projTwist_pullback_wedge n b b' φ ψ hψ hψb sqP i hle
    have hθgen := projTwist_twist_gen n b b' ψ hψ hψb hθ i hle
    have he : e.hom.val.app (op U) (projChartWedge n b i) =
        (-1 : ℤ) ^ (i : ℕ) • projChartGen n b i := by
      have hh := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose_spec i
      simp only [U, projChartU, projChartWedge, projChartGen, projChartY] at hh ⊢
      exact hh
    have hCinv : (ConcreteCategory.hom (C.inv.val.app (op U'))) (projChartWedge n b' i) =
        h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
          (projChartWedge n b i) := by
      have hh := congrArg (fun m :
          (pullback h).obj ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ⟶
            (pullback h).obj ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) =>
        (ConcreteCategory.hom (m.val.app (op U')))
          (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
            (projChartWedge n b i))) C.hom_inv_id
      change (ConcreteCategory.hom (C.inv.val.app (op U')))
          ((ConcreteCategory.hom (C.hom.val.app (op U')))
            (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
              (projChartWedge n b i))) =
        h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
          (projChartWedge n b i) at hh
      have hC' : (ConcreteCategory.hom (C.hom.val.app (op U')))
          (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
            (projChartWedge n b i)) = projChartWedge n b' i := hC
      rw [hC'] at hh
      exact hh
    change (ConcreteCategory.hom (θtwist.hom.val.app (op U')))
        ((ConcreteCategory.hom (((pullback h).map e.hom).val.app (op U')))
          ((ConcreteCategory.hom (C.inv.val.app (op U'))) (projChartWedge n b' i))) =
      (-1 : ℤ) ^ (i : ℕ) • projChartGen n b' i
    rw [hCinv]
    have hnat' : (ConcreteCategory.hom (((pullback h).map e.hom).val.app (op U')))
        (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
          (projChartWedge n b i)) =
        h.pullbackSectionsLE T U U' hle
          ((ConcreteCategory.hom (e.hom.val.app (op U))) (projChartWedge n b i)) :=
      Scheme.Hom.pullbackSectionsLE_naturality h
        ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle e.hom (projChartWedge n b i)
    rw [hnat', he]
    rw [map_zsmul]
    have hsm : (θtwist.hom.val.app (op U')).hom
        ((-1 : ℤ) ^ (i : ℕ) • h.pullbackSectionsLE T U U' hle (projChartGen n b i)) =
        (-1 : ℤ) ^ (i : ℕ) • (θtwist.hom.val.app (op U')).hom
          (h.pullbackSectionsLE T U U' hle (projChartGen n b i)) :=
      map_zsmul (θtwist.hom.val.app (op U')).hom ((-1 : ℤ) ^ (i : ℕ)) _
    exact hsm.trans (congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z) hθgen)
  have hF_eq : F = e' := projectiveSpaceDifferentialTwist_unique n b' F hF_norm
  have hFF : C ≪≫ e' = (pullback h).mapIso e ≪≫ θtwist := by
    rw [← hF_eq]
    apply Iso.ext
    change C.hom ≫ C.inv ≫ ((pullback h).mapIso e).hom ≫ θtwist.hom =
      ((pullback h).mapIso e).hom ≫ θtwist.hom
    exact Iso.hom_inv_id_assoc C _
  exact hFF.symm

end HodgeAtoms
