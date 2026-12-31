module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.projChartDefs.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.omegaBaseChange
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.differentialTwistBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_wedge_sections

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

/-- The base-change comparison of top differentials sends the pulled-back chart wedge to the
base-changed chart wedge. -/
theorem projTwist_pullback_wedge
    {R M R' M' : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing R'] [AddCommGroup M'] [Module R' M'] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M')
    (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    (i : Fin (n + 1))
    (hle : projChartU n b' i ≤ (Proj.map ψ hψ) ⁻¹ᵁ projChartU n b i) :
    let P := Proj (homogeneousSubmodule R M)
    let P' := Proj (homogeneousSubmodule R' M')
    let h := Proj.map ψ hψ
    let Ω : P.Modules := (schemeDifferentialPair (projToSpec R M)).1
    let Ω' : P'.Modules := (schemeDifferentialPair (projToSpec R' M')).1
    let C : (pullback h).obj ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≅
        (SheafOfModules.exteriorPower P'.sheaf n).obj Ω' :=
      @asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison h n).app Ω) inferInstance ≪≫
        (SheafOfModules.exteriorPower P'.sheaf n).mapIso (omegaBaseChangeIso φ ψ hψ sqP)
    C.hom.val.app (op (projChartU n b' i))
      (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω)
        (projChartU n b i) (projChartU n b' i) hle (projChartWedge n b i)) =
      projChartWedge n b' i := by
  intro P P' h Ω Ω' C
  let U := projChartU n b i
  let U' := projChartU n b' i
  let d := (schemeDifferentialPair (projToSpec R M)).2
  let d' := (schemeDifferentialPair (projToSpec R' M')).2
  have hwedgeMk : projChartWedge n b i =
      Ω.exteriorPowerMk (R := P.sheaf) (op U)
        (fun j : Fin n => d.d (projChartY n b i j)) :=
    (SheafOfModules.exteriorPowerMk_def (R := P.sheaf) Ω (op U) _).symm
  have hwedge : projChartWedge n b i =
      Ω.exteriorPowerSections U n
        (ModuleCat.exteriorPower.mk (fun j : Fin n => d.d (projChartY n b i j))) :=
    hwedgeMk.trans (Scheme.Modules.exteriorPowerSections_mk (M := Ω) U
      (fun j : Fin n => d.d (projChartY n b i j))).symm
  have hwedge' : projChartWedge n b' i =
      Ω'.exteriorPowerMk (R := P'.sheaf) (op U')
        (fun j : Fin n => d'.d (projChartY n b' i j)) :=
    (SheafOfModules.exteriorPowerMk_def (R := P'.sheaf) Ω' (op U') _).symm
  have hsec : ∀ j : Fin n,
      (ConcreteCategory.hom (Scheme.Modules.Hom.app
        (omegaBaseChangeIso φ ψ hψ sqP).hom U'))
        (h.pullbackSectionsLE Ω U U' hle (d.d (projChartY n b i j))) =
      d'.d (projChartY n b' i j) := by
    intro j
    have h1 := omegaBaseChangeIso_pull_sections φ ψ hψ sqP U U' hle (projChartY n b i j)
    have hy := proj_appLE_awayToSection_eq n b b' ψ hψ hψb i j hle
    rw [hy] at h1
    exact h1
  have hstep1 : ((Scheme.Modules.pullbackExteriorPowerComparison h n).app Ω).app U'
      (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
        (projChartWedge n b i)) =
      ((pullback h).obj Ω).exteriorPowerSections U' n
        (ModuleCat.exteriorPower.mk
          (fun j : Fin n => h.pullbackSectionsLE Ω U U' hle (d.d (projChartY n b i j)))) := by
    rw [hwedge]
    exact pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk h Ω n U U' hle
      (fun j : Fin n => d.d (projChartY n b i j))
  have hstep2 : ((SheafOfModules.exteriorPower P'.sheaf n).map
        (omegaBaseChangeIso φ ψ hψ sqP).hom).val.app (op U')
      (((pullback h).obj Ω).exteriorPowerSections U' n
        (ModuleCat.exteriorPower.mk
          (fun j : Fin n => h.pullbackSectionsLE Ω U U' hle (d.d (projChartY n b i j))))) =
      projChartWedge n b' i := by
    rw [Scheme.Modules.exteriorPowerSections_mk ((pullback h).obj Ω) U'
      (fun j : Fin n => h.pullbackSectionsLE Ω U U' hle (d.d (projChartY n b i j)))]
    have hmap := SheafOfModules.exteriorPower_map_val_app_mk (R := P'.sheaf) (n := n)
      (M := (pullback h).obj Ω) (N := Ω') (φ := (omegaBaseChangeIso φ ψ hψ sqP).hom)
      (X := op U')
      (m := fun j : Fin n =>
        h.pullbackSectionsLE Ω U U' hle (d.d (projChartY n b i j)))
    rw [hmap]
    rw [hwedge']
    congr 1
    funext j
    exact hsec j
  change C.hom.val.app (op U')
      (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
        (projChartWedge n b i)) = projChartWedge n b' i
  have hcomp : C.hom =
      (Scheme.Modules.pullbackExteriorPowerComparison h n).app Ω ≫
        (SheafOfModules.exteriorPower P'.sheaf n).map (omegaBaseChangeIso φ ψ hψ sqP).hom := by
    dsimp only [C]
    rfl
  rw [hcomp]
  simp only [Scheme.Modules.Hom.comp_app]
  change (ConcreteCategory.hom (Scheme.Modules.Hom.app
      ((SheafOfModules.exteriorPower P'.sheaf n).map (omegaBaseChangeIso φ ψ hψ sqP).hom) U'))
    ((ConcreteCategory.hom (Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackExteriorPowerComparison h n).app Ω) U'))
      (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
        (projChartWedge n b i))) = projChartWedge n b' i
  rw [hstep1]
  exact hstep2

end HodgeAtoms
