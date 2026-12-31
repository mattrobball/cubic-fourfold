module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.projectiveTwistBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.omegaBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_wedge_sections

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

/-- On a base-changed affine open of projective space, the twist base-change comparison sends the
pulled-back affine chart differential wedge to the base-changed affine chart differential wedge. -/
theorem projectiveSpaceDifferentialTwist_pullback_affineChartWedge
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
    (hθ : ∀ m : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ m))
    {A₀ A : CommRingCat.{u}} (χ : A₀ →+* A)
    (a₀ : Spec A₀ ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a₀]
    (a : Spec A ⟶ Proj (homogeneousSubmodule R' M')) [IsOpenImmersion a]
    (ew : a ≫ Proj.map ψ hψ = Spec.map (CommRingCat.ofHom χ) ≫ a₀)
    (g₀ : Fin n → A₀)
    (hle : a ''ᵁ ⊤ ≤ (Proj.map ψ hψ) ⁻¹ᵁ (a₀ ''ᵁ ⊤)) :
    (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))).app (a ''ᵁ ⊤)
      ((Proj.map ψ hψ).pullbackSectionsLE
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))
        (a₀ ''ᵁ ⊤) (a ''ᵁ ⊤) hle
        ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
          (op (a₀ ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a₀ g₀))) =
      (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R' M') a (χ ∘ g₀)) := by
  let P := Proj (homogeneousSubmodule R M)
  let P' := Proj (homogeneousSubmodule R' M')
  let h := Proj.map ψ hψ
  let Ω : P.Modules := (schemeDifferentialPair (projToSpec R M)).1
  let Ω' : P'.Modules := (schemeDifferentialPair (projToSpec R' M')).1
  let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
  let T' := Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))
  let e := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
  let e' := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose
  let θT : (pullback h).obj T ≅ T' :=
    @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _)
  let C : (pullback h).obj ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≅
      (SheafOfModules.exteriorPower P'.sheaf n).obj Ω' :=
    @asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison h n).app Ω) inferInstance ≪≫
      (SheafOfModules.exteriorPower P'.sheaf n).mapIso (omegaBaseChangeIso φ ψ hψ sqP)
  have hbc : (pullback h).mapIso e ≪≫ θT = C ≪≫ e' :=
    projectiveSpaceDifferentialTwist_baseChange n b b' φ ψ hψ hψb sqP hθ
  let U := a₀ ''ᵁ ⊤
  let U' := a ''ᵁ ⊤
  have hsec : ∀ y : A₀, h.appLE U U' hle (affineChartSection a₀ y) = affineChartSection a (χ y) := by
    intro y
    let u : Spec A ⟶ Spec A₀ := Spec.map (CommRingCat.ofHom χ)
    have hcomp : h.appLE U U' hle ≫ (a.appIso ⊤).hom = (a₀.appIso ⊤).hom ≫ u.appTop := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
      have heq : ∀ {f : Spec A ⟶ P} (ef : a ≫ h = f)
          (h1 : (⊤ : (Spec A).Opens) ≤ (a ≫ h) ⁻¹ᵁ U)
          (h2 : (⊤ : (Spec A).Opens) ≤ f ⁻¹ᵁ U),
          (a ≫ h).appLE U ⊤ h1 = f.appLE U ⊤ h2 := by
        rintro _ rfl _ _; rfl
      refine (heq ew _ (u.preimage_top.ge.trans (Set.preimage_mono (a₀.preimage_image_eq ⊤).ge))).trans ?_
      exact (Scheme.Hom.appLE_comp_appLE u a₀ U ⊤ ⊤ (a₀.preimage_image_eq ⊤).ge
        u.preimage_top.ge).symm
    have hmor : (Scheme.ΓSpecIso A₀).inv ≫ (a₀.appIso ⊤).inv ≫ h.appLE U U' hle =
        CommRingCat.ofHom χ ≫ (Scheme.ΓSpecIso A).inv ≫ (a.appIso ⊤).inv := by
      rw [← cancel_mono (a.appIso ⊤).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hcomp, Iso.inv_hom_id_assoc]
      exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom χ)).symm
    rw [affineChartSection_eq, affineChartSection_eq]
    exact congrArg (fun f : A₀ ⟶ Γ(P', U') => f y) hmor
  have hdiff : ∀ i : Fin n,
      (ConcreteCategory.hom (Scheme.Modules.Hom.app (omegaBaseChangeIso φ ψ hψ sqP).hom U'))
        (h.pullbackSectionsLE Ω U U' hle (affineChartDifferential (projToSpec R M) a₀ (g₀ i))) =
      affineChartDifferential (projToSpec R' M') a (χ (g₀ i)) := by
    intro i
    have h1 := omegaBaseChangeIso_pull_sections φ ψ hψ sqP U U' hle (affineChartSection a₀ (g₀ i))
    rw [hsec (g₀ i)] at h1
    rw [affineChartDifferential_eq, affineChartDifferential_eq]
    exact h1
  have hwedge : affineChartWedge (projToSpec R M) a₀ g₀ =
      Ω.exteriorPowerSections U n
        (ModuleCat.exteriorPower.mk (fun i : Fin n =>
          affineChartDifferential (projToSpec R M) a₀ (g₀ i))) := by
    rw [affineChartWedge_eq]
    exact (Scheme.Modules.exteriorPowerSections_mk (M := Ω) U _).symm
  have hCwedge : C.hom.val.app (op U')
      (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
        (affineChartWedge (projToSpec R M) a₀ g₀)) =
      affineChartWedge (projToSpec R' M') a (χ ∘ g₀) := by
    have hstep1 : ((Scheme.Modules.pullbackExteriorPowerComparison h n).app Ω).app U'
        (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
          (affineChartWedge (projToSpec R M) a₀ g₀)) =
        ((pullback h).obj Ω).exteriorPowerSections U' n
          (ModuleCat.exteriorPower.mk
            (fun i : Fin n =>
              h.pullbackSectionsLE Ω U U' hle (affineChartDifferential (projToSpec R M) a₀ (g₀ i)))) := by
      rw [hwedge]
      exact pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk h Ω n U U' hle _
    have hstep2 : ((SheafOfModules.exteriorPower P'.sheaf n).map
          (omegaBaseChangeIso φ ψ hψ sqP).hom).val.app (op U')
        (((pullback h).obj Ω).exteriorPowerSections U' n
          (ModuleCat.exteriorPower.mk
            (fun i : Fin n =>
              h.pullbackSectionsLE Ω U U' hle (affineChartDifferential (projToSpec R M) a₀ (g₀ i))))) =
        affineChartWedge (projToSpec R' M') a (χ ∘ g₀) := by
      rw [Scheme.Modules.exteriorPowerSections_mk ((pullback h).obj Ω) U']
      have hmap := SheafOfModules.exteriorPower_map_val_app_mk (R := P'.sheaf) (n := n)
        (M := (pullback h).obj Ω) (N := Ω') (φ := (omegaBaseChangeIso φ ψ hψ sqP).hom)
        (X := op U')
        (m := fun i : Fin n =>
          h.pullbackSectionsLE Ω U U' hle (affineChartDifferential (projToSpec R M) a₀ (g₀ i)))
      rw [hmap, affineChartWedge_eq]
      congr 1
      funext i
      exact hdiff i
    change ((SheafOfModules.exteriorPower P'.sheaf n).map
        (omegaBaseChangeIso φ ψ hψ sqP).hom).val.app (op U')
      (((Scheme.Modules.pullbackExteriorPowerComparison h n).app Ω).app U'
        (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
          (affineChartWedge (projToSpec R M) a₀ g₀))) = _
    rw [hstep1]
    exact hstep2
  have hApp := congrArg (fun m : (pullback h).obj ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≅ T' =>
    m.hom.val.app (op U') (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
      (affineChartWedge (projToSpec R M) a₀ g₀))) hbc
  change θT.hom.app U' (((pullback h).map e.hom).app U'
      (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
        (affineChartWedge (projToSpec R M) a₀ g₀))) =
    e'.hom.val.app (op U') (C.hom.val.app (op U')
      (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
        (affineChartWedge (projToSpec R M) a₀ g₀))) at hApp
  have hnat : ((pullback h).map e.hom).app U'
      (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
        (affineChartWedge (projToSpec R M) a₀ g₀)) =
      h.pullbackSectionsLE T U U' hle
        (e.hom.val.app (op U) (affineChartWedge (projToSpec R M) a₀ g₀)) :=
    Scheme.Hom.pullbackSectionsLE_naturality h
      ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle e.hom
      (affineChartWedge (projToSpec R M) a₀ g₀)
  have hL : θT.hom.app U' (h.pullbackSectionsLE T U U' hle
        (e.hom.val.app (op U) (affineChartWedge (projToSpec R M) a₀ g₀))) =
      θT.hom.app U' (((pullback h).map e.hom).app U'
        (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
          (affineChartWedge (projToSpec R M) a₀ g₀))) :=
    congrArg (θT.hom.app U') hnat.symm
  have hR : e'.hom.val.app (op U') (C.hom.val.app (op U')
        (h.pullbackSectionsLE ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) U U' hle
          (affineChartWedge (projToSpec R M) a₀ g₀))) =
      e'.hom.val.app (op U') (affineChartWedge (projToSpec R' M') a (χ ∘ g₀)) :=
    congrArg (e'.hom.val.app (op U')) hCwedge
  exact hL.trans (hApp.trans hR)

end HodgeAtoms
