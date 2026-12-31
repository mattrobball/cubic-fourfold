module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public section
open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms

/-- Congruence for `affineLocalDeterminantTildeIso` under a change of module
presentation. With term identifications `e₀ : f^*E₀ ≅ tilde M₀` and
`e₁ : f^*E₁ ≅ tilde M₁` and forward `A`-module isomorphisms `u₀ : M₀ ≅ N₀` and
`u₁ : M₁ ≅ N₁`, the identification built at `(N₀, N₁)` from `e₀ ≪≫ tilde u₀`
and `e₁ ≪≫ tilde u₁` equals the identification built at `(M₀, M₁)` from
`e₀, e₁`, followed by the associated sheaf of the tensor product of
`Lambda^d u₀` in degree `d` with the dual of the inverse degree-`d - 1`
exterior-power isomorphism of `u₁`: `((Lambda^(d-1) u₁)⁻¹)∨`, an isomorphism
`(Lambda^(d-1) M₁)∨ ≅ (Lambda^(d-1) N₁)∨`, not the dual of the forward map.
Proof: unfold the tilde identification, apply the exterior-power comparison
naturality and `affineLocalDeterminantIdentification_congr`, then the dual
comparison naturality (`map_pre_app_comp_ihomComparison_app`,
`CategoryTheory.Functor.ihomComparison` for the tilde functor). -/
theorem affineLocalDeterminantTildeIso_congr {S W P : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.SmoothOfRelativeDimension d p]
    (hd : 1 ≤ d)
    (hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    {A : CommRingCat.{u}} (f : Spec A ⟶ W) [Flat f]
    (M₀ M₁ N₀ N₁ : ModuleCat.{u} A)
    [Module.FinitePresentation A (M₁.exteriorPower (d - 1))]
    [Module.FinitePresentation A (N₁.exteriorPower (d - 1))] :
    letI : IsClosedImmersion i := hi.1
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let E₀ := (Scheme.Modules.pullback i).obj Ω
    let E₁ : Scheme.Modules _ := i.conormal.obj
    let D := (SheafOfModules.exteriorPower W.sheaf d).obj E₀
    let C := (SheafOfModules.exteriorPower W.sheaf (d - 1)).obj E₁
    ∀ [E₀.IsQuasicoherent] [E₁.IsQuasicoherent] [D.IsQuasicoherent] [C.IsFinitePresentation]
      (e₀ : (Scheme.Modules.pullback f).obj E₀ ≅ tilde M₀)
      (e₁ : (Scheme.Modules.pullback f).obj E₁ ≅ tilde M₁)
      (u₀ : M₀ ≅ N₀) (u₁ : M₁ ≅ N₁),
    HodgeAtoms.affineLocalDeterminantTildeIso p i d hi hd hE f N₀ N₁
        (e₀ ≪≫ (tilde.functor A).mapIso u₀) (e₁ ≪≫ (tilde.functor A).mapIso u₁) =
      HodgeAtoms.affineLocalDeterminantTildeIso p i d hi hd hE f M₀ M₁ e₀ e₁ ≪≫
        (tilde.functor A).mapIso
          (TensorProduct.congr (u₀.toLinearEquiv.exteriorPower d)
            ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)).toModuleIso := by
  intro α Ω E₀ E₁ D C _ _ _ _ e₀ e₁ u₀ u₁
  have hdet : ∀ {E : W.Modules} [E.IsQuasicoherent] {M N : ModuleCat.{u} A}
      (e : (Scheme.Modules.pullback f).obj E ≅ tilde M) (u : M ≅ N) (n : ℕ),
      asIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≪≫
        (SheafOfModules.exteriorPower (Spec A).sheaf n).mapIso (e ≪≫ (tilde.functor A).mapIso u) ≪≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).symm =
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≪≫
        (SheafOfModules.exteriorPower (Spec A).sheaf n).mapIso e ≪≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).symm) ≪≫
        (tilde.functor A).mapIso (u.toLinearEquiv.exteriorPower n).toModuleIso := by
    intro E _ M N e u n
    have hmap : ModuleCat.exteriorPower.map u.hom n = (u.toLinearEquiv.exteriorPower n).toModuleIso.hom := by
      rw [LinearEquiv.toModuleIso_hom, LinearEquiv.exteriorPower_toLinearMap]
      rfl
    apply Iso.ext
    show ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≫
        (SheafOfModules.exteriorPower (Spec A).sheaf n).map (e.hom ≫ tilde.map u.hom) ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv =
      ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≫
        (SheafOfModules.exteriorPower (Spec A).sheaf n).map e.hom ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv ≫
          tilde.map (u.toLinearEquiv.exteriorPower n).toModuleIso.hom
    have hcomp : (SheafOfModules.exteriorPower (Spec A).sheaf n).map (e.hom ≫ tilde.map u.hom) =
        (SheafOfModules.exteriorPower (Spec A).sheaf n).map e.hom ≫
          (SheafOfModules.exteriorPower (Spec A).sheaf n).map (tilde.map u.hom) :=
      CategoryTheory.Functor.map_comp _ _ _
    have step : (SheafOfModules.exteriorPower (Spec A).sheaf n).map (tilde.map u.hom) ≫
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv =
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv ≫
        tilde.map (ModuleCat.exteriorPower.map u.hom n) :=
      TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_inv_naturality n u.hom
    rw [hcomp]
    exact (congrArg (fun t => ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≫ t)
      (Category.assoc _ _ _)).trans
      ((congrArg (fun t => ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≫
          (SheafOfModules.exteriorPower (Spec A).sheaf n).map e.hom ≫ t) step).trans
        (congrArg (fun t => ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≫
            (SheafOfModules.exteriorPower (Spec A).sheaf n).map e.hom ≫
            (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv ≫ tilde.map t) hmap))
  unfold HodgeAtoms.affineLocalDeterminantTildeIso
  dsimp only
  erw [hdet e₀ u₀ d, hdet e₁ u₁ (d - 1)]
  erw [HodgeAtoms.affineLocalDeterminantIdentification_congr p i d inferInstance hd hi hE f
    (tilde (M₀.exteriorPower d)) (tilde (M₁.exteriorPower (d - 1)))
    (tilde (N₀.exteriorPower d)) (tilde (N₁.exteriorPower (d - 1))) _ _ _ _]
  have hrest : ((tilde.functor A).mapIso (u₀.toLinearEquiv.exteriorPower d).toModuleIso ⊗ᵢ
        (MonoidalClosed.internalHom.mapIso
          ((tilde.functor A).mapIso (u₁.toLinearEquiv.exteriorPower (d - 1)).toModuleIso).symm.op).app
          (𝟙_ (Spec A).Modules)) ≪≫
      (Iso.refl (tilde (N₀.exteriorPower d)) ⊗ᵢ
        (ihom (tilde (N₁.exteriorPower (d - 1)))).mapIso (Functor.Monoidal.εIso (tilde.functor A)) ≪≫
          (TauCeti.AlgebraicGeometry.tildeIhomIso (N₁.exteriorPower (d - 1))).symm.app
            (𝟙_ (ModuleCat A)) ≪≫
            (tilde.functor A).mapIso ModuleCat.homLinearEquiv.toModuleIso) ≪≫
      Functor.Monoidal.μIso (tilde.functor A) (N₀.exteriorPower d) _ =
    (Iso.refl (tilde (M₀.exteriorPower d)) ⊗ᵢ
      (ihom (tilde (M₁.exteriorPower (d - 1)))).mapIso (Functor.Monoidal.εIso (tilde.functor A)) ≪≫
        (TauCeti.AlgebraicGeometry.tildeIhomIso (M₁.exteriorPower (d - 1))).symm.app
          (𝟙_ (ModuleCat A)) ≪≫
          (tilde.functor A).mapIso ModuleCat.homLinearEquiv.toModuleIso) ≪≫
    Functor.Monoidal.μIso (tilde.functor A) (M₀.exteriorPower d) _ ≪≫
    (tilde.functor A).mapIso
      (TensorProduct.congr (u₀.toLinearEquiv.exteriorPower d)
        ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)).toModuleIso := by
    have hdetIso : (TensorProduct.congr (u₀.toLinearEquiv.exteriorPower d)
          ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)).toModuleIso.hom =
        (u₀.toLinearEquiv.exteriorPower d).toModuleIso.hom ⊗ₘ
          ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap).toModuleIso.hom := by
      apply ModuleCat.hom_ext
      rfl
    have heDual : ((MonoidalClosed.internalHom.mapIso
          ((tilde.functor A).mapIso (u₁.toLinearEquiv.exteriorPower (d - 1)).toModuleIso).symm.op).app
          (𝟙_ (Spec A).Modules)).hom ≫
        (((ihom (tilde (N₁.exteriorPower (d - 1)))).mapIso
            (Functor.Monoidal.εIso (tilde.functor A)) ≪≫
          (TauCeti.AlgebraicGeometry.tildeIhomIso (N₁.exteriorPower (d - 1))).symm.app
            (𝟙_ (ModuleCat A)) ≪≫
          (tilde.functor A).mapIso ModuleCat.homLinearEquiv.toModuleIso).hom) =
      (((ihom (tilde (M₁.exteriorPower (d - 1)))).mapIso
          (Functor.Monoidal.εIso (tilde.functor A)) ≪≫
        (TauCeti.AlgebraicGeometry.tildeIhomIso (M₁.exteriorPower (d - 1))).symm.app
          (𝟙_ (ModuleCat A)) ≪≫
        (tilde.functor A).mapIso ModuleCat.homLinearEquiv.toModuleIso).hom) ≫
      (tilde.functor A).map ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap).toModuleIso.hom := by
      set ψ : (N₁.exteriorPower (d - 1)) ⟶ (M₁.exteriorPower (d - 1)) :=
        ((u₁.toLinearEquiv.exteriorPower (d - 1)).toModuleIso).symm.hom with hψ
      have hpre : ∀ Y : (Spec A).Modules,
          ((MonoidalClosed.internalHom.mapIso
            ((tilde.functor A).mapIso (u₁.toLinearEquiv.exteriorPower (d - 1)).toModuleIso).symm.op).app Y).hom =
          (MonoidalClosed.pre ((tilde.functor A).map ψ)).app Y := fun Y => rfl
      have stepA : ((MonoidalClosed.internalHom.mapIso
            ((tilde.functor A).mapIso (u₁.toLinearEquiv.exteriorPower (d - 1)).toModuleIso).symm.op).app
            (𝟙_ (Spec A).Modules)).hom ≫
          (ihom (tilde (N₁.exteriorPower (d - 1)))).map
            (Functor.Monoidal.εIso (tilde.functor A)).hom =
        (ihom (tilde (M₁.exteriorPower (d - 1)))).map
            (Functor.Monoidal.εIso (tilde.functor A)).hom ≫
          ((MonoidalClosed.internalHom.mapIso
            ((tilde.functor A).mapIso (u₁.toLinearEquiv.exteriorPower (d - 1)).toModuleIso).symm.op).app
            ((tilde.functor A).obj (𝟙_ (ModuleCat A)))).hom := by
        rw [hpre, hpre]
        exact ((MonoidalClosed.pre ((tilde.functor A).map ψ)).naturality
          (Functor.Monoidal.εIso (tilde.functor A)).hom).symm
      have stepBhom : (tilde.functor A).map ((MonoidalClosed.pre ψ).app (𝟙_ (ModuleCat A))) ≫
          (TauCeti.AlgebraicGeometry.tildeIhomIso (N₁.exteriorPower (d - 1))).hom.app
            (𝟙_ (ModuleCat A)) =
        (TauCeti.AlgebraicGeometry.tildeIhomIso (M₁.exteriorPower (d - 1))).hom.app
            (𝟙_ (ModuleCat A)) ≫
          (MonoidalClosed.pre ((tilde.functor A).map ψ)).app
            ((tilde.functor A).obj (𝟙_ (ModuleCat A))) := by
        have h := CategoryTheory.Functor.map_pre_app_comp_ihomComparison_app
          (F := tilde.functor A) ψ (𝟙_ (ModuleCat A))
        rwa [← TauCeti.AlgebraicGeometry.tildeIhomIso_hom,
          ← TauCeti.AlgebraicGeometry.tildeIhomIso_hom] at h
      have stepB : ((MonoidalClosed.internalHom.mapIso
            ((tilde.functor A).mapIso (u₁.toLinearEquiv.exteriorPower (d - 1)).toModuleIso).symm.op).app
            ((tilde.functor A).obj (𝟙_ (ModuleCat A)))).hom ≫
          (TauCeti.AlgebraicGeometry.tildeIhomIso (N₁.exteriorPower (d - 1))).inv.app
            (𝟙_ (ModuleCat A)) =
        (TauCeti.AlgebraicGeometry.tildeIhomIso (M₁.exteriorPower (d - 1))).inv.app
            (𝟙_ (ModuleCat A)) ≫
          (tilde.functor A).map ((MonoidalClosed.pre ψ).app (𝟙_ (ModuleCat A))) := by
        rw [hpre]
        show (MonoidalClosed.pre ((tilde.functor A).map ψ)).app
              ((tilde.functor A).obj (𝟙_ (ModuleCat A))) ≫
            (((TauCeti.AlgebraicGeometry.tildeIhomIso (N₁.exteriorPower (d - 1))).app
              (𝟙_ (ModuleCat A))).inv) =
          (((TauCeti.AlgebraicGeometry.tildeIhomIso (M₁.exteriorPower (d - 1))).app
              (𝟙_ (ModuleCat A))).inv) ≫
            (tilde.functor A).map ((MonoidalClosed.pre ψ).app (𝟙_ (ModuleCat A)))
        erw [Iso.comp_inv_eq, Category.assoc, stepBhom, ← Category.assoc, Iso.inv_hom_id,
          Category.id_comp]
      have stepC : (tilde.functor A).map ((MonoidalClosed.pre ψ).app (𝟙_ (ModuleCat A))) ≫
            (tilde.functor A).map
              (ModuleCat.homLinearEquiv (R := A) (S := A) (M := N₁.exteriorPower (d - 1))
                (N := 𝟙_ (ModuleCat A))).toModuleIso.hom =
          (tilde.functor A).map
              (ModuleCat.homLinearEquiv (R := A) (S := A) (M := M₁.exteriorPower (d - 1))
                (N := 𝟙_ (ModuleCat A))).toModuleIso.hom ≫
            (tilde.functor A).map ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap).toModuleIso.hom := by
        have e1 : (tilde.functor A).map ((MonoidalClosed.pre ψ).app (𝟙_ (ModuleCat A))) ≫
              (tilde.functor A).map
                (ModuleCat.homLinearEquiv (R := A) (S := A) (M := N₁.exteriorPower (d - 1))
                  (N := 𝟙_ (ModuleCat A))).toModuleIso.hom =
            (tilde.functor A).map (((MonoidalClosed.pre ψ).app (𝟙_ (ModuleCat A))) ≫
              (ModuleCat.homLinearEquiv (R := A) (S := A) (M := N₁.exteriorPower (d - 1))
                (N := 𝟙_ (ModuleCat A))).toModuleIso.hom) :=
          ((tilde.functor A).map_comp _ _).symm
        have e2 : (tilde.functor A).map
              (ModuleCat.homLinearEquiv (R := A) (S := A) (M := M₁.exteriorPower (d - 1))
                (N := 𝟙_ (ModuleCat A))).toModuleIso.hom ≫
            (tilde.functor A).map ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap).toModuleIso.hom =
          (tilde.functor A).map
            ((ModuleCat.homLinearEquiv (R := A) (S := A) (M := M₁.exteriorPower (d - 1))
                (N := 𝟙_ (ModuleCat A))).toModuleIso.hom ≫
              ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap).toModuleIso.hom) :=
          ((tilde.functor A).map_comp _ _).symm
        rw [e1, e2]
        congr 1
      show ((MonoidalClosed.internalHom.mapIso
            ((tilde.functor A).mapIso (u₁.toLinearEquiv.exteriorPower (d - 1)).toModuleIso).symm.op).app
            (𝟙_ (Spec A).Modules)).hom ≫
          ((ihom (tilde (N₁.exteriorPower (d - 1)))).map
              (Functor.Monoidal.εIso (tilde.functor A)).hom ≫
            (TauCeti.AlgebraicGeometry.tildeIhomIso (N₁.exteriorPower (d - 1))).inv.app
              (𝟙_ (ModuleCat A)) ≫
            (tilde.functor A).map (ModuleCat.homLinearEquiv.toModuleIso).hom) =
        ((ihom (tilde (M₁.exteriorPower (d - 1)))).map
            (Functor.Monoidal.εIso (tilde.functor A)).hom ≫
          (TauCeti.AlgebraicGeometry.tildeIhomIso (M₁.exteriorPower (d - 1))).inv.app
            (𝟙_ (ModuleCat A)) ≫
          (tilde.functor A).map (ModuleCat.homLinearEquiv.toModuleIso).hom) ≫
        (tilde.functor A).map ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap).toModuleIso.hom
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (fun t => t ≫ ((TauCeti.AlgebraicGeometry.tildeIhomIso
            (N₁.exteriorPower (d - 1))).inv.app (𝟙_ (ModuleCat A)) ≫
          (tilde.functor A).map (ModuleCat.homLinearEquiv.toModuleIso).hom)) stepA)).trans
        ((congrArg (fun t => (ihom (tilde (M₁.exteriorPower (d - 1)))).map
            (Functor.Monoidal.εIso (tilde.functor A)).hom ≫ t)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (fun t => t ≫ (tilde.functor A).map
                (ModuleCat.homLinearEquiv.toModuleIso).hom) stepB).trans
              ((Category.assoc _ _ _).trans
                (congrArg (fun t => (TauCeti.AlgebraicGeometry.tildeIhomIso
                    (M₁.exteriorPower (d - 1))).inv.app (𝟙_ (ModuleCat A)) ≫ t) stepC))))).trans
          (Category.assoc _ _ _).symm)
    apply Iso.ext
    show (((tilde.functor A).mapIso (u₀.toLinearEquiv.exteriorPower d).toModuleIso).hom ⊗ₘ
          ((MonoidalClosed.internalHom.mapIso
            ((tilde.functor A).mapIso (u₁.toLinearEquiv.exteriorPower (d - 1)).toModuleIso).symm.op).app
            (𝟙_ (Spec A).Modules)).hom) ≫
        ((𝟙 (tilde (N₀.exteriorPower d)) ⊗ₘ
          (((ihom (tilde (N₁.exteriorPower (d - 1)))).mapIso
              (Functor.Monoidal.εIso (tilde.functor A)) ≪≫
            (TauCeti.AlgebraicGeometry.tildeIhomIso (N₁.exteriorPower (d - 1))).symm.app
              (𝟙_ (ModuleCat A)) ≪≫
            (tilde.functor A).mapIso ModuleCat.homLinearEquiv.toModuleIso).hom)) ≫
        (Functor.Monoidal.μIso (tilde.functor A) (N₀.exteriorPower d) _).hom) =
      (𝟙 (tilde (M₀.exteriorPower d)) ⊗ₘ
          (((ihom (tilde (M₁.exteriorPower (d - 1)))).mapIso
              (Functor.Monoidal.εIso (tilde.functor A)) ≪≫
            (TauCeti.AlgebraicGeometry.tildeIhomIso (M₁.exteriorPower (d - 1))).symm.app
              (𝟙_ (ModuleCat A)) ≪≫
            (tilde.functor A).mapIso ModuleCat.homLinearEquiv.toModuleIso).hom)) ≫
        ((Functor.Monoidal.μIso (tilde.functor A) (M₀.exteriorPower d) _).hom ≫
        (tilde.functor A).map
          (TensorProduct.congr (u₀.toLinearEquiv.exteriorPower d)
            ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)).toModuleIso.hom)
    erw [hdetIso, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_hom,
      ← CategoryTheory.Functor.LaxMonoidal.μ_natural]
    show (((tilde.functor A).map (u₀.toLinearEquiv.exteriorPower d).toModuleIso.hom ⊗ₘ
          ((MonoidalClosed.internalHom.mapIso
            ((tilde.functor A).mapIso (u₁.toLinearEquiv.exteriorPower (d - 1)).toModuleIso).symm.op).app
            (𝟙_ (Spec A).Modules)).hom) ≫
        ((𝟙 (tilde (N₀.exteriorPower d)) ⊗ₘ
          (((ihom (tilde (N₁.exteriorPower (d - 1)))).mapIso
              (Functor.Monoidal.εIso (tilde.functor A)) ≪≫
            (TauCeti.AlgebraicGeometry.tildeIhomIso (N₁.exteriorPower (d - 1))).symm.app
              (𝟙_ (ModuleCat A)) ≪≫
            (tilde.functor A).mapIso ModuleCat.homLinearEquiv.toModuleIso).hom)) ≫
        (Functor.Monoidal.μIso (tilde.functor A) (N₀.exteriorPower d) _).hom) =
      (𝟙 (tilde (M₀.exteriorPower d)) ⊗ₘ
          (((ihom (tilde (M₁.exteriorPower (d - 1)))).mapIso
              (Functor.Monoidal.εIso (tilde.functor A)) ≪≫
            (TauCeti.AlgebraicGeometry.tildeIhomIso (M₁.exteriorPower (d - 1))).symm.app
              (𝟙_ (ModuleCat A)) ≪≫
            (tilde.functor A).mapIso ModuleCat.homLinearEquiv.toModuleIso).hom)) ≫
        (((tilde.functor A).map (u₀.toLinearEquiv.exteriorPower d).toModuleIso.hom ⊗ₘ
            (tilde.functor A).map ((u₁.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap).toModuleIso.hom) ≫
          (Functor.Monoidal.μIso (tilde.functor A) (ModuleCat.of A (⋀[A]^d N₀))
            (ModuleCat.of A (Module.Dual A (⋀[A]^(d - 1) N₁)))).hom))
    erw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, heDual,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
    rfl
  erw [Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc]
  erw [congrArg (fun t => (affineLocalDeterminantIdentification p i d inferInstance hd hi hE f
    (tilde (M₀.exteriorPower d)) (tilde (M₁.exteriorPower (d - 1)))
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f d).app E₀) ≪≫
      (SheafOfModules.exteriorPower (Spec A).sheaf d).mapIso e₀ ≪≫
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso d M₀).symm)
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f (d - 1)).app E₁) ≪≫
      (SheafOfModules.exteriorPower (Spec A).sheaf (d - 1)).mapIso e₁ ≪≫
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (d - 1) M₁).symm)) ≪≫ t) hrest]
  rfl

/-- The unfolded form of `affineLocalDeterminantTildeIso`: the affine local
determinant identification at the exterior-power factors of the two chart
modules, followed by the tensor product of the identity on the first factor
with the dual identification of the second factor (built from the unit
comparison of the associated-sheaf functor, the internal-Hom comparison of
`tilde`, and the identification of module homs into the unit with the dual
module), followed by the tensor comparison of the associated-sheaf functor. -/
theorem affineLocalDeterminantTildeIso_eq {S W P : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.SmoothOfRelativeDimension d p]
    (hd : 1 ≤ d)
    (hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    {A : CommRingCat.{u}} (f : Spec A ⟶ W) [Flat f]
    (M₀ M₁ : ModuleCat.{u} A)
    [Module.FinitePresentation A (M₁.exteriorPower (d - 1))] :
    letI : IsClosedImmersion i := hi.1
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let E₀ := (Scheme.Modules.pullback i).obj Ω
    let E₁ : Scheme.Modules _ := i.conormal.obj
    let D := (SheafOfModules.exteriorPower W.sheaf d).obj E₀
    let C := (SheafOfModules.exteriorPower W.sheaf (d - 1)).obj E₁
    ∀ [E₀.IsQuasicoherent] [E₁.IsQuasicoherent] [D.IsQuasicoherent] [C.IsFinitePresentation]
      (e₀ : (Scheme.Modules.pullback f).obj E₀ ≅ tilde M₀)
      (e₁ : (Scheme.Modules.pullback f).obj E₁ ≅ tilde M₁),
    HodgeAtoms.affineLocalDeterminantTildeIso p i d hi hd hE f M₀ M₁ e₀ e₁ =
      HodgeAtoms.affineLocalDeterminantIdentification p i d inferInstance hd hi hE f
        (tilde (M₀.exteriorPower d)) (tilde (M₁.exteriorPower (d - 1)))
        (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f d).app E₀) ≪≫
          (SheafOfModules.exteriorPower (Spec A).sheaf d).mapIso e₀ ≪≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso d M₀).symm)
        (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f (d - 1)).app E₁) ≪≫
          (SheafOfModules.exteriorPower (Spec A).sheaf (d - 1)).mapIso e₁ ≪≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (d - 1) M₁).symm) ≪≫
      MonoidalCategory.tensorIso (Iso.refl _)
        ((ihom (tilde (M₁.exteriorPower (d - 1)))).mapIso
            (CategoryTheory.Functor.Monoidal.εIso (tilde.functor A)) ≪≫
          (TauCeti.AlgebraicGeometry.tildeIhomIso (M₁.exteriorPower (d - 1))).symm.app
            (𝟙_ (ModuleCat A)) ≪≫
          (tilde.functor A).mapIso
            (ModuleCat.homLinearEquiv (R := A) (S := A) (M := M₁.exteriorPower (d - 1))
              (N := 𝟙_ (ModuleCat A))).toModuleIso) ≪≫
      CategoryTheory.Functor.Monoidal.μIso (tilde.functor A) (M₀.exteriorPower d)
        (ModuleCat.of A (Module.Dual A (⋀[A]^(d - 1) M₁))) := by
  intro α Ω E₀ E₁ D C _ _ _ _ e₀ e₁
  unfold HodgeAtoms.affineLocalDeterminantTildeIso
  dsimp only
  rfl

end HodgeAtoms
