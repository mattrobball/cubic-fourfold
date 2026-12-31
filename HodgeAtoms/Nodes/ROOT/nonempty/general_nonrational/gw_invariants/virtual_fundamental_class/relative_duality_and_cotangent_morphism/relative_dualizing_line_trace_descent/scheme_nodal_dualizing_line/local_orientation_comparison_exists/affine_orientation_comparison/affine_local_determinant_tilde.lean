module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.InternalHom

public section

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory TensorProduct

universe u

set_option maxHeartbeats 800000 in
/-- The usual affine presentation of the pulled-back actual local line, from
the term identifications of the chosen chart. The ambient morphism is smooth
of relative dimension `d ≥ 1`, and the conormal sheaf is locally free of rank `d - 1`. -/
@[blueprint "affine_local_determinant_tilde"]
noncomputable def HodgeAtoms.affineLocalDeterminantTildeIso
    {S W P : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.SmoothOfRelativeDimension d p]
    (_hd : 1 ≤ d)
    (_hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    {A : CommRingCat.{u}} (f : Spec A ⟶ W) [Flat f]
    (M₀ M₁ : ModuleCat.{u} A) [Module.FinitePresentation A (M₁.exteriorPower (d - 1))] :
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
      (_ : (Scheme.Modules.pullback f).obj E₀ ≅ tilde M₀)
      (_ : (Scheme.Modules.pullback f).obj E₁ ≅ tilde M₁),
      (Scheme.Modules.pullback f).obj (HodgeAtoms.localDeterminantLine p i d inferInstance _hd hi _hE) ≅
        tilde (ModuleCat.of A
          ((⋀[A]^d M₀) ⊗[A] Module.Dual A (⋀[A]^(d - 1) M₁))) := by
  intro α Ω E₀ E₁ D C _ _ _ _ e₀ e₁
  let F := Scheme.Modules.pullback f
  let detFactorIso (n : ℕ) (E : W.Modules) [E.IsQuasicoherent]
      (M : ModuleCat.{u} A) (e : F.obj E ≅ tilde M) :
      F.obj (((SheafOfModules.exteriorPower W.sheaf n).obj E)) ≅ tilde (M.exteriorPower n) := by
    let cmp := (Scheme.Modules.pullbackExteriorPowerComparison f n).app E
    let hcmp : IsIso cmp := inferInstance
    let w := @asIso _ _ _ _ cmp hcmp
    exact w ≪≫ (SheafOfModules.exteriorPower (Spec A).sheaf n).mapIso e ≪≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := A) n M).symm
  let a₀ := detFactorIso d E₀ M₀ e₀
  let a₁ := detFactorIso (d - 1) E₁ M₁ e₁
  let L₀ := M₀.exteriorPower d
  let L₁ := M₁.exteriorPower (d - 1)
  let T := tilde.functor A
  let eDual : (ihom (tilde L₁)).obj (𝟙_ (Spec A).Modules) ≅
      tilde (ModuleCat.of A (Module.Dual A L₁)) :=
    (ihom (tilde L₁)).mapIso (Functor.Monoidal.εIso T) ≪≫
      (TauCeti.AlgebraicGeometry.tildeIhomIso (R := A) L₁).symm.app (𝟙_ (ModuleCat A)) ≪≫
      T.mapIso (ModuleCat.homLinearEquiv (R := A) (S := A) (M := L₁) (N := 𝟙_ (ModuleCat A))).toModuleIso
  exact HodgeAtoms.affineLocalDeterminantIdentification p i d inferInstance _hd hi _hE
    f (tilde L₀) (tilde L₁) a₀ a₁ ≪≫
    MonoidalCategory.tensorIso (Iso.refl _) eDual ≪≫ Functor.Monoidal.μIso T _ _
