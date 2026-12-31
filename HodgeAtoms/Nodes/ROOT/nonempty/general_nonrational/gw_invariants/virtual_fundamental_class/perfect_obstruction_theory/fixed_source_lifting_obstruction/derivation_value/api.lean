module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
  (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))

/-- The derivation value is evaluation of the internal-Hom section at the
identity chart restriction, applied to the pulled-back universal differential. -/
theorem derivationValue_eq_ihomObjEquiv
    {S T Y : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map b)
    (J : T.Modules) (hJ : J.IsQuasicoherent) (A : Charts X) :
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨_, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let Mcoef : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      coefficientSheaf q b J hJ X (π ≫ AlgSpace.ofScheme.map b) π rfl f hf
    let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X Y f Ω
        (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let K : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X T π J hJ
    ∀ (D : Mcoef.val.obj (op A)) (U : Y.Opens) (hU : ⊤ ≤ fA ⁻¹ᵁ U) (a : Γ(Y, U)),
      let dx := ((Scheme.Modules.pullback fA).obj Ω).val.map (homOfLE hU).op
        (((Scheme.Modules.pullbackPushforwardAdjunction fA).unit.app Ω).app U
          ((HodgeAtoms.schemeDifferentialPair q).2.d a))
      derivationValue q b X π f hf J hJ A D U hU a =
        ((SheafOfModules.ihomObjEquiv (R := OS) N K A D).val.app
          (op (Over.mk (𝟙 A))) (ULift.up dx)).down := by
  intro OS Mcoef fA Ω N K D U hU a dx
  have hev := congrArg ULift.down
    (SheafOfModules.ihom_ev_app_tmul (R := OS) N K A (ULift.up dx) D)
  have hμ0 := TauCeti.SheafOfModules.forget_μ (R := OS) N ((ihom N).obj K)
  have hunit := TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app OS
    (N.val ⊗ Mcoef.val)
  have hμ : (PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf OS).obj)).unit.app
        (N.val ⊗ Mcoef.val) ≫
      ((N.tensorUnderlyingIso Mcoef).inv ≫ (ihom.ev N).app K).val =
      Functor.LaxMonoidal.μ (SheafOfModules.forget
        (TauCeti.SheafOfModules.ringCatSheaf OS)) N Mcoef ≫
        ((ihom.ev N).app K).val := by
    rw [← hunit]
    erw [hμ0]
    simp only [SheafOfModules.forget_map]
    rfl
  have hval : derivationValue q b X π f hf J hJ A D U hU a =
      (show ULift.{u + 1} Γ((Scheme.Modules.pullback
          (schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom))).obj J, ⊤) from
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf OS).obj)).unit.app
            (N.val ⊗ Mcoef.val) ≫
          ((N.tensorUnderlyingIso Mcoef).inv ≫ (ihom.ev N).app K).val).app
            (op A)).hom (TensorProduct.tmul _ (ULift.up dx) D)).down := rfl
  rw [hval, hμ]
  exact hev

end HodgeAtoms.Stack
