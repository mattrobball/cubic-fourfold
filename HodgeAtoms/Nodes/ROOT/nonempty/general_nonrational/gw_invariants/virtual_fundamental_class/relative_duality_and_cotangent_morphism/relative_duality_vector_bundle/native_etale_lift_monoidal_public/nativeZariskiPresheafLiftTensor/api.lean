module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

/-- Pointwise formula for the canonical presheaf-level tensor comparison of the native Zariski
lift: on a pure tensor of universe lifts of sections `x` and `y` over `U`, it is the lift of
the forgetful tensor comparison `μ` at the corresponding native open. -/
theorem nativeZariskiPresheafLiftTensor_app {T : Scheme.{u}} (M N : T.Modules)
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (x : M.val.presheaf.obj (AsSmall.equiv.inverse.op.obj U))
    (y : N.val.presheaf.obj (AsSmall.equiv.inverse.op.obj U)) :
    (nativeZariskiPresheafLiftTensor T M N).app U
        (ULift.up x ⊗ₜ[(zariskiLiftedCommRingSheaf.{u, u + 1} T).1.obj.obj U] ULift.up y) =
      ULift.up ((Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) M N).app
        (AsSmall.equiv.inverse.op.obj U) (x ⊗ₜ[T.sheaf.obj.obj
          (AsSmall.equiv.inverse.op.obj U)] y)) := by
  rfl

/-- The sheaf-level tensor comparison of the native Zariski module lift is the composite of
the monoidal sheafification tensorator with the sheafification of
`nativeZariskiPresheafLiftTensor`. -/
theorem nativeZariskiModuleLiftTensor_eq {T : Scheme.{u}} (M N : T.Modules) :
    nativeZariskiModuleLiftTensor T M N =
      Functor.LaxMonoidal.μ (PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj))
          ((nativeZariskiPresheafLift T).obj M) ((nativeZariskiPresheafLift T).obj N) ≫
        (PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj)).map
          (nativeZariskiPresheafLiftTensor T M N) := by
  rfl

/-- The canonical presheaf-level tensor comparison of the native Zariski lift commutes with
the braiding of modules. -/
theorem nativeZariskiPresheafLiftTensor_braided {T : Scheme.{u}} (M N : T.Modules) :
    nativeZariskiPresheafLiftTensor T M N ≫
        (nativeZariskiPresheafLift T).map (β_ M N).hom =
      (β_ ((nativeZariskiPresheafLift T).obj M)
        ((nativeZariskiPresheafLift T).obj N)).hom ≫
        nativeZariskiPresheafLiftTensor T N M := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let PF := nativeZariskiPresheafLift T
  letI := TauCeti.SheafOfModules.forgetLaxBraided T.sheaf
  have hPmap : ∀ {X Y : T.Modules} (h : X ⟶ Y) (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (z : X.val.presheaf.obj (e.inverse.op.obj U)),
      (PF.map h).app U (ULift.up z) = ULift.up (h.val.app (e.inverse.op.obj U) z) := by
    intro X Y h U z
    rfl
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine TensorProduct.inductionOn (R := (R.obj.obj U)) x ?_ ?_
  · intro a b
    induction a with
    | up a =>
      induction b with
      | up b =>
        let U₀ : T.Opensᵒᵖ := e.inverse.op.obj U
        have hμ := Functor.LaxBraided.braided
          (F := SheafOfModules.forget T.ringCatSheaf) M N
        have h1 := congrArg (fun φ => (φ.app U₀).hom
          (a ⊗ₜ[T.sheaf.obj.obj U₀] b)) hμ
        letI (A : PresheafOfModules (ringCatSheaf R).obj)
            (V : (AsSmall.{u + 1} T.Opens)ᵒᵖ) :
            Module (R.obj.obj V) (A.obj V) := (A.obj V).isModule
        have h2 : ∀ (m : ((PF).obj M).obj U) (n : ((PF).obj N).obj U),
            (β_ ((PF).obj M) ((PF).obj N)).hom.app U
              (m ⊗ₜ[R.obj.obj U] n) = n ⊗ₜ[R.obj.obj U] m := by
          intro m n
          exact ModuleCat.MonoidalCategory.braiding_hom_apply
            (R := R.obj.obj U) m n
        rw [PresheafOfModules.comp_app, PresheafOfModules.comp_app]
        change ((PF).map (β_ M N).hom).app U
            ((nativeZariskiPresheafLiftTensor T M N).app U
              (ULift.up.{u + 1, u} a ⊗ₜ[R.obj.obj U] ULift.up.{u + 1, u} b)) =
          (nativeZariskiPresheafLiftTensor T N M).app U
            (((β_ ((PF).obj M) ((PF).obj N)).hom).app U
              (ULift.up.{u + 1, u} a ⊗ₜ[R.obj.obj U] ULift.up.{u + 1, u} b))
        rw [nativeZariskiPresheafLiftTensor_app (T := T) M N U a b]
        change ULift.up ((β_ M N).hom.val.app U₀
            ((Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) M N).app U₀
              (a ⊗ₜ[T.sheaf.obj.obj U₀] b))) =
          (nativeZariskiPresheafLiftTensor T N M).app U
            (((β_ ((PF).obj M) ((PF).obj N)).hom).app U
              (ULift.up.{u + 1, u} a ⊗ₜ[R.obj.obj U] ULift.up.{u + 1, u} b))
        have harg : ((β_ ((PF).obj M) ((PF).obj N)).hom.app U)
            ({ down := a } ⊗ₜ[R.obj.obj U] { down := b }) =
            { down := b } ⊗ₜ[R.obj.obj U] { down := a } :=
          h2 { down := a } { down := b }
        rw [harg]
        rw [nativeZariskiPresheafLiftTensor_app (T := T) N M U b a]
        exact congrArg ULift.up h1
  · intro x y hx hy
    exact (map_add _ x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- The canonical tensor comparison of the native Zariski module lift commutes with the
braiding of sheaves of modules. -/
theorem nativeZariskiModuleLiftTensor_braided {T : Scheme.{u}} (M N : T.Modules) :
    nativeZariskiModuleLiftTensor T M N ≫
        (nativeZariskiModuleLift T).map (β_ M N).hom =
      (β_ ((nativeZariskiModuleLift T).obj M)
        ((nativeZariskiModuleLift T).obj N)).hom ≫
        nativeZariskiModuleLiftTensor T N M := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let sh := PresheafOfModules.sheafification
    (𝟙 (ringCatSheaf R).obj)
  letI : sh.Monoidal := inferInstance
  letI : sh.Braided := inferInstance
  rw [nativeZariskiModuleLiftTensor_eq (T := T) M N,
    nativeZariskiModuleLiftTensor_eq (T := T) N M]
  have hs := nativeZariskiPresheafLiftTensor_braided (T := T) M N
  change (Functor.LaxMonoidal.μ sh ((nativeZariskiPresheafLift T).obj M)
        ((nativeZariskiPresheafLift T).obj N) ≫
      sh.map (nativeZariskiPresheafLiftTensor T M N)) ≫
      sh.map ((nativeZariskiPresheafLift T).map (β_ M N).hom) =
    (β_ (sh.obj ((nativeZariskiPresheafLift T).obj M))
        (sh.obj ((nativeZariskiPresheafLift T).obj N))).hom ≫
      (Functor.LaxMonoidal.μ sh ((nativeZariskiPresheafLift T).obj N)
        ((nativeZariskiPresheafLift T).obj M) ≫
        sh.map (nativeZariskiPresheafLiftTensor T N M))
  rw [Category.assoc, ← Functor.map_comp, hs, Functor.map_comp, ← Category.assoc]
  rw [Functor.LaxBraided.braided (F := sh)
    ((nativeZariskiPresheafLift T).obj M)
    ((nativeZariskiPresheafLift T).obj N)]
  rw [Category.assoc]

end HodgeAtoms
