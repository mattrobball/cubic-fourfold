module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.NativeZariskiLiftMonoidal
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SectionwiseLocallyQuasiIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos
import StacksFrontier.CategoryTheory.Triangulated.CoproductComparison
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.MixedTensorRingULift

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1



/-- On sections, lift the canonical bilinear map into the sheafified Zariski tensor
product from `T.Modules` to the universe-lifted Zariski presheaf category. -/
def nativeZariskiPresheafLiftTensor.{u} (T : Scheme.{u}) (M N : T.Modules) :
    (nativeZariskiPresheafLift T).obj M ⊗ (nativeZariskiPresheafLift T).obj N ⟶
      (nativeZariskiPresheafLift T).obj (M ⊗ N) := by
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  letI := TauCeti.SheafOfModules.forgetLaxMonoidal T.sheaf
  let η : M.val ⊗ N.val ⟶ (M ⊗ N).val :=
    Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) M N
  let app (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ) :
      ((nativeZariskiPresheafLift T).obj M ⊗ (nativeZariskiPresheafLift T).obj N).obj U ⟶
        ((nativeZariskiPresheafLift T).obj (M ⊗ N)).obj U := by
    let U₀ := e.inverse.op.obj U
    letI : Module (T.sheaf.obj.obj U₀) (M.val.obj U₀) := (M.val.obj U₀).isModule
    letI : Module (T.sheaf.obj.obj U₀) (N.val.obj U₀) := (N.val.obj U₀).isModule
    letI : Module (T.sheaf.obj.obj U₀) ((M ⊗ N).val.obj U₀) := ((M ⊗ N).val.obj U₀).isModule
    letI : Module (ULift.{u + 1} (T.sheaf.obj.obj U₀)) (ULift.{u + 1} (M.val.obj U₀)) :=
      Module.compHom _ ULift.ringEquiv.toRingHom
    letI : Module (ULift.{u + 1} (T.sheaf.obj.obj U₀)) (ULift.{u + 1} (N.val.obj U₀)) :=
      Module.compHom _ ULift.ringEquiv.toRingHom
    letI : Module (ULift.{u + 1} (T.sheaf.obj.obj U₀)) (ULift.{u + 1} ((M ⊗ N).val.obj U₀)) :=
      Module.compHom _ ULift.ringEquiv.toRingHom
    change ModuleCat.of (ULift.{u + 1} (T.sheaf.obj.obj U₀))
        (TensorProduct (ULift.{u + 1} (T.sheaf.obj.obj U₀))
          (ULift.{u + 1} (M.val.obj U₀)) (ULift.{u + 1} (N.val.obj U₀))) ⟶
      ModuleCat.of (ULift.{u + 1} (T.sheaf.obj.obj U₀)) (ULift.{u + 1} ((M ⊗ N).val.obj U₀))
    let f₀ : TensorProduct (T.sheaf.obj.obj U₀) (M.val.obj U₀) (N.val.obj U₀) →ₗ[T.sheaf.obj.obj U₀]
        (M ⊗ N).val.obj U₀ := (η.app U₀).hom
    exact ModuleCat.ofHom (uliftTensorMap f₀)
  refine { app := app, naturality := ?_ }
  intro U V f
  let Rcomm := (zariskiLiftedCommRingSheaf.{u,u+1} T).1
  let U₀ := e.inverse.op.obj U
  let g₁ := ((nativeZariskiPresheafLift T).obj M ⊗ (nativeZariskiPresheafLift T).obj N).map f ≫
    (ModuleCat.restrictScalars (RingCat.Hom.hom ((ringCatSheaf Rcomm).obj.map f))).map (app V)
  let g₂ := app U ≫ ((nativeZariskiPresheafLift T).obj (M ⊗ N)).map f
  change g₁ = g₂
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine TensorProduct.inductionOn (R := Rcomm.obj.obj U) x ?_ ?_
  · intro m n
    have hnat := η.naturality (e.inverse.op.map f)
    have h := congrArg (fun φ => (ModuleCat.Hom.hom φ)
      (@TensorProduct.tmul (T.sheaf.obj.obj U₀) _ _ _ _ _
        (M.val.obj U₀).isModule (N.val.obj U₀).isModule m.down n.down)) hnat
    exact congrArg ULift.up h
  · intro x y hx hy
    exact (g₁.hom.map_add' x y).trans ((congrArg₂ (· + ·) hx hy).trans (g₂.hom.map_add' x y).symm)

/-- The canonical sheaf-level tensor comparison for `nativeZariskiModuleLift T`,
formed from `nativeZariskiPresheafLiftTensor T` and the monoidal sheafification functor. -/
def nativeZariskiModuleLiftTensor.{u} (T : Scheme.{u}) (M N : T.Modules) :
    (nativeZariskiModuleLift T).obj M ⊗ (nativeZariskiModuleLift T).obj N ⟶
      (nativeZariskiModuleLift T).obj (M ⊗ N) := by
  let R := (zariskiLiftedCommRingSheaf.{u,u+1} T).1
  letI := TauCeti.SheafOfModules.sheafificationMonoidal R
  exact Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
      ((nativeZariskiPresheafLift T).obj M) ((nativeZariskiPresheafLift T).obj N) ≫
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
      (nativeZariskiPresheafLiftTensor T M N)

/-- Naturality of the canonical tensor comparison for `nativeZariskiModuleLift T` in both
arguments. -/
theorem nativeZariskiModuleLiftTensor_naturality.{u} (T : Scheme.{u})
    {M M' N N' : T.Modules} (f : M ⟶ M') (g : N ⟶ N') :
    ((nativeZariskiModuleLift T).map f ⊗ₘ (nativeZariskiModuleLift T).map g) ≫
        nativeZariskiModuleLiftTensor T M' N' =
      nativeZariskiModuleLiftTensor T M N ≫ (nativeZariskiModuleLift T).map (f ⊗ₘ g) := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  letI := TauCeti.SheafOfModules.sheafificationMonoidal R
  have hP : ((nativeZariskiPresheafLift T).map f ⊗ₘ (nativeZariskiPresheafLift T).map g) ≫
        nativeZariskiPresheafLiftTensor T M' N' =
      nativeZariskiPresheafLiftTensor T M N ≫ (nativeZariskiPresheafLift T).map (f ⊗ₘ g) := by
    let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
    letI := TauCeti.SheafOfModules.forgetLaxMonoidal T.sheaf
    have hη := Functor.LaxMonoidal.μ_natural (SheafOfModules.forget T.ringCatSheaf) f g
    apply PresheafOfModules.hom_ext
    intro U
    let g₁ := (((nativeZariskiPresheafLift T).map f ⊗ₘ (nativeZariskiPresheafLift T).map g) ≫
      nativeZariskiPresheafLiftTensor T M' N').app U
    let g₂ := (nativeZariskiPresheafLiftTensor T M N ≫
      (nativeZariskiPresheafLift T).map (f ⊗ₘ g)).app U
    change g₁ = g₂
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let Rcomm := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    refine TensorProduct.inductionOn (R := Rcomm.obj.obj U) x ?_ ?_
    · intro a b
      let U₀ := e.inverse.op.obj U
      have h := congrArg (fun φ => (φ.app U₀).hom
        (@TensorProduct.tmul (T.sheaf.obj.obj U₀) _ _ _ _ _
          (M.val.obj U₀).isModule (N.val.obj U₀).isModule a.down b.down)) hη
      exact congrArg ULift.up h
    · intro x y hx hy
      exact (g₁.hom.map_add' x y).trans ((congrArg₂ (· + ·) hx hy).trans (g₂.hom.map_add' x y).symm)
  have hμ := Functor.LaxMonoidal.μ_natural
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
    ((nativeZariskiPresheafLift T).map f) ((nativeZariskiPresheafLift T).map g)
  change ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((nativeZariskiPresheafLift T).map f) ⊗ₘ
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((nativeZariskiPresheafLift T).map g)) ≫
      (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
          ((nativeZariskiPresheafLift T).obj M') ((nativeZariskiPresheafLift T).obj N') ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (nativeZariskiPresheafLiftTensor T M' N')) =
    (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
        ((nativeZariskiPresheafLift T).obj M) ((nativeZariskiPresheafLift T).obj N) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (nativeZariskiPresheafLiftTensor T M N)) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((nativeZariskiPresheafLift T).map (f ⊗ₘ g))
  rw [← Category.assoc, hμ, Category.assoc, ← Functor.map_comp, hP, Functor.map_comp,
    ← Category.assoc]

/-- Associativity of the canonical tensor comparison for `nativeZariskiModuleLift T`. -/
theorem nativeZariskiModuleLiftTensor_associativity.{u} (T : Scheme.{u}) (M N P : T.Modules) :
    (nativeZariskiModuleLiftTensor T M N ▷ (nativeZariskiModuleLift T).obj P) ≫
        nativeZariskiModuleLiftTensor T (M ⊗ N) P ≫
          (nativeZariskiModuleLift T).map (α_ M N P).hom =
      (α_ ((nativeZariskiModuleLift T).obj M) ((nativeZariskiModuleLift T).obj N)
          ((nativeZariskiModuleLift T).obj P)).hom ≫
        ((nativeZariskiModuleLift T).obj M ◁ nativeZariskiModuleLiftTensor T N P) ≫
          nativeZariskiModuleLiftTensor T M (N ⊗ P) := by
  have hP : (nativeZariskiPresheafLiftTensor T M N ▷ (nativeZariskiPresheafLift T).obj P) ≫
        nativeZariskiPresheafLiftTensor T (M ⊗ N) P ≫
          (nativeZariskiPresheafLift T).map (α_ M N P).hom =
      (α_ ((nativeZariskiPresheafLift T).obj M) ((nativeZariskiPresheafLift T).obj N)
          ((nativeZariskiPresheafLift T).obj P)).hom ≫
        ((nativeZariskiPresheafLift T).obj M ◁ nativeZariskiPresheafLiftTensor T N P) ≫
          nativeZariskiPresheafLiftTensor T M (N ⊗ P) := by
    let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
    letI := TauCeti.SheafOfModules.forgetLaxMonoidal T.sheaf
    have hassoc := Functor.LaxMonoidal.associativity (SheafOfModules.forget T.ringCatSheaf) M N P
    apply PresheafOfModules.hom_ext
    intro U
    let g₁ := ((nativeZariskiPresheafLiftTensor T M N ▷ (nativeZariskiPresheafLift T).obj P) ≫
      nativeZariskiPresheafLiftTensor T (M ⊗ N) P ≫
        (nativeZariskiPresheafLift T).map (α_ M N P).hom).app U
    let g₂ := ((α_ ((nativeZariskiPresheafLift T).obj M) ((nativeZariskiPresheafLift T).obj N)
        ((nativeZariskiPresheafLift T).obj P)).hom ≫
      ((nativeZariskiPresheafLift T).obj M ◁ nativeZariskiPresheafLiftTensor T N P) ≫
        nativeZariskiPresheafLiftTensor T M (N ⊗ P)).app U
    change g₁ = g₂
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let Rcomm := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    refine TensorProduct.inductionOn (R := Rcomm.obj.obj U) x ?_ ?_
    · intro a c
      refine TensorProduct.inductionOn (R := Rcomm.obj.obj U) a ?_ ?_
      · intro b d
        let U₀ := e.inverse.op.obj U
        have h := congrArg (fun φ => (φ.app U₀).hom
          (((@TensorProduct.tmul (T.sheaf.obj.obj U₀) _ _ _ _ _
            (M.val.obj U₀).isModule (N.val.obj U₀).isModule b.down d.down))
            ⊗ₜ[T.sheaf.obj.obj U₀] c.down)) hassoc
        exact congrArg ULift.up h
      · intro x y hx hy
        have hadd : (x + y) ⊗ₜ[Rcomm.obj.obj U] c =
            x ⊗ₜ[Rcomm.obj.obj U] c + y ⊗ₜ[Rcomm.obj.obj U] c :=
          TensorProduct.add_tmul x y c
        exact (congrArg g₁.hom hadd).trans ((g₁.hom.map_add' _ _).trans
          ((congrArg₂ (· + ·) hx hy).trans ((g₂.hom.map_add' _ _).symm.trans
            (congrArg g₂.hom hadd.symm))))
    · intro x y hx hy
      exact (g₁.hom.map_add' x y).trans ((congrArg₂ (· + ·) hx hy).trans (g₂.hom.map_add' x y).symm)
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  letI := TauCeti.SheafOfModules.sheafificationMonoidal R
  have hSmap : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (nativeZariskiPresheafLiftTensor T M N ▷ (nativeZariskiPresheafLift T).obj P) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (nativeZariskiPresheafLiftTensor T (M ⊗ N) P) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((nativeZariskiPresheafLift T).map (α_ M N P).hom) =
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (α_ ((nativeZariskiPresheafLift T).obj M) ((nativeZariskiPresheafLift T).obj N)
          ((nativeZariskiPresheafLift T).obj P)).hom ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((nativeZariskiPresheafLift T).obj M ◁ nativeZariskiPresheafLiftTensor T N P) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (nativeZariskiPresheafLiftTensor T M (N ⊗ P)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hP, Functor.map_comp, Functor.map_comp]
  change ((Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
        ((nativeZariskiPresheafLift T).obj M) ((nativeZariskiPresheafLift T).obj N) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (nativeZariskiPresheafLiftTensor T M N)) ▷
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
        ((nativeZariskiPresheafLift T).obj P)) ≫
    (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
        ((nativeZariskiPresheafLift T).obj (M ⊗ N)) ((nativeZariskiPresheafLift T).obj P) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (nativeZariskiPresheafLiftTensor T (M ⊗ N) P)) ≫
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
      ((nativeZariskiPresheafLift T).map (α_ M N P).hom) =
  (α_ ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
        ((nativeZariskiPresheafLift T).obj M))
      ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
        ((nativeZariskiPresheafLift T).obj N))
      ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
        ((nativeZariskiPresheafLift T).obj P))).hom ≫
    ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
        ((nativeZariskiPresheafLift T).obj M) ◁
      (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
          ((nativeZariskiPresheafLift T).obj N) ((nativeZariskiPresheafLift T).obj P) ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (nativeZariskiPresheafLiftTensor T N P))) ≫
    (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
        ((nativeZariskiPresheafLift T).obj M) ((nativeZariskiPresheafLift T).obj (N ⊗ P)) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (nativeZariskiPresheafLiftTensor T M (N ⊗ P)))
  simp only [Category.assoc]
  rw [MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, hSmap,
    Functor.LaxMonoidal.associativity_assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc]

/-- Both unit laws for the canonical tensor comparison
`nativeZariskiModuleLiftTensor T`, with unit given by the inverse of
`TauCeti.SheafOfModules.sheafificationUnitIso`. -/
theorem nativeZariskiModuleLiftTensor_unitors.{u} (T : Scheme.{u}) (M : T.Modules) :
    (((TauCeti.SheafOfModules.sheafificationUnitIso
        (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).inv ▷
      (nativeZariskiModuleLift T).obj M) ≫
        nativeZariskiModuleLiftTensor T (𝟙_ T.Modules) M ≫
          (nativeZariskiModuleLift T).map (λ_ M).hom =
      (λ_ ((nativeZariskiModuleLift T).obj M)).hom) ∧
    (((nativeZariskiModuleLift T).obj M ◁
        (TauCeti.SheafOfModules.sheafificationUnitIso
          (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).inv) ≫
        nativeZariskiModuleLiftTensor T M (𝟙_ T.Modules) ≫
          (nativeZariskiModuleLift T).map (ρ_ M).hom =
      (ρ_ ((nativeZariskiModuleLift T).obj M)).hom) := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  letI := TauCeti.SheafOfModules.sheafificationMonoidal R
  have hPL : nativeZariskiPresheafLiftTensor T (𝟙_ T.Modules) M ≫
        (nativeZariskiPresheafLift T).map (λ_ M).hom =
      (λ_ ((nativeZariskiPresheafLift T).obj M)).hom := by
    letI := TauCeti.SheafOfModules.forgetLaxMonoidal T.sheaf
    have hforget := Functor.LaxMonoidal.left_unitality
      (SheafOfModules.forget T.ringCatSheaf) M
    simp only [TauCeti.SheafOfModules.forget_ε] at hforget
    apply PresheafOfModules.hom_ext
    intro U
    let g₁ := (nativeZariskiPresheafLiftTensor T (𝟙_ T.Modules) M ≫
      (nativeZariskiPresheafLift T).map (λ_ M).hom).app U
    let g₂ := ((λ_ ((nativeZariskiPresheafLift T).obj M)).hom).app U
    change g₁ = g₂
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let Rcomm := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    refine TensorProduct.inductionOn (R := Rcomm.obj.obj U) x ?_ ?_
    · intro a b
      let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
      let U₀ := e.inverse.op.obj U
      have h := congrArg (fun φ => (φ.app U₀).hom
        (@TensorProduct.tmul (T.sheaf.obj.obj U₀) _ _ _ _ _
          ((𝟙_ T.Modules).val.obj U₀).isModule (M.val.obj U₀).isModule a.down b.down)) hforget
      exact congrArg ULift.up h.symm
    · intro x y hx hy
      exact (g₁.hom.map_add' x y).trans ((congrArg₂ (· + ·) hx hy).trans (g₂.hom.map_add' x y).symm)
  have hPR : nativeZariskiPresheafLiftTensor T M (𝟙_ T.Modules) ≫
        (nativeZariskiPresheafLift T).map (ρ_ M).hom =
      (ρ_ ((nativeZariskiPresheafLift T).obj M)).hom := by
    letI := TauCeti.SheafOfModules.forgetLaxMonoidal T.sheaf
    have hforget := Functor.LaxMonoidal.right_unitality
      (SheafOfModules.forget T.ringCatSheaf) M
    simp only [TauCeti.SheafOfModules.forget_ε] at hforget
    apply PresheafOfModules.hom_ext
    intro U
    let g₁ := (nativeZariskiPresheafLiftTensor T M (𝟙_ T.Modules) ≫
      (nativeZariskiPresheafLift T).map (ρ_ M).hom).app U
    let g₂ := ((ρ_ ((nativeZariskiPresheafLift T).obj M)).hom).app U
    change g₁ = g₂
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let Rcomm := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    refine TensorProduct.inductionOn (R := Rcomm.obj.obj U) x ?_ ?_
    · intro b a
      let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
      let U₀ := e.inverse.op.obj U
      have h := congrArg (fun φ => (φ.app U₀).hom
        (@TensorProduct.tmul (T.sheaf.obj.obj U₀) _ _ _ _ _
          (M.val.obj U₀).isModule ((𝟙_ T.Modules).val.obj U₀).isModule b.down a.down)) hforget
      exact congrArg ULift.up h.symm
    · intro x y hx hy
      exact (g₁.hom.map_add' x y).trans ((congrArg₂ (· + ·) hx hy).trans (g₂.hom.map_add' x y).symm)
  have hSleft : (λ_ ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
        ((nativeZariskiPresheafLift T).obj M))).hom =
      (Functor.LaxMonoidal.ε (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)) ▷
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
          ((nativeZariskiPresheafLift T).obj M)) ≫
        Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
          ((nativeZariskiPresheafLift T).obj (𝟙_ T.Modules))
          ((nativeZariskiPresheafLift T).obj M) ≫
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
            (λ_ ((nativeZariskiPresheafLift T).obj M)).hom :=
    Functor.LaxMonoidal.left_unitality _ _
  have hSright : (ρ_ ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
        ((nativeZariskiPresheafLift T).obj M))).hom =
      ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
          ((nativeZariskiPresheafLift T).obj M) ◁
        Functor.LaxMonoidal.ε (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))) ≫
        Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
          ((nativeZariskiPresheafLift T).obj M)
          ((nativeZariskiPresheafLift T).obj (𝟙_ T.Modules)) ≫
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
            (ρ_ ((nativeZariskiPresheafLift T).obj M)).hom :=
    Functor.LaxMonoidal.right_unitality _ _
  have hSmapL : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (nativeZariskiPresheafLiftTensor T (𝟙_ T.Modules) M) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((nativeZariskiPresheafLift T).map (λ_ M).hom) =
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
      (λ_ ((nativeZariskiPresheafLift T).obj M)).hom := by
    rw [← Functor.map_comp, hPL] <;> exact rfl
  have hSmapR : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (nativeZariskiPresheafLiftTensor T M (𝟙_ T.Modules)) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((nativeZariskiPresheafLift T).map (ρ_ M).hom) =
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
      (ρ_ ((nativeZariskiPresheafLift T).obj M)).hom := by
    rw [← Functor.map_comp, hPR] <;> exact rfl
  constructor
  · change ((Functor.LaxMonoidal.ε (PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf R).obj)) ▷
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
          ((nativeZariskiPresheafLift T).obj M)) ≫
      (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
          ((nativeZariskiPresheafLift T).obj (𝟙_ T.Modules))
          ((nativeZariskiPresheafLift T).obj M) ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (nativeZariskiPresheafLiftTensor T (𝟙_ T.Modules) M)) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((nativeZariskiPresheafLift T).map (λ_ M).hom) =
    (λ_ ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
      ((nativeZariskiPresheafLift T).obj M))).hom)
    refine Eq.trans (congrArg₂ CategoryStruct.comp rfl (Category.assoc _ _ _)) ?_
    refine Eq.trans (congrArg₂ CategoryStruct.comp rfl
      (congrArg₂ CategoryStruct.comp rfl hSmapL)) ?_
    exact hSleft.symm
  · change (((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
          ((nativeZariskiPresheafLift T).obj M) ◁
        Functor.LaxMonoidal.ε (PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf R).obj))) ≫
      (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
          ((nativeZariskiPresheafLift T).obj M)
          ((nativeZariskiPresheafLift T).obj (𝟙_ T.Modules)) ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (nativeZariskiPresheafLiftTensor T M (𝟙_ T.Modules))) ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((nativeZariskiPresheafLift T).map (ρ_ M).hom) =
    (ρ_ ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
      ((nativeZariskiPresheafLift T).obj M))).hom)
    refine Eq.trans (congrArg₂ CategoryStruct.comp rfl (Category.assoc _ _ _)) ?_
    refine Eq.trans (congrArg₂ CategoryStruct.comp rfl
      (congrArg₂ CategoryStruct.comp rfl hSmapR)) ?_
    exact hSright.symm

/-- The canonical tensor comparison for `nativeZariskiModuleLift T` is an isomorphism. -/
theorem nativeZariskiModuleLiftTensor_isIso.{u} (T : Scheme.{u}) (M N : T.Modules) :
    IsIso (nativeZariskiModuleLiftTensor T M N) := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  letI := TauCeti.SheafOfModules.sheafificationMonoidal R
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let Jz : GrothendieckTopology (AsSmall.{u + 1} T.Opens) :=
    e.inverse.inducedTopology (Opens.grothendieckTopology T)
  letI := TauCeti.SheafOfModules.forgetLaxMonoidal T.sheaf
  have hηinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology T)
      ((PresheafOfModules.toPresheaf _).map
        (Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) M N)) := by
    have hinj1 : Presheaf.IsLocallyInjective (Opens.grothendieckTopology T)
        ((PresheafOfModules.toPresheaf _).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit.app
            (M.val ⊗ N.val))) := by
      rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app T.sheaf
          (M.val ⊗ N.val)]
      erw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
        (𝟙 (ringCatSheaf T.sheaf).obj) (M.val ⊗ N.val)]
      exact inferInstanceAs (Presheaf.IsLocallyInjective (Opens.grothendieckTopology T)
        (toSheafify (Opens.grothendieckTopology T) (M.val ⊗ N.val).presheaf))
    haveI := hinj1
    rw [TauCeti.SheafOfModules.forget_μ T.sheaf M N]
    change Presheaf.IsLocallyInjective _
      (((PresheafOfModules.toPresheaf _).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit.app
            (M.val ⊗ N.val))) ≫
        ((PresheafOfModules.toPresheaf _).map
          ((SheafOfModules.forget (ringCatSheaf T.sheaf)).map
            (SheafOfModules.tensorUnderlyingIso M N).inv)))
    infer_instance
  have hηsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology T)
      ((PresheafOfModules.toPresheaf _).map
        (Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) M N)) := by
    have hsurj1 : Presheaf.IsLocallySurjective (Opens.grothendieckTopology T)
        ((PresheafOfModules.toPresheaf _).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit.app
            (M.val ⊗ N.val))) := by
      rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app T.sheaf
          (M.val ⊗ N.val)]
      erw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
        (𝟙 (ringCatSheaf T.sheaf).obj) (M.val ⊗ N.val)]
      exact inferInstanceAs (Presheaf.IsLocallySurjective (Opens.grothendieckTopology T)
        (toSheafify (Opens.grothendieckTopology T) (M.val ⊗ N.val).presheaf))
    haveI := hsurj1
    rw [TauCeti.SheafOfModules.forget_μ T.sheaf M N]
    change Presheaf.IsLocallySurjective _
      (((PresheafOfModules.toPresheaf _).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit.app
            (M.val ⊗ N.val))) ≫
        ((PresheafOfModules.toPresheaf _).map
          ((SheafOfModules.forget (ringCatSheaf T.sheaf)).map
            (SheafOfModules.tensorUnderlyingIso M N).inv)))
    infer_instance
  haveI := hηinj
  haveI := hηsurj
  let P1 : (AsSmall.{u + 1} T.Opens)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
    e.inverse.op ⋙ (PresheafOfModules.toPresheaf _).obj (M.val ⊗ N.val) ⋙
      AddCommGrpCat.uliftFunctor.{u + 1, u}
  let aApp : ∀ U : (AsSmall.{u + 1} T.Opens)ᵒᵖ,
      ((PresheafOfModules.toPresheaf _).obj
        ((nativeZariskiPresheafLift T).obj M ⊗ (nativeZariskiPresheafLift T).obj N)).obj U ⟶
        P1.obj U := fun U => by
    let U₀ := e.inverse.op.obj U
    letI : Module (ULift.{u + 1} (T.sheaf.obj.obj U₀))
        (ULift.{u + 1} (M.val.obj U₀)) :=
      Module.compHom _ ULift.ringEquiv.toRingHom
    letI : Module (ULift.{u + 1} (T.sheaf.obj.obj U₀))
        (ULift.{u + 1} (N.val.obj U₀)) :=
      Module.compHom _ ULift.ringEquiv.toRingHom
    change AddCommGrpCat.of
        (TensorProduct (ULift.{u + 1} (T.sheaf.obj.obj U₀))
          (ULift.{u + 1} (M.val.obj U₀)) (ULift.{u + 1} (N.val.obj U₀))) ⟶
      AddCommGrpCat.of (ULift.{u + 1}
        (TensorProduct (T.sheaf.obj.obj U₀) (M.val.obj U₀) (N.val.obj U₀)))
    exact AddCommGrpCat.ofHom
      ((Stacks.TensorProduct.ringULiftEquiv.{u, u, u, u + 1, u + 1}
        (T.sheaf.obj.obj U₀) (M.val.obj U₀) (N.val.obj U₀)).toAddEquiv.toAddMonoidHom)
  let aAdd : (PresheafOfModules.toPresheaf _).obj
        ((nativeZariskiPresheafLift T).obj M ⊗ (nativeZariskiPresheafLift T).obj N) ⟶ P1 :=
    { app := aApp
      naturality := by
        intro U V f
        let g₁ := ((PresheafOfModules.toPresheaf _).obj
            ((nativeZariskiPresheafLift T).obj M ⊗ (nativeZariskiPresheafLift T).obj N)).map f ≫
          aApp V
        let g₂ := aApp U ≫ P1.map f
        apply ConcreteCategory.hom_ext
        intro x
        change g₁ x = g₂ x
        refine TensorProduct.inductionOn (R := R.obj.obj U) x ?_ ?_
        · intro a b
          change ULift.up (@TensorProduct.tmul (T.sheaf.obj.obj (e.inverse.op.obj V)) _ _ _ _ _
              (M.val.obj (e.inverse.op.obj V)).isModule (N.val.obj (e.inverse.op.obj V)).isModule
              (M.val.map (e.inverse.op.map f) a.down) (N.val.map (e.inverse.op.map f) b.down)) =
            ULift.up (@TensorProduct.tmul (T.sheaf.obj.obj (e.inverse.op.obj V)) _ _ _ _ _
              (M.val.obj (e.inverse.op.obj V)).isModule (N.val.obj (e.inverse.op.obj V)).isModule
              (M.val.map (e.inverse.op.map f) a.down) (N.val.map (e.inverse.op.map f) b.down))
          exact rfl
        · intro x y hx hy
          exact (g₁.hom.map_add' x y).trans
            ((congrArg₂ (· + ·) hx hy).trans (g₂.hom.map_add' x y).symm) }
  let bAdd : P1 ⟶ (PresheafOfModules.toPresheaf _).obj
        ((nativeZariskiPresheafLift T).obj (M ⊗ N)) :=
    Functor.whiskerLeft e.inverse.op
      (Functor.whiskerRight
        ((PresheafOfModules.toPresheaf _).map
          (Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) M N))
        AddCommGrpCat.uliftFunctor.{u + 1, u})
  have hfac : (PresheafOfModules.toPresheaf _).map (nativeZariskiPresheafLiftTensor T M N) =
      aAdd ≫ bAdd := by
    ext U x
    let g₁ := ((PresheafOfModules.toPresheaf _).map
      (nativeZariskiPresheafLiftTensor T M N)).app U
    let g₂ := (aAdd ≫ bAdd).app U
    change g₁ x = g₂ x
    refine TensorProduct.inductionOn (R := R.obj.obj U) x ?_ ?_
    · intro a b
      change ULift.up (((Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) M N).app
          (e.inverse.op.obj U)).hom
          (@TensorProduct.tmul (T.sheaf.obj.obj (e.inverse.op.obj U)) _ _ _ _ _
            (M.val.obj (e.inverse.op.obj U)).isModule (N.val.obj (e.inverse.op.obj U)).isModule
            a.down b.down)) =
        ULift.up (((Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) M N).app
          (e.inverse.op.obj U)).hom
          (@TensorProduct.tmul (T.sheaf.obj.obj (e.inverse.op.obj U)) _ _ _ _ _
            (M.val.obj (e.inverse.op.obj U)).isModule (N.val.obj (e.inverse.op.obj U)).isModule
            a.down b.down))
      exact rfl
    · intro x y hx hy
      exact (g₁.hom.map_add' x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (g₂.hom.map_add' x y).symm)
  haveI haInj : Presheaf.IsLocallyInjective Jz aAdd :=
    Presheaf.isLocallyInjective_of_injective Jz aAdd (fun U x y hxy =>
      (Stacks.TensorProduct.ringULiftEquiv.{u, u, u, u + 1, u + 1}
        (T.sheaf.obj.obj (e.inverse.op.obj U)) (M.val.obj (e.inverse.op.obj U))
        (N.val.obj (e.inverse.op.obj U))).injective hxy)
  haveI haSurj : Presheaf.IsLocallySurjective Jz aAdd :=
    Presheaf.isLocallySurjective_of_surjective Jz aAdd (fun U y =>
      (Stacks.TensorProduct.ringULiftEquiv.{u, u, u, u + 1, u + 1}
        (T.sheaf.obj.obj (e.inverse.op.obj U)) (M.val.obj (e.inverse.op.obj U))
        (N.val.obj (e.inverse.op.obj U))).surjective y)
  haveI hbInj : Presheaf.IsLocallyInjective Jz bAdd :=
    Presheaf.isLocallyInjective_whisker Jz (Opens.grothendieckTopology T) e.inverse _
  haveI hbSurj : Presheaf.IsLocallySurjective Jz bAdd :=
    Presheaf.isLocallySurjective_whisker Jz (Opens.grothendieckTopology T) e.inverse _
  have hmap : IsIso ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
      (nativeZariskiPresheafLiftTensor T M N)) := by
    apply Stacks.Root.PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective
    · rw [hfac]; infer_instance
    · rw [hfac]; infer_instance
  haveI := hmap
  change IsIso (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf R).obj))
      ((nativeZariskiPresheafLift T).obj M) ((nativeZariskiPresheafLift T).obj N) ≫
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
      (nativeZariskiPresheafLiftTensor T M N))
  infer_instance

set_option synthInstance.maxSize 512 in
/-- Normalization of the tensorator and unit of `nativeZariskiDerivedLift T` on flat-term
K-flat resolutions to the canonical coefficient-lift tensorator `nativeZariskiModuleLiftTensor`
and unit `TauCeti.SheafOfModules.sheafificationUnitIso`. -/
def IsCanonicalNativeZariskiLiftTensor.{u} (T : Scheme.{u})
    (m : NativeZariskiLiftMonoidal T) : Prop := by
  letI := zariskiHasDerivedCategory T
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let Mz := SheafOfModules.{u + 1} (ringCatSheaf R)
  let F := nativeZariskiModuleLift T
  let hExact := private_decl% (nativeZariskiModuleLift_exact T)
  letI := hExact.1
  letI := hExact.2.1
  letI := hExact.2.2
  let P : CochainComplex T.Modules ℤ ⥤ CochainComplex Mz ℤ :=
    F.mapHomologicalComplex (ComplexShape.up ℤ)
  letI : MonoidalPreadditive T.Modules := TauCeti.SheafOfModules.monoidalPreadditive T.sheaf
  letI : MonoidalPreadditive Mz := TauCeti.SheafOfModules.monoidalPreadditive R
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory Mz) := derived_monoidal_structure R
  letI : (nativeZariskiDerivedLift T).Monoidal := m
  let isFlatT (K : CochainComplex T.Modules ℤ) : Prop :=
    K.IsKFlat ∧ ∀ i, _root_.Flat.{u} T.sheaf (K.X i)
  let isFlatZ (K : CochainComplex Mz ℤ) : Prop :=
    K.IsKFlat ∧ ∀ i, _root_.Flat.{u + 1} R (K.X i)
  exact
    ∃ hFlat : ∀ K, isFlatT K → isFlatZ (P.obj K),
      (∀ (K M : CochainComplex T.Modules ℤ) (hK : isFlatT K) (hM : isFlatT M),
        ∃ μKM : HomologicalComplex.tensorObj (P.obj K) (P.obj M) ⟶
            P.obj (HomologicalComplex.tensorObj K M),
          (∀ (p q n : ℤ) (hpq : p + q = n),
            HomologicalComplex.ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫ μKM.f n =
              nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
                F.map (HomologicalComplex.ιTensorObj K M p q n hpq)) ∧
          Functor.LaxMonoidal.μ (nativeZariskiDerivedLift T)
              (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) ≫
            (nativeZariskiDerivedLift T).map (schemeDerivedFlatTensorIso T K M hK hM).hom ≫
            F.mapDerivedCategoryFactors.hom.app (HomologicalComplex.tensorObj K M) =
          (F.mapDerivedCategoryFactors.hom.app K ⊗ₘ F.mapDerivedCategoryFactors.hom.app M) ≫
            (ringedSiteDerivedFlatTensorIso.{u + 1, u + 1} R (P.obj K) (P.obj M)
              (hFlat K hK) (hFlat M hM)).hom ≫
            DerivedCategory.Q.map μKM) ∧
      (∃ ε₀ : HomologicalComplex.tensorUnit Mz (ComplexShape.up ℤ) ⟶
          P.obj (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)),
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ Mz)).inv ≫ ε₀.f 0 =
          (TauCeti.SheafOfModules.sheafificationUnitIso R).inv ≫
            F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ T.Modules)).inv) ∧
        Functor.LaxMonoidal.ε (nativeZariskiDerivedLift T) ≫
            (nativeZariskiDerivedLift T).map (schemeDerivedTensorUnitIso T).hom ≫
            F.mapDerivedCategoryFactors.hom.app
              (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)) =
          (DerivedCategory.quotientCompQhIso Mz).hom.app
              (HomologicalComplex.tensorUnit Mz (ComplexShape.up ℤ)) ≫
            DerivedCategory.Q.map ε₀)



/-- The native Zariski module lift `nativeZariskiModuleLift T` carries a strong monoidal
structure whose tensorator is the canonical comparison `nativeZariskiModuleLiftTensor T` and
whose unit comparison is the inverse of the sheafification unit isomorphism for the lifted
ring sheaf. -/
theorem nativeZariskiModuleLift_monoidal_exists.{u} (T : Scheme.{u}) :
    ∃ m : (nativeZariskiModuleLift T).Monoidal,
      (∀ M N : T.Modules,
        @Functor.LaxMonoidal.μ _ _ _ _ _ _ (nativeZariskiModuleLift T) m.toLaxMonoidal M N =
          nativeZariskiModuleLiftTensor T M N) ∧
      @Functor.LaxMonoidal.ε _ _ _ _ _ _ (nativeZariskiModuleLift T) m.toLaxMonoidal =
        (TauCeti.SheafOfModules.sheafificationUnitIso
          (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).inv := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let core : (nativeZariskiModuleLift T).CoreMonoidal :=
    { εIso := (TauCeti.SheafOfModules.sheafificationUnitIso R).symm
      μIso := fun M N => letI := nativeZariskiModuleLiftTensor_isIso T M N
        asIso (nativeZariskiModuleLiftTensor T M N)
      μIso_hom_natural_left := fun {X Y} f X' => by
        have h := nativeZariskiModuleLiftTensor_naturality T f (𝟙 X')
        simpa using h
      μIso_hom_natural_right := fun {X Y} X' f => by
        have h := nativeZariskiModuleLiftTensor_naturality T (𝟙 X') f
        simpa using h
      associativity := fun M N P => nativeZariskiModuleLiftTensor_associativity T M N P
      left_unitality := fun M => (nativeZariskiModuleLiftTensor_unitors T M).1.symm
      right_unitality := fun M => (nativeZariskiModuleLiftTensor_unitors T M).2.symm }
  refine ⟨core.toMonoidal, fun M N => rfl, rfl⟩

/-- The native Zariski module lift preserves coproducts indexed by a type in universe `0`. -/
theorem nativeZariskiModuleLift_preservesCoproducts.{u} (T : Scheme.{u}) {ι : Type} :
    PreservesColimitsOfShape (Discrete ι) (nativeZariskiModuleLift T) := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let Jz : GrothendieckTopology (AsSmall.{u + 1} T.Opens) :=
    e.inverse.inducedTopology (Opens.grothendieckTopology T)
  have key : ∀ f : ι → T.Modules,
      PreservesColimit (Discrete.functor f) (nativeZariskiModuleLift T) := by
    intro f
    let f' : ι → SheafOfModules (ringCatSheaf T.sheaf) := f
    let CpreNat : PresheafOfModules.{u} (ringCatSheaf T.sheaf).obj :=
      ∐ fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)
    let isoSn : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf T.sheaf).obj)).obj
          CpreNat ≅ ∐ f' :=
      preservesColimitIso (PresheafOfModules.sheafification (𝟙 (ringCatSheaf T.sheaf).obj))
          (Discrete.functor (fun i =>
            (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))) ≪≫
        HasColimit.isoOfNatIso (Discrete.natIso (fun j =>
          TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf T.sheaf) (f' j.as)))
    have hisoSn_eq : isoSn =
        preservesColimitIso (PresheafOfModules.sheafification (𝟙 (ringCatSheaf T.sheaf).obj))
            (Discrete.functor (fun i =>
              (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))) ≪≫
          HasColimit.isoOfNatIso ((Discrete.natIso (fun j =>
            TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf T.sheaf) (f' j.as)) :
            (Discrete.functor (fun i =>
              (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)) ⋙
              PresheafOfModules.sheafification (𝟙 (ringCatSheaf T.sheaf).obj)) ≅
              Discrete.functor f')) := rfl
    have hSn : ∀ i, (PresheafOfModules.sheafification (𝟙 (ringCatSheaf T.sheaf).obj)).map
          (Sigma.ι (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)) i) ≫
        isoSn.hom =
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf T.sheaf) (f' i)).hom ≫
        Sigma.ι f' i := by
      intro i
      simp only [hisoSn_eq, Iso.trans_hom, Category.assoc, ι_preservesColimitIso_hom,
        ι_preservesColimitIso_hom_assoc, HasColimit.ι_isoOfNatIso_hom,
        HasColimit.ι_isoOfNatIso_hom_assoc, Discrete.natIso, NatIso.ofComponents_hom_app]
      rfl
    let ηmod : CpreNat ⟶ (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (∐ f') :=
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit.app CpreNat ≫
        (SheafOfModules.forget (ringCatSheaf T.sheaf)).map isoSn.hom
    have hηmod_eq : ηmod =
        (TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit.app CpreNat ≫
          (SheafOfModules.forget (ringCatSheaf T.sheaf)).map isoSn.hom := rfl
    have hηcompat : ∀ i, Sigma.ι
          (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)) i ≫ ηmod =
        (SheafOfModules.forget (ringCatSheaf T.sheaf)).map (Sigma.ι f' i) := by
      intro i
      have hnat : Sigma.ι (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)) i ≫
            (TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit.app CpreNat =
          (TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit.app
            ((SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)) ≫
            (SheafOfModules.forget (ringCatSheaf T.sheaf)).map
              ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf T.sheaf).obj)).map
                (Sigma.ι (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)) i)) :=
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit_naturality _).symm
      rw [hηmod_eq, ← Category.assoc, hnat, Category.assoc, ← Functor.map_comp, hSn i]
      refine Eq.trans (congrArg _ (Functor.map_comp _ _ _)) ?_
      rw [← Category.assoc,
        ← TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app T.sheaf (f' i),
        (TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).right_triangle_components (f' i),
        Category.id_comp]
    let ηAdd := (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).map ηmod
    have hηAdd_eq : ηAdd = (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).map ηmod :=
      rfl
    haveI hunitinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology T)
        ((PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit.app CpreNat)) := by
      rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app T.sheaf CpreNat]
      erw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
        (𝟙 (ringCatSheaf T.sheaf).obj) CpreNat]
      exact inferInstanceAs (Presheaf.IsLocallyInjective (Opens.grothendieckTopology T)
        (toSheafify (Opens.grothendieckTopology T) CpreNat.presheaf))
    haveI hunitsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology T)
        ((PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction T.sheaf).unit.app CpreNat)) := by
      rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app T.sheaf CpreNat]
      erw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
        (𝟙 (ringCatSheaf T.sheaf).obj) CpreNat]
      exact inferInstanceAs (Presheaf.IsLocallySurjective (Opens.grothendieckTopology T)
        (toSheafify (Opens.grothendieckTopology T) CpreNat.presheaf))
    haveI h2inj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology T)
        ((PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).map
          ((SheafOfModules.forget (ringCatSheaf T.sheaf)).map isoSn.hom)) := inferInstance
    haveI h2surj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology T)
        ((PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).map
          ((SheafOfModules.forget (ringCatSheaf T.sheaf)).map isoSn.hom)) := inferInstance
    haveI hηinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) ηAdd := by
      rw [hηAdd_eq, hηmod_eq, Functor.map_comp]
      infer_instance
    haveI hηsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) ηAdd := by
      rw [hηAdd_eq, hηmod_eq, Functor.map_comp]
      infer_instance
    let ψ : (∐ fun i => (nativeZariskiPresheafLift T).obj (f i)) ⟶
        (nativeZariskiPresheafLift T).obj (∐ f) :=
      Sigma.desc (fun i => (nativeZariskiPresheafLift T).map (Sigma.ι f i))
    have hψ : ∀ i, Sigma.ι (fun i => (nativeZariskiPresheafLift T).obj (f i)) i ≫ ψ =
        (nativeZariskiPresheafLift T).map (Sigma.ι f i) := fun i => Sigma.ι_comp_desc _ _
    let P1 : (AsSmall.{u + 1} T.Opens)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
      e.inverse.op ⋙ (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).obj CpreNat ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u}
    let injP1 : ∀ i, ((PresheafOfModules.toPresheaf (ringCatSheaf R).obj).obj
          ((nativeZariskiPresheafLift T).obj (f i))) ⟶ P1 := fun i =>
      Functor.whiskerLeft e.inverse.op
        (Functor.whiskerRight
          ((PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).map
            (Sigma.ι (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)) i))
          AddCommGrpCat.uliftFunctor.{u + 1, u})
    have hinjP1_eq : ∀ i, injP1 i =
        Functor.whiskerLeft e.inverse.op
          (Functor.whiskerRight
            ((PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).map
              (Sigma.ι (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)) i))
            AddCommGrpCat.uliftFunctor.{u + 1, u}) := fun i => rfl
    let bAdd : P1 ⟶ (PresheafOfModules.toPresheaf (ringCatSheaf R).obj).obj
          ((nativeZariskiPresheafLift T).obj (∐ f)) :=
      Functor.whiskerLeft e.inverse.op
        (Functor.whiskerRight ηAdd AddCommGrpCat.uliftFunctor.{u + 1, u})
    have hbAdd_eq : bAdd =
        Functor.whiskerLeft e.inverse.op
          (Functor.whiskerRight ηAdd AddCommGrpCat.uliftFunctor.{u + 1, u}) := rfl
    haveI hbInj : Presheaf.IsLocallyInjective Jz bAdd :=
      Presheaf.isLocallyInjective_whisker Jz (Opens.grothendieckTopology T) e.inverse _
    haveI hbSurj : Presheaf.IsLocallySurjective Jz bAdd :=
      Presheaf.isLocallySurjective_whisker Jz (Opens.grothendieckTopology T) e.inverse _
    let a1 : (PresheafOfModules.toPresheaf (ringCatSheaf R).obj).obj
          (∐ fun i => (nativeZariskiPresheafLift T).obj (f i)) ≅
        colimit (Discrete.functor
          (fun i => (nativeZariskiPresheafLift T).obj (f i)) ⋙
          PresheafOfModules.toPresheaf (ringCatSheaf R).obj) :=
      preservesColimitIso (PresheafOfModules.toPresheaf (ringCatSheaf R).obj)
        (Discrete.functor (fun i => (nativeZariskiPresheafLift T).obj (f i)))
    have ha1_eq : a1 =
        preservesColimitIso (PresheafOfModules.toPresheaf (ringCatSheaf R).obj)
          (Discrete.functor (fun i => (nativeZariskiPresheafLift T).obj (f i))) := rfl
    let a2b : colimit (Discrete.functor
          (fun i => (nativeZariskiPresheafLift T).obj (f i)) ⋙
          PresheafOfModules.toPresheaf (ringCatSheaf R).obj) ≅
        ((Functor.whiskeringRight T.Opensᵒᵖ AddCommGrpCat.{u}
            AddCommGrpCat.{u + 1}).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
          (Functor.whiskeringLeft (AsSmall.{u + 1} T.Opens)ᵒᵖ T.Opensᵒᵖ
            AddCommGrpCat.{u + 1}).obj e.inverse.op).obj
          (colimit (Discrete.functor
            (fun i => (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).obj
              ((SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))))) :=
      HasColimit.isoOfNatIso ((Discrete.natIso (fun j => Iso.refl _) :
        (Discrete.functor (fun i => (nativeZariskiPresheafLift T).obj (f i)) ⋙
          PresheafOfModules.toPresheaf (ringCatSheaf R).obj) ≅
        (Discrete.functor
          (fun i => (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).obj
            ((SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))) ⋙
          ((Functor.whiskeringRight T.Opensᵒᵖ AddCommGrpCat.{u}
              AddCommGrpCat.{u + 1}).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
            (Functor.whiskeringLeft (AsSmall.{u + 1} T.Opens)ᵒᵖ T.Opensᵒᵖ
              AddCommGrpCat.{u + 1}).obj e.inverse.op)))) ≪≫
        (preservesColimitIso
          ((Functor.whiskeringRight T.Opensᵒᵖ AddCommGrpCat.{u}
              AddCommGrpCat.{u + 1}).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
            (Functor.whiskeringLeft (AsSmall.{u + 1} T.Opens)ᵒᵖ T.Opensᵒᵖ
              AddCommGrpCat.{u + 1}).obj e.inverse.op)
          (Discrete.functor
            (fun i => (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).obj
              ((SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))))).symm
    have ha2b_eq : a2b =
        HasColimit.isoOfNatIso ((Discrete.natIso (fun j => Iso.refl _) :
        (Discrete.functor (fun i => (nativeZariskiPresheafLift T).obj (f i)) ⋙
          PresheafOfModules.toPresheaf (ringCatSheaf R).obj) ≅
        (Discrete.functor
          (fun i => (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).obj
            ((SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))) ⋙
          ((Functor.whiskeringRight T.Opensᵒᵖ AddCommGrpCat.{u}
              AddCommGrpCat.{u + 1}).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
            (Functor.whiskeringLeft (AsSmall.{u + 1} T.Opens)ᵒᵖ T.Opensᵒᵖ
              AddCommGrpCat.{u + 1}).obj e.inverse.op)))) ≪≫
          (preservesColimitIso
            ((Functor.whiskeringRight T.Opensᵒᵖ AddCommGrpCat.{u}
                AddCommGrpCat.{u + 1}).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
              (Functor.whiskeringLeft (AsSmall.{u + 1} T.Opens)ᵒᵖ T.Opensᵒᵖ
                AddCommGrpCat.{u + 1}).obj e.inverse.op)
            (Discrete.functor
              (fun i => (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).obj
                ((SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))))).symm := rfl
    let a2c : ((Functor.whiskeringRight T.Opensᵒᵖ AddCommGrpCat.{u}
            AddCommGrpCat.{u + 1}).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
          (Functor.whiskeringLeft (AsSmall.{u + 1} T.Opens)ᵒᵖ T.Opensᵒᵖ
            AddCommGrpCat.{u + 1}).obj e.inverse.op).obj
          (colimit (Discrete.functor
            (fun i => (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).obj
              ((SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))))) ≅ P1 :=
      ((Functor.whiskeringLeft (AsSmall.{u + 1} T.Opens)ᵒᵖ T.Opensᵒᵖ
            AddCommGrpCat.{u + 1}).obj e.inverse.op).mapIso
        (((Functor.whiskeringRight T.Opensᵒᵖ AddCommGrpCat.{u}
            AddCommGrpCat.{u + 1}).obj AddCommGrpCat.uliftFunctor.{u + 1, u}).mapIso
          ((HasColimit.isoOfNatIso (Discrete.compNatIsoDiscrete
            (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))
            (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj))).symm ≪≫
            (preservesColimitIso (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj)
              (Discrete.functor
                (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)))).symm))
    have ha2c_eq : a2c =
        ((Functor.whiskeringLeft (AsSmall.{u + 1} T.Opens)ᵒᵖ T.Opensᵒᵖ
            AddCommGrpCat.{u + 1}).obj e.inverse.op).mapIso
          (((Functor.whiskeringRight T.Opensᵒᵖ AddCommGrpCat.{u}
              AddCommGrpCat.{u + 1}).obj AddCommGrpCat.uliftFunctor.{u + 1, u}).mapIso
            ((HasColimit.isoOfNatIso (Discrete.compNatIsoDiscrete
              (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))
              (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj))).symm ≪≫
              (preservesColimitIso (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj)
                (Discrete.functor
                  (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i)))).symm)) := rfl
    let aAdd : (PresheafOfModules.toPresheaf (ringCatSheaf R).obj).obj
          (∐ fun i => (nativeZariskiPresheafLift T).obj (f i)) ≅ P1 :=
      a1 ≪≫ a2b ≪≫ a2c
    have haAdd_eq : aAdd = a1 ≪≫ a2b ≪≫ a2c := rfl
    haveI haInj : Presheaf.IsLocallyInjective Jz aAdd.hom := inferInstance
    haveI haSurj : Presheaf.IsLocallySurjective Jz aAdd.hom := inferInstance
    have hacompat : ∀ i, (PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map
          (Sigma.ι (fun i => (nativeZariskiPresheafLift T).obj (f i)) i) ≫ aAdd.hom =
        injP1 i := by
      intro i
      rw [haAdd_eq, ha1_eq, ha2b_eq, ha2c_eq, hinjP1_eq]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ι_preservesColimitIso_hom_assoc,
        ι_preservesColimitIso_inv_assoc, HasColimit.ι_isoOfNatIso_hom_assoc,
        HasColimit.ι_isoOfNatIso_inv_assoc, Functor.mapIso_hom,
        Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskeringRight_obj_map,
        Category.id_comp]
      simp only [← Functor.whiskerLeft_comp, ← Functor.whiskerRight_comp]
      simp only [HasColimit.ι_isoOfNatIso_inv, HasColimit.ι_isoOfNatIso_inv_assoc,
        ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc, Category.id_comp]
      let J : Discrete ι ⥤ (AsSmall.{u + 1} T.Opens)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
        Discrete.functor (fun i => (nativeZariskiPresheafLift T).obj (f i)) ⋙
          PresheafOfModules.toPresheaf (ringCatSheaf R).obj
      let K : Discrete ι ⥤ (AsSmall.{u + 1} T.Opens)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
        Discrete.functor
          (fun i => (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).obj
            ((SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))) ⋙
          ((Functor.whiskeringRight T.Opensᵒᵖ AddCommGrpCat.{u}
              AddCommGrpCat.{u + 1}).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
            (Functor.whiskeringLeft (AsSmall.{u + 1} T.Opens)ᵒᵖ T.Opensᵒᵖ
              AddCommGrpCat.{u + 1}).obj e.inverse.op)
      have hi : ((Discrete.natIso (fun j => Iso.refl _) : J ≅ K).hom.app (Discrete.mk i)) =
          𝟙 (J.obj (Discrete.mk i)) := rfl
      have hj : ((Discrete.compNatIsoDiscrete
            (fun i => (SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))
            (PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj)).inv.app
          (Discrete.mk i)) =
          𝟙 ((PresheafOfModules.toPresheaf (ringCatSheaf T.sheaf).obj).obj
            ((SheafOfModules.forget (ringCatSheaf T.sheaf)).obj (f' i))) := rfl
      rw [hi, hj]
      exact Eq.trans (congrArg (fun x => 𝟙 (J.obj (Discrete.mk i)) ≫
        Functor.whiskerLeft e.inverse.op
          (Functor.whiskerRight x AddCommGrpCat.uliftFunctor.{u + 1, u}))
        (Category.id_comp _)) (Category.id_comp _)
    have hinjP1b : ∀ i, injP1 i ≫ bAdd =
        (PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map
          ((nativeZariskiPresheafLift T).map (Sigma.ι f i)) := by
      intro i
      rw [hinjP1_eq, hbAdd_eq]
      refine Eq.trans (Functor.whiskerLeft_comp _ _ _).symm ?_
      rw [← Functor.whiskerRight_comp, hηAdd_eq, ← Functor.map_comp, hηcompat i]
      rfl
    have hom_ext_TL : ∀ {Y : (AsSmall.{u + 1} T.Opens)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
        {g h : (PresheafOfModules.toPresheaf (ringCatSheaf R).obj).obj
          (∐ fun i => (nativeZariskiPresheafLift T).obj (f i)) ⟶ Y},
        (∀ i, (PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map
            (Sigma.ι (fun i => (nativeZariskiPresheafLift T).obj (f i)) i) ≫ g =
          (PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map
            (Sigma.ι (fun i => (nativeZariskiPresheafLift T).obj (f i)) i) ≫ h) → g = h := by
      intro Y g h hg
      apply (cancel_epi a1.inv).mp
      rw [ha1_eq]
      apply colimit.hom_ext
      intro j
      simp only [← Category.assoc, ι_preservesColimitIso_inv]
      exact hg j.as
    have hfac : (PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map ψ =
        aAdd.hom ≫ bAdd := by
      apply hom_ext_TL
      intro i
      rw [← Functor.map_comp, hψ i, ← Category.assoc, hacompat i, hinjP1b i]
    haveI hψinj : Presheaf.IsLocallyInjective Jz
        ((PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map ψ) := by
      rw [hfac]
      infer_instance
    haveI hψsurj : Presheaf.IsLocallySurjective Jz
        ((PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map ψ) := by
      rw [hfac]
      infer_instance
    haveI hψiso : IsIso ((PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf R).obj)).map ψ) :=
      Stacks.Root.PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective
        (𝟙 (ringCatSheaf R).obj) ψ hψinj hψsurj
    have hψ_eq : ψ = sigmaComparison (nativeZariskiPresheafLift T) f := by
      apply Sigma.hom_ext
      intro i
      rw [hψ i, ι_comp_sigmaComparison]
    haveI hSψ : IsIso ((PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf R).obj)).map
        (sigmaComparison (nativeZariskiPresheafLift T) f)) := by
      rw [← hψ_eq]
      exact hψiso
    haveI hcomp : IsIso (sigmaComparison
        (nativeZariskiPresheafLift T ⋙
          PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)) f) := by
      rw [Stacks.CategoryTheory.Limits.sigmaComparison_comp]
      infer_instance
    show PreservesColimit (Discrete.functor f)
      (nativeZariskiPresheafLift T ⋙
        PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
    exact PreservesCoproduct.of_iso_comparison _ f
  haveI := key
  exact preservesColimitsOfShape_of_discrete _

end HodgeAtoms
