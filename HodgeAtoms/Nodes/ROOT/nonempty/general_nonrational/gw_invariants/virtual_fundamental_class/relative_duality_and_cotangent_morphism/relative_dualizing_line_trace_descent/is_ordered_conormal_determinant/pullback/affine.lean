module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import StacksFrontier.RingTheory.PseudoCoherentMap.SyntomicDescent
public import StacksFrontier.AlgebraicGeometry.SectionsColimit.PullbackComp
public import StacksFrontier.AlgebraicGeometry.ConormalComparison.AffineModel
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open scoped TensorProduct ChangeOfRings MonoidalCategory

namespace HodgeAtoms

universe u

private theorem moduleCatHomCompAppl {R : Type u} [CommRing R] {A B C : ModuleCat.{u} R}
    (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (ModuleCat.Hom.hom (f ≫ g)) x = (ModuleCat.Hom.hom g) ((ModuleCat.Hom.hom f) x) := rfl

/-- The base change of the structure module along a ring map, as a map of `A'`-modules:
`a' ⊗ a ↦ a' * φ a`. -/
noncomputable def extendScalarsUnitMap {A A' : Type u} [CommRing A] [CommRing A']
    (φ : A →+* A') :
    (ModuleCat.extendScalars φ).obj (ModuleCat.of A A) ⟶ ModuleCat.of A' A' :=
  (Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).inv

/-- On decomposable tensors, `extendScalarsUnitMap` is multiplication by the image. -/
theorem extendScalarsUnitMap_tmul {A A' : Type u} [CommRing A] [CommRing A']
    (φ : A →+* A') (a' : A') (a : A) :
    extendScalarsUnitMap φ (a' ⊗ₜ[A, φ] a) = a' * φ a := by
  letI : Algebra A A' := φ.toAlgebra
  change (TensorProduct.AlgebraTensorModule.rid A A' A') (a' ⊗ₜ[A] a) = a' * φ a
  rw [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra]
  rw [mul_comm]

/-- The affine base-change isomorphism for associated sheaves is compatible with the
structure-sheaf identification. -/
theorem tildeFunctorCompPullbackIso_unit_eq {A A' : Type u} [CommRing A] [CommRing A']
    (φ : A →+* A') :
    let j := Spec.map (CommRingCat.ofHom φ)
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A A) =
      ((pullback j).map (tildeSelf (R := CommRingCat.of A)).hom) ≫
        (pullbackObjUnitIso j).hom ≫
        (tilde.functor (CommRingCat.of A')).map
          (Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).hom := by
  intro j
  apply ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).injective
  erw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
  apply (tilde.adjunction.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  ext
  have hε : (Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).hom =
      Functor.LaxMonoidal.ε (ModuleCat.extendScalars φ) :=
    Functor.Monoidal.εIso_hom _
  refine (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen
    (CommRingCat.ofHom φ) (ModuleCat.of A A) (1 : A)).trans ?_
  rw [hε]
  refine (TauCeti.AlgebraicGeometry.moduleSpecΓFunctor_map_tilde_map
    (Functor.LaxMonoidal.ε (ModuleCat.extendScalars φ))
    (1 : A') |>.trans
    (congrArg (tilde.toTildeΓNatIso.hom.app _)
      (ModuleCat.extendScalars_ε_apply φ (1 : A')))).symm.trans ?_
  have h : (Scheme.ΓSpecIso (CommRingCat.of A')).inv 1 =
      (Spec.map (CommRingCat.ofHom φ)).app ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv 1) := by
    rw [map_one, map_one, map_one]
    rfl
  exact congrArg (fun x : Γ(Spec (CommRingCat.of A'), ⊤) =>
    (tilde.map (R := CommRingCat.of A')
      (Functor.LaxMonoidal.ε (ModuleCat.extendScalars φ))).val.app (.op ⊤) x) h

/-- Pulling back the structure sheaf along `Spec.map φ` is the base change of the unit
identified with `extendScalarsUnitMap`. -/
theorem tildePullbackIso_self_comp {A A' : Type u} [CommRing A] [CommRing A']
    (φ : A →+* A') :
    let j := Spec.map (CommRingCat.ofHom φ)
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A A) ≫
      (tilde.functor (CommRingCat.of A')).map (extendScalarsUnitMap φ) =
    ((pullback (Spec.map (CommRingCat.ofHom φ))).map
        (tildeSelf (R := CommRingCat.of A)).hom) ≫
      (pullbackObjUnitIso (Spec.map (CommRingCat.ofHom φ))).hom := by
  intro j
  let e := Functor.Monoidal.εIso (ModuleCat.extendScalars φ)
  let F' := tilde.functor (CommRingCat.of A')
  let a := (pullback j).map (tildeSelf (R := CommRingCat.of A)).hom
  let b := (pullbackObjUnitIso j).hom
  let c := F'.map e.hom
  let d := F'.map (extendScalarsUnitMap φ)
  have hcalc : F'.map e.hom ≫ F'.map e.inv = 𝟙 _ := by
    rw [← Functor.map_comp]
    have hinv : e.hom ≫ e.inv = 𝟙 _ := e.hom_inv_id
    rw [hinv]
    exact F'.map_id _
  have hcd : c ≫ d = 𝟙 _ := by
    change F'.map e.hom ≫ F'.map e.inv = 𝟙 _
    exact hcalc
  have h1 : (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A A) ≫ d =
      (a ≫ (b ≫ c)) ≫ d :=
    congrArg (fun k => k ≫ d) (tildeFunctorCompPullbackIso_unit_eq φ)
  refine h1.trans ?_
  refine (Category.assoc a (b ≫ c) d).trans ?_
  refine (congrArg (fun k => a ≫ k) (Category.assoc b c d)).trans ?_
  refine (congrArg (fun k => a ≫ (b ≫ k)) hcd).trans ?_
  refine (congrArg (fun k => a ≫ k) (Category.comp_id b)).trans ?_
  rfl

/-- On decomposable tensors, extension of scalars of an ideal is the generated ideal inclusion. -/
theorem extendScalarsIdealIso_hom_tmul {A A' : Type u} [CommRing A] [CommRing A']
    (φ : A →+* A') (hflat : φ.Flat) (I : Ideal A) (a' : A') (x : I) :
    (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom
        (a' ⊗ₜ[A, φ] x) =
      a' • (⟨φ x.1, Ideal.mem_map_of_mem φ x.2⟩ : I.map φ) := by
  letI : Algebra A A' := φ.toAlgebra
  apply Subtype.ext
  have key : ∀ z : (ModuleCat.extendScalars φ).obj (ModuleCat.of A I),
      ((Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom z : A') =
        (LinearMap.liftBaseChange A' ((Algebra.linearMap A A').comp I.subtype)) z :=
    fun z => rfl
  exact (key _).trans (by rfl)

/-- Extension of scalars of an ideal commutes with the inclusions into the ring. -/
theorem extendScalarsIdealIso_hom_comp_subtype {A A' : Type u} [CommRing A] [CommRing A']
    (φ : A →+* A') (hflat : φ.Flat) (I : Ideal A) :
    (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom ≫
        ModuleCat.ofHom (Submodule.subtype (I.map φ)) =
      (ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)) ≫
        extendScalarsUnitMap φ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  letI : Algebra A A' := φ.toAlgebra
  intro z
  change A' ⊗[A] ↥I at z
  induction z using TensorProduct.inductionOn with
  | tmul a' x =>
      show (Submodule.subtype (I.map φ))
          ((ModuleCat.Hom.hom (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom)
            (a' ⊗ₜ[A, φ] x)) =
        (ModuleCat.Hom.hom (extendScalarsUnitMap φ))
          ((ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I))))
            (a' ⊗ₜ[A, φ] x))
      rw [extendScalarsIdealIso_hom_tmul φ hflat I,
        ModuleCat.ExtendScalars.map_tmul,
        ModuleCat.ofHom_apply]
      have lhs : (Submodule.subtype (I.map φ))
          (a' • (⟨φ x.1, Ideal.mem_map_of_mem φ x.2⟩ : I.map φ)) = a' * φ ↑x := rfl
      rw [lhs]
      exact (extendScalarsUnitMap_tmul φ a' (I.subtype x)).symm
  | add z₁ z₂ h₁ h₂ =>
      show (Submodule.subtype (I.map φ))
          ((ModuleCat.Hom.hom (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom)
            (z₁ + z₂)) =
        (ModuleCat.Hom.hom (extendScalarsUnitMap φ))
          ((ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I))))
            (z₁ + z₂))
      have e1 : (ModuleCat.Hom.hom (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom)
            (z₁ + z₂) =
          (ModuleCat.Hom.hom (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom) z₁ +
            (ModuleCat.Hom.hom (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom) z₂ :=
        map_add _ _ _
      have e2 : (ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I))))
            (z₁ + z₂) =
          (ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)))) z₁ +
            (ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)))) z₂ :=
        map_add _ _ _
      have e3 : (ModuleCat.Hom.hom (extendScalarsUnitMap φ))
            ((ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)))) z₁ +
              (ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)))) z₂) =
          (ModuleCat.Hom.hom (extendScalarsUnitMap φ))
            ((ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)))) z₁) +
            (ModuleCat.Hom.hom (extendScalarsUnitMap φ))
              ((ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)))) z₂) :=
        map_add _ _ _
      have e4 : (Submodule.subtype (I.map φ))
            ((ModuleCat.Hom.hom (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom) z₁ +
              (ModuleCat.Hom.hom (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom) z₂) =
          (Submodule.subtype (I.map φ))
            ((ModuleCat.Hom.hom (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom) z₁) +
            (Submodule.subtype (I.map φ))
              ((ModuleCat.Hom.hom (Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I).hom) z₂) :=
        map_add _ _ _
      have h₁' := ((moduleCatHomCompAppl _ _ _).symm.trans h₁).trans (moduleCatHomCompAppl _ _ _)
      have h₂' := ((moduleCatHomCompAppl _ _ _).symm.trans h₂).trans (moduleCatHomCompAppl _ _ _)
      rw [e1, e4, e2, e3]
      exact congr_arg₂ (fun x y => x + y) h₁' h₂'

end HodgeAtoms
