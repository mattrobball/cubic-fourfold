module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Data.Int.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

private theorem relativeDifferentialsUliftIso_ext {R : CommRingCat.{u}} {X : Scheme.{u}}
    [X.Over (Spec R)] {E : PresheafOfModules X.ringCatSheaf.obj}
    (b₁ b₂ : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj
      (X.relativeDifferentials R).val) ≅ E)
    (hbase : ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
      b₁.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)) =
        b₂.hom.app (op U) (ULift.up ((X.universalDerivation R).d x))) : b₁ = b₂ := by
  let D := X.relativeDifferentials R
  let t := b₁.hom ≫ b₂.inv
  let g₀ : D.val ⟶ D.val := {
    app := fun U => by
      let eU : D.val.obj U ≃ₗ[↑(X.ringCatSheaf.obj.obj U)]
          (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val).obj U := ULift.moduleEquiv.symm
      exact ModuleCat.ofHom (eU.symm.toLinearMap.comp ((t.app U).hom.comp eU.toLinearMap))
    naturality := by
      intro U V f
      ext x
      change (t.app V (ULift.up ((D.val.map f) x))).down =
        (D.val.map f) ((t.app U (ULift.up x)).down)
      have ht := PresheafOfModules.naturality_apply t f (ULift.up x)
      change (t.app V) (ULift.up ((D.val.map f) x)) =
        ULift.up ((D.val.map f) ((t.app U) (ULift.up x)).down) at ht
      exact congrArg ULift.down ht
  }
  have hg₀_apply (U : X.Opensᵒᵖ) (x : D.val.obj U) :
      (g₀.app U) x = (t.app U (ULift.up x)).down := rfl
  let g : D ⟶ D := (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage g₀
  have hg₀ : (Scheme.Modules.toPresheafOfModules X).map g = g₀ := by
    exact Functor.FullyFaithful.map_preimage _ _
  have htd (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)) :
      t.app (op U) (ULift.up ((X.universalDerivation R).d x)) =
        ULift.up ((X.universalDerivation R).d x) := by
    change b₂.inv.app (op U)
      (b₁.hom.app (op U) (ULift.up ((X.universalDerivation R).d x))) = _
    rw [hbase U x]
    have hcancel := congrArg (fun f => f.app (op U)) b₂.hom_inv_id
    change b₂.hom.app (op U) ≫ b₂.inv.app (op U) = 𝟙 _ at hcancel
    have hcancelMap := congrArg (fun f => f.hom) hcancel
    have hcancel' := congrArg
      (fun f => f (ULift.up ((X.universalDerivation R).d x))) hcancelMap
    change b₂.inv.app (op U)
      (b₂.hom.app (op U) (ULift.up ((X.universalDerivation R).d x))) = _ at hcancel'
    exact hcancel'
  have hg : g = 𝟙 D := by
    apply Scheme.relativeDifferentials_hom_ext R X
    intro U x
    change ((Scheme.Modules.toPresheafOfModules X).map g).app U
      ((X.universalDerivation R).d x) = _
    rw [hg₀]
    change (g₀.app U) ((X.universalDerivation R).d x) = _
    change ((t.app U (ULift.up ((X.universalDerivation R).d x))).down) = _
    exact congrArg ULift.down (htd U.unop x)
  have hg₀_id : g₀ = 𝟙 D.val := by
    have hmap : (Scheme.Modules.toPresheafOfModules X).map g =
        (Scheme.Modules.toPresheafOfModules X).map (𝟙 D) := by
      exact congrArg (fun f => (Scheme.Modules.toPresheafOfModules X).map f) hg
    have hmap_id : (Scheme.Modules.toPresheafOfModules X).map (𝟙 D) = 𝟙 D.val := by
      change 𝟙 D.val = 𝟙 D.val
      rfl
    exact hg₀.symm.trans (hmap.trans hmap_id)
  have ht_id : t = 𝟙 _ := by
    apply PresheafOfModules.hom_ext
    intro U
    ext x
    have h := congrArg (fun f : D.val ⟶ D.val => f.app U x.down) hg₀_id
    have h₀ : (g₀.app U) x.down = x.down := by
      rw [PresheafOfModules.id_app] at h
      exact h.trans (ModuleCat.id_apply _ _)
    have h' : (t.app U (ULift.up x.down)).down = x.down := by
      exact (hg₀_apply U x.down).symm.trans h₀
    have hx : ULift.up x.down = x := by cases x; rfl
    rw [← hx]
    exact ULift.ext h'
  have hcomp : b₁.hom ≫ b₂.inv = 𝟙 _ := by
    exact ht_id
  exact Iso.ext ((Iso.comp_inv_eq_id b₂).mp hcomp)

set_option backward.isDefEq.respectTransparency false in
/-- There is at most one isomorphism carrying ordinary differentials to etale
differentials. -/
@[blueprint "ordinary_scheme_degree_zero_comparison_uniq"]
theorem ordinarySchemeDegreeZeroComparisonUniq {R : CommRingCat.{u}} {X A : Scheme.{u}}
    (eA : A ≅ Spec R) (s : X ⟶ A) :
    ∀ [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))],
    letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let L := dmEtaleCotangentComplex (schemeStackMap s) hX hA
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let ε := etaleZariskiRingedToposMorphism X
    let F := Sheaf.moduleDirectImage ε
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let D := X.relativeDifferentials R
    let B := (sheafDifferentialPair φ.structureMap).1
    let aug := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique
      φ.structureMap).choose
    let γ := (H₀).map aug ≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).hom.app B
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    ∀ b₁ b₂ : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val) ≅
        schemeEtaleZariskiModulePresheaf X ((H₀).obj L),
      (∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        let dEt := (sheafDifferentialPair φ.structureMap).2.d xEt
        (F.map γ).val.app J (b₁.hom.app (op U) (ULift.up ((X.universalDerivation R).d x))) = dEt) →
      (∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        let dEt := (sheafDifferentialPair φ.structureMap).2.d xEt
        (F.map γ).val.app J (b₂.hom.app (op U) (ULift.up ((X.universalDerivation R).d x))) = dEt) →
      b₁ = b₂ := by
  intro inst
  dsimp only
  intro b₁ b₂ hb₁ hb₂
  letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  let D := X.relativeDifferentials R
  let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
  let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
  let L := dmEtaleCotangentComplex (schemeStackMap s) hX hA
  let ε := etaleZariskiRingedToposMorphism X
  let F := Sheaf.moduleDirectImage ε
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let B := (sheafDifferentialPair φ.structureMap).1
  let aug := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique
    φ.structureMap).choose
  let γ := (H₀).map aug ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso
      (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).hom.app B
  have haug : IsIso ((H₀).map aug) := by
    dsimp only [aug]
    exact (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose_spec.2.1
  letI : IsIso ((H₀).map aug) := haug
  have hγ : IsIso γ := by
    dsimp only [γ]
    infer_instance
  letI : IsIso γ := hγ
  letI : IsIso (F.map γ) := by infer_instance
  have hmap_inj (U : X.Opens) : Function.Injective
      (fun z => (F.map γ).val.app (op (e.functor.obj U)) z) := by
    let J := op (e.functor.obj U)
    let eγ := asIso (F.map γ)
    let eγJ := (SheafOfModules.evaluation _ J).mapIso eγ
    change Function.Injective eγJ.hom
    exact (ModuleCat.mono_iff_injective _).mp (by infer_instance)
  have hbase (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)) :
      b₁.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)) =
        b₂.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)) := by
    apply hmap_inj U
    have h₁ := hb₁ U x
    have h₂ := hb₂ U x
    exact h₁.trans h₂.symm
  exact relativeDifferentialsUliftIso_ext b₁ b₂ hbase

end HodgeAtoms.Stack
