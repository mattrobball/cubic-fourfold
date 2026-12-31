module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_etale_differential_map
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

private theorem composeMapCancel
    {α β γ δ : Type _} (f : α → β) (g k l : β → γ) (h : γ → δ)
    (x : α) (b : β) (d : δ)
    (hf : f x = b) (hg : g (f x) = k (f x))
    (hk : ∀ z, k z = l z) (hc : h (l b) = d) :
    h (g (f x)) = d := by
  calc
    h (g (f x)) = h (k (f x)) := congrArg h hg
    _ = h (l (f x)) := congrArg h (hk (f x))
    _ = h (l b) := congrArg (fun z => h (l z)) hf
    _ = d := hc

set_option linter.style.haveILetI false in
private theorem ordinarySchemeDegreeZeroComparisonComposite
    {R : CommRingCat.{u}} {X A : Scheme.{u}} (eA : A ≅ Spec R) (s : X ⟶ A) :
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
    let γ := (H₀).map aug ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso
        (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).hom.app B
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    ∀ [_hIsoγ : IsIso γ],
    (fEt : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val) ⟶
      schemeEtaleZariskiModulePresheaf X B) →
    (hfEt : ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
      let J := op (e.functor.obj U)
      let xEt := ringMap.hom.app J (ULift.up x)
      let dEt := (sheafDifferentialPair φ.structureMap).2.d xEt
      fEt.app (op U) (ULift.up ((X.universalDerivation R).d x)) = dEt) →
    (g : schemeEtaleZariskiModulePresheaf X B ⟶
      schemeEtaleZariskiModulePresheaf X ((H₀).obj L)) →
    (hg : ∀ (U : X.Opens)
      (z : ↥((schemeEtaleZariskiModulePresheaf X B).obj (op U))),
      g.app (op U) z =
        ((F.map (inv γ)).val.app (op (AsSmall.equiv.functor.obj U))) z) →
    ∃ f : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val) ⟶
        schemeEtaleZariskiModulePresheaf X ((H₀).obj L),
      (∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        let dEt := (sheafDifferentialPair φ.structureMap).2.d xEt
        (F.map γ).val.app J (f.app (op U) (ULift.up ((X.universalDerivation R).d x))) = dEt) ∧
      (∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        let dEt := (sheafDifferentialPair φ.structureMap).2.d xEt
        (F.map γ).val.app J (((fEt ≫ g).app (op U) (ULift.up ((X.universalDerivation R).d x)))) = dEt) := by
  intro _ hX hA L φ ε F e D B aug γ ringMap _hIsoγ fEt hfEt g hg
  letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  letI : IsIso γ := _hIsoγ
  have hIsoF : IsIso (F.map γ) := inferInstance
  let eOp := e
  let N := schemeEtaleZariskiModulePresheaf X ((H₀).obj L)
  let sectionImage (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)) : N.obj (op U) :=
    let J := op (eOp.functor.obj U)
    let xEt := ringMap.hom.app J (ULift.up x)
    let dEt := (sheafDifferentialPair φ.structureMap).2.d xEt
    (inv (F.map γ)).val.app J dEt
  have hCancel (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)) :
      (F.map γ).val.app (op (eOp.functor.obj U)) (sectionImage U x) =
        (sheafDifferentialPair φ.structureMap).2.d
          (ringMap.hom.app (op (eOp.functor.obj U)) (ULift.up x)) := by
    simp only [sectionImage]
    let J := op (eOp.functor.obj U)
    let dEt := (sheafDifferentialPair φ.structureMap).2.d (ringMap.hom.app J (ULift.up x))
    have h := congrArg (fun f => (f.val.app J).hom dEt) (IsIso.inv_hom_id (F.map γ))
    exact h
  have hMapInv : F.map (inv γ) = inv (F.map γ) := Functor.map_inv F γ
  have hProp : ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
      let J := op (eOp.functor.obj U)
      let xEt := ringMap.hom.app J (ULift.up x)
      let dEt := (sheafDifferentialPair φ.structureMap).2.d xEt
      (F.map γ).val.app J (((fEt ≫ g).app (op U) (ULift.up ((X.universalDerivation R).d x)))) = dEt := by
    intro U x
    let J := op (eOp.functor.obj U)
    let dEt := (sheafDifferentialPair φ.structureMap).2.d
      (ringMap.hom.app J (ULift.up x))
    change (F.map γ).val.app J
        ((fEt ≫ g).app (op U) (ULift.up ((X.universalDerivation R).d x))) = dEt
    simp only [PresheafOfModules.comp_app]
    exact composeMapCancel
      (β := ↥((F.obj B).val.obj J))
      (γ := ↥((F.obj ((H₀).obj L)).val.obj J))
      (δ := ↥((F.obj B).val.obj J))
      (f := fun y => fEt.app (op U) y)
      (g := fun y => g.app (op U) y)
      (k := fun y => (F.map (inv γ)).val.app J y)
      (l := fun y => (inv (F.map γ)).val.app J y)
      (h := fun y => (F.map γ).val.app J y)
      (x := ULift.up ((X.universalDerivation R).d x))
      (b := dEt) (d := dEt)
      (hf := hfEt U x)
      (hg := hg U (fEt.app (op U) (ULift.up ((X.universalDerivation R).d x))))
      (hk := fun (z : ↥((F.obj B).val.obj J)) =>
        congrArg (fun m => (m.val.app J).hom z) hMapInv)
      (hc := hCancel U x)
  exact ⟨fEt ≫ g, hProp, hProp⟩

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- There is a comparison map from the lifted ordinary differentials to the
Zariski realization of degree-zero etale cotangent cohomology carrying each
ordinary differential to its etale differential. -/
@[blueprint "ordinary_scheme_degree_zero_comparison_hom"]
theorem ordinarySchemeDegreeZeroComparisonHom {R : CommRingCat.{u}} {X A : Scheme.{u}}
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
    ∃ f : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val) ⟶
        schemeEtaleZariskiModulePresheaf X ((H₀).obj L),
      ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        let dEt := (sheafDifferentialPair φ.structureMap).2.d xEt
        (F.map γ).val.app J (f.app (op U) (ULift.up ((X.universalDerivation R).d x))) = dEt := by
  intro _
  letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
  let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
  let L := dmEtaleCotangentComplex (schemeStackMap s) hX hA
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
  let ε := etaleZariskiRingedToposMorphism X
  let F := Sheaf.moduleDirectImage ε
  let D := X.relativeDifferentials R
  let B := (sheafDifferentialPair φ.structureMap).1
  let augPair := cotangentDegreeZeroAugmentation_existsUnique φ.structureMap
  let aug := DerivedCategory.Q.map augPair.choose
  let γ := (H₀).map aug ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso
      (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).hom.app B
  have hIsoγ : IsIso γ := by
    have hHom : IsIso ((H₀).map aug) := augPair.choose_spec.2.1
    infer_instance
  letI : IsIso γ := hIsoγ
  let ringMap :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
      ε.structureMap
  obtain ⟨fEt, hfEt⟩ := ordinarySchemeDegreeZeroEtaleDifferentialMap eA s
  obtain ⟨g, hg⟩ := schemeEtaleZariskiModulePresheafMap (inv γ)
  obtain ⟨f, hf, -⟩ := ordinarySchemeDegreeZeroComparisonComposite eA s fEt hfEt g hg
  exact ⟨f, hf⟩

end HodgeAtoms.Stack
