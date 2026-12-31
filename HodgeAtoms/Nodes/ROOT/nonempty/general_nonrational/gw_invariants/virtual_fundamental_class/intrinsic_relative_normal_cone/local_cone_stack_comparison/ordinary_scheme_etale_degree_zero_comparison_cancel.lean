module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_iso_g
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Sites.CommRingCat

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor

set_option backward.isDefEq.respectTransparency false in
/-- Cancellation for the ordinary-to-etale comparison: `g` is an isomorphism,
pointwise equal to the realization `F.map (inv γ)` of the inverse of `γ`, and
`F.map γ` after `F.map (inv γ)` (equivalently after `g`) applied to `c` of the
lifted ordinary derivation recovers the etale derivation along `ringMap`. -/
@[blueprint "ordinary_scheme_etale_degree_zero_comparison_cancel"]
theorem ordinarySchemeEtaleDegreeZeroComparisonCancel {R : CommRingCat.{u}} {X A : Scheme.{u}}
    (eA : A ≅ Spec R) (s : X ⟶ A) :
    letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let ε := etaleZariskiRingedToposMorphism X
    let F := Sheaf.moduleDirectImage ε
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let D := X.relativeDifferentials R
    let D_et := (sheafDifferentialPair φ.structureMap).1
    let d_et := (sheafDifferentialPair φ.structureMap).2
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) (γ : M ⟶ D_et) [IsIso γ],
      ∀ (c : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val) ≅
          schemeEtaleZariskiModulePresheaf X D_et),
        (∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
          c.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)) =
            d_et.d (ringMap.hom.app (op (e.functor.obj U)) (ULift.up x))) →
        ∃ (g : schemeEtaleZariskiModulePresheaf X D_et ⟶ schemeEtaleZariskiModulePresheaf X M),
          IsIso g ∧
          (∀ (U : X.Opens)
              (y : (((Sheaf.moduleDirectImage
                  (etaleZariskiRingedToposMorphism X)).obj D_et).val.obj
                (op (AsSmall.equiv.functor.obj U)))),
            g.app (op U) y =
              (((Sheaf.moduleDirectImage
                  (etaleZariskiRingedToposMorphism X)).map (inv γ)).val.app
                (op (AsSmall.equiv.functor.obj U))) y) ∧
          (∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
            (F.map γ).val.app (op (e.functor.obj U))
              (((F.map (inv γ)).val.app (op (e.functor.obj U)))
                (c.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)))) =
              d_et.d (ringMap.hom.app (op (e.functor.obj U)) (ULift.up x))) ∧
          ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
            (F.map γ).val.app (op (e.functor.obj U))
              (g.app (op U) (c.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)))) =
              d_et.d (ringMap.hom.app (op (e.functor.obj U)) (ULift.up x)) := by
  intro hX' hA' φ' ε' F' e' D' D_et' d_et' ringMap' M γ instγ c hc
  letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  letI : IsIso γ := instγ
  have hMapInv : F'.map (inv γ) = inv (F'.map γ) := Functor.map_inv F' γ
  obtain ⟨g, hg_iso, hgVals⟩ := ordinarySchemeEtaleDegreeZeroComparisonIsoG eA s M γ
  have hcancelGen (J : (AsSmall.{u + 1} X.Opens)ᵒᵖ)
      (z : ((F'.obj D_et').val.obj J)) :
      (F'.map γ).val.app J (((F'.map (inv γ)).val.app J) z) = z := by
    calc (F'.map γ).val.app J (((F'.map (inv γ)).val.app J) z)
        = (F'.map γ).val.app J (((inv (F'.map γ)).val.app J) z) :=
          congrArg _ (congrArg (fun m => (m.val.app J).hom z) hMapInv)
      _ = z :=
          congrArg (fun m => (m.val.app J).hom z) (IsIso.inv_hom_id (F'.map γ))
  refine ⟨g, hg_iso, ?_, ?_, ?_⟩
  · intro U y
    exact hgVals U y
  · intro U x
    exact (hcancelGen _ (c.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)))).trans
      (hc U x)
  · intro U x
    have step1 := hgVals U (c.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)))
    exact (congrArg (fun w => (F'.map γ).val.app (op (e'.functor.obj U)) w) step1).trans
      ((hcancelGen _ (c.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)))).trans
        (hc U x))
end HodgeAtoms.Stack
