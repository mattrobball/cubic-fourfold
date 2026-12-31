module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_plain_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_iso_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_cancel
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
/-- Write `D_et` for the relative differential module on the small étale site and `d_et` for
its universal derivation, as specified by the differential pair of the induced morphism of
étale ringed topoi. A comparison from the universe-lifted Zariski relative differentials to
the Zariski realization of a module is an isomorphism when it sends the ordinary universal
derivation to `d_et` under the given identification. -/
@[blueprint "ordinary_scheme_etale_degree_zero_comparison_inv"]
theorem ordinarySchemeEtaleDegreeZeroComparisonInv {R : CommRingCat.{u}} {X A : Scheme.{u}}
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
    ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
      (γ : M ⟶ D_et), IsIso γ →
      ∀ f : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val) ⟶
        schemeEtaleZariskiModulePresheaf X M,
      (∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        (F.map γ).val.app J (f.app (op U) (ULift.up ((X.universalDerivation R).d x))) =
          d_et.d xEt) →
      IsIso f := by
  intro hX hA φ ε F e D D_et d_et ringMap M γ hγ f hf
  letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  letI : IsIso γ := hγ
  obtain ⟨c, hc⟩ := ordinarySchemeEtaleDegreeZeroComparisonIsoExists eA s
  obtain ⟨g, hg_iso, _hgChar, _hgLit, hgF⟩ :=
    ordinarySchemeEtaleDegreeZeroComparisonCancel eA s M γ c hc
  letI : IsIso g := hg_iso
  let b := Iso.trans c (asIso g)
  have hmap_inj (U : X.Opens) : Function.Injective
      (fun z => (F.map γ).val.app (op (e.functor.obj U)) z) := by
    let J := op (e.functor.obj U)
    let eγ := asIso (F.map γ)
    let eγJ := (SheafOfModules.evaluation _ J).mapIso eγ
    change Function.Injective eγJ.hom
    exact (ModuleCat.mono_iff_injective _).mp (by infer_instance)
  have hbase (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)) :
      f.app (op U) (ULift.up ((X.universalDerivation R).d x)) =
        b.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)) := by
    apply hmap_inj U
    have h₁ := hf U x
    have h₂ : (F.map γ).val.app (op (e.functor.obj U))
        (b.hom.app (op U) (ULift.up ((X.universalDerivation R).d x))) =
        d_et.d (ringMap.hom.app (op (e.functor.obj U)) (ULift.up x)) := hgF U x
    exact h₁.trans h₂.symm
  have htop : f = b.hom :=
    ordinarySchemeEtaleDegreeZeroComparisonPlainExt f b hbase
  rw [htop]
  exact ⟨b.inv, b.hom_inv_id, b.inv_hom_id⟩
