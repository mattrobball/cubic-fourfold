module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Sites.CommRingCat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_etale_differential_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_plain_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_inv_map_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_comp_id

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor

set_option linter.style.haveILetI false in
/-- The canonical comparison from the universe-lifted Zariski relative
differentials to the Zariski realization of the etale relative differential
module is an isomorphism and sends the ordinary universal derivation to the
etale universal derivation. -/
@[blueprint "ordinary_scheme_etale_degree_zero_comparison_iso_exists"]
theorem ordinarySchemeEtaleDegreeZeroComparisonIsoExists {R : CommRingCat.{u}} {X A : Scheme.{u}}
    (eA : A ≅ Spec R) (s : X ⟶ A) :
    letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let ε := etaleZariskiRingedToposMorphism X
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let D := X.relativeDifferentials R
    let D_et := (sheafDifferentialPair φ.structureMap).1
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    ∃ c : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val) ≅
        schemeEtaleZariskiModulePresheaf X D_et,
      ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        let d_et := (sheafDifferentialPair φ.structureMap).2
        c.hom.app (op U) (ULift.up ((X.universalDerivation R).d x)) = d_et.d xEt := by
  letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  obtain ⟨f, hf⟩ := ordinarySchemeDegreeZeroEtaleDifferentialMap eA s
  obtain ⟨g, hg⟩ := ordinarySchemeEtaleDegreeZeroComparisonInvMapExists eA s
  have hfg : f ≫ g = 𝟙 _ := by
    apply ordinarySchemeEtaleDegreeZeroComparisonPlainExt (f ≫ g) (Iso.refl _)
    intro U x
    change g.app (op U) (f.app (op U) (ULift.up ((X.universalDerivation R).d x))) =
      ULift.up ((X.universalDerivation R).d x)
    rw [hf U x]
    exact hg U x
  have hgf : g ≫ f = 𝟙 _ :=
    ordinarySchemeEtaleDegreeZeroComparisonCompId eA s f g hf hg
  exact ⟨⟨f, g, hfg, hgf⟩, fun U x => hf U x⟩

end HodgeAtoms.Stack
