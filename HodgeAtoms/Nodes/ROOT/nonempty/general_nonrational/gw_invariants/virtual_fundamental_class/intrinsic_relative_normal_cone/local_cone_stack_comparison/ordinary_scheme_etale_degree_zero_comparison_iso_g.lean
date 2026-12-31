module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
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
/-- The Zariski realization of an isomorphism of etale module sheaves, as built
by the realization functor, is an isomorphism. -/
@[blueprint "ordinary_scheme_etale_degree_zero_comparison_iso_g"]
theorem ordinarySchemeEtaleDegreeZeroComparisonIsoG {R : CommRingCat.{u}} {X A : Scheme.{u}}
    (eA : A ≅ Spec R) (s : X ⟶ A) :
    letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let ε := etaleZariskiRingedToposMorphism X
    let F := Sheaf.moduleDirectImage ε
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let D_et := (sheafDifferentialPair φ.structureMap).1
    ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) (γ : M ⟶ D_et),
      [IsIso γ] →
      ∃ (g : schemeEtaleZariskiModulePresheaf X D_et ⟶ schemeEtaleZariskiModulePresheaf X M),
        IsIso g ∧ ∀ (U : X.Opens)
          (x : ((Sheaf.moduleDirectImage
            (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).obj D_et).val.obj
              (op (AsSmall.equiv.functor.obj U))),
          g.app (op U) x = ((Sheaf.moduleDirectImage
            (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).map (inv γ)).val.app
            (op (AsSmall.equiv.functor.obj U)) x := by
  intro hX' hA' φ' ε' F' e' D_et' M γ _
  rename_i inst
  have hMapInv : F'.map (inv γ) = inv (F'.map γ) := Functor.map_inv F' γ
  obtain ⟨g, hg⟩ := schemeEtaleZariskiModulePresheafMap (inv γ)
  obtain ⟨g', hg'⟩ := schemeEtaleZariskiModulePresheafMap γ
  have hg_id_vals (V : X.Opens)
      (x : ↥((schemeEtaleZariskiModulePresheaf X ((sheafDifferentialPair φ'.structureMap).1)).obj (op V))) :
      g'.app (op V) (g.app (op V) x) = x := by
    have e1 := hg V x
    have e2 : g'.app (op V) (g.app (op V) x) =
        ((F'.map γ).val.app (op (e'.functor.obj V))) (g.app (op V) x) := hg' V _
    have e4 : ((F'.map γ).val.app (op (e'.functor.obj V))) (g.app (op V) x) =
        ((F'.map γ).val.app (op (e'.functor.obj V)))
          (((F'.map (inv γ)).val.app (op (e'.functor.obj V))) x) := congrArg _ e1
    have e3 : ((F'.map γ).val.app (op (e'.functor.obj V)))
        (((F'.map (inv γ)).val.app (op (e'.functor.obj V))) x) = x := by
      rw [hMapInv]
      exact congrArg (fun m => (m.val.app (op (e'.functor.obj V))).hom x)
        (IsIso.inv_hom_id (F'.map γ))
    exact e2.trans (e4.trans e3)
  have hg'_id_vals (V : X.Opens)
      (x : ↥((schemeEtaleZariskiModulePresheaf X M).obj (op V))) :
      g.app (op V) (g'.app (op V) x) = x := by
    have e1 := hg' V x
    have e2 : g.app (op V) (g'.app (op V) x) =
        ((F'.map (inv γ)).val.app (op (e'.functor.obj V))) (g'.app (op V) x) := hg V _
    have e4 : ((F'.map (inv γ)).val.app (op (e'.functor.obj V))) (g'.app (op V) x) =
        ((F'.map (inv γ)).val.app (op (e'.functor.obj V)))
          (((F'.map γ).val.app (op (e'.functor.obj V))) x) := congrArg _ e1
    have e3 : ((F'.map (inv γ)).val.app (op (e'.functor.obj V)))
        (((F'.map γ).val.app (op (e'.functor.obj V))) x) = x := by
      rw [hMapInv]
      exact congrArg (fun m => (m.val.app (op (e'.functor.obj V))).hom x)
        (IsIso.hom_inv_id (F'.map γ))
    exact e2.trans (e4.trans e3)
  have hg_id : g ≫ g' = 𝟙 _ := by
    apply PresheafOfModules.hom_ext
    intro U
    obtain ⟨V⟩ := U
    ext x
    change (g'.app (op V)) ((g.app (op V)) x) = x
    exact hg_id_vals V x
  have hg'_id : g' ≫ g = 𝟙 _ := by
    apply PresheafOfModules.hom_ext
    intro U
    obtain ⟨V⟩ := U
    ext x
    change (g.app (op V)) ((g'.app (op V)) x) = x
    exact hg'_id_vals V x
  exact ⟨g, ⟨g', hg_id, hg'_id⟩, hg⟩

end HodgeAtoms.Stack
