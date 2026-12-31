module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.global_twist_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_chart_comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false in
local notation "Mod(" A ")" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)))

/-- A module morphism on a Deligne–Mumford stack is monic if it is monic on étale neighbourhoods covering each étale scheme chart. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_local_mono"]
theorem forgettingCartier_local_mono {X : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) {M N : Mod(X)} (f : M ⟶ N)
    (h : ∀ (U : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack U) X),
      IsRepresentableWith (HoldsViaSome @Etale) q → ∀ u : U,
      ∃ (V : Scheme.{0}) (b : V ⟶ U), Etale b ∧ u ∈ Set.range b.base ∧
        let v := (schemeStackMap b).vcomp q
        Mono ((dmModulePullback v hX (schemeStack_isDeligneMumford V)).map f)) : Mono f := by
  obtain ⟨U, q, hq_et, hq_surj⟩ := hX.exists_etale_atlas
  refine forgettingCartier_etale_mono hX f (fun _ : PUnit.{1} => U) (fun _ => q) (fun _ => hq_et)
    (coversTop_of_etale_surjective_schemeChart hX U q hq_et hq_surj) (fun _ => ?_)
  have hU : ∀ u : U, ∃ (V : Scheme.{0}) (b : V ⟶ U) (w : V),
      Etale b ∧ b w = u ∧
      Mono ((dmModulePullback ((schemeStackMap b).vcomp q) hX (schemeStack_isDeligneMumford V)).map f) := by
    intro u
    obtain ⟨V, b, hb_et, ⟨w, hw⟩, hmono⟩ := h U q hq_et u
    exact ⟨V, b, w, hb_et, hw, hmono⟩
  choose V b w hb_et hw hmono using hU
  refine forgettingCartier_etale_mono (schemeStack_isDeligneMumford U)
    ((dmModulePullback q hX (schemeStack_isDeligneMumford U)).map f)
    V (fun u => schemeStackMap (b u))
    (fun u => schemeMap_isRepresentableWith (b u) (hb_et u))
    (relativeDmCotangentAffineChart_jointEtaleCharts_coversTop V b hb_et w hw) (fun u => ?_)
  let e := dmModulePullbackComp (schemeStackMap (b u)) q
    (schemeStack_isDeligneMumford (V u)) (schemeStack_isDeligneMumford U) hX
  have hnat :
      (dmModulePullback (schemeStackMap (b u)) (schemeStack_isDeligneMumford U)
          (schemeStack_isDeligneMumford (V u))).map
        ((dmModulePullback q hX (schemeStack_isDeligneMumford U)).map f) ≫ e.hom.app N =
      e.hom.app M ≫
        (dmModulePullback ((schemeStackMap (b u)).vcomp q) hX
          (schemeStack_isDeligneMumford (V u))).map f :=
    e.hom.naturality f
  have : Mono ((dmModulePullback ((schemeStackMap (b u)).vcomp q) hX
      (schemeStack_isDeligneMumford (V u))).map f) := hmono u
  have : Mono (e.hom.app M ≫
      (dmModulePullback ((schemeStackMap (b u)).vcomp q) hX
        (schemeStack_isDeligneMumford (V u))).map f) :=
    mono_comp _ _
  have : Mono ((dmModulePullback (schemeStackMap (b u)) (schemeStack_isDeligneMumford U)
      (schemeStack_isDeligneMumford (V u))).map
      ((dmModulePullback q hX (schemeStack_isDeligneMumford U)).map f) ≫ e.hom.app N) := by
    rw [hnat]
    infer_instance
  exact mono_of_mono _ (e.hom.app N)

end HodgeAtoms.Stack
