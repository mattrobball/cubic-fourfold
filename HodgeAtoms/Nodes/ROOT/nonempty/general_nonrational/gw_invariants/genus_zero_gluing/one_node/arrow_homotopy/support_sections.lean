module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.module_chart
import TauCeti.LinearAlgebra.Dimension.BaseChange

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

variable {X Y : StackInGroupoids.{u}}

set_option quotPrecheck false in
local notation "cfs[" X "," V "]" =>
  CommRingCat.Hom.hom ((toSheafify (etaleTopology (StackInGroupoids.toSchPseudofunctor X))
    (structurePresheaf (StackInGroupoids.toSchPseudofunctor X))).app (op V))

/-- The map from functions on a chart to sections of the structure sheaf has the values of `chartRingSection`. -/
theorem chartFunctionSection_apply (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (g : globalFunctions V.V.obj) :
    cfs[X,V] g = chartRingSection X V g :=
  (chartRingSection_eq X V g).symm

/-- The section defined by a function restricts to the section defined by its pullback. -/
theorem chartFunctionSection_restrict {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (j : V' ⟶ V)
    (g : globalFunctions V.V.obj) :
    ((structureSheafCommRing X.toSchPseudofunctor).obj.map j.op).hom (cfs[X,V] g) =
      cfs[X,V'] (globalFunctionsMap (EtaleSiteHom.φ j).hom g) :=
  (ConcreteCategory.congr_hom ((toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)).naturality j.op) g).symm

/-- If a quasi-coherent module has no sections over an affine étale chart `V`, its pullback has none over an affine
étale chart mapping to `V`. -/
theorem subsingleton_pullback_sections (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
    (s : (sectionPairPresheaf f V hX hY).obj (op W)) (h : Subsingleton (M.val.obj (op V))) :
    Subsingleton (((dmModulePullback f hX hY).obj M).val.obj (op W)) := by
  let : Module (globalFunctions W.V.obj) (((dmModulePullback f hX hY).obj M).val.obj (op W)) := Module.compHom _
    (show globalFunctions W.V.obj →+*
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op W) from cfs[Y,W])
  have hz : ∀ m, etaleSectionPullbackPub f hX hY M V W s m = 0 := by
    intro m
    have h1 := etaleSectionPullbackPub_add f hX hY M V W s 0 0
    rw [add_zero, left_eq_add] at h1
    rwa [Subsingleton.elim m 0]
  obtain ⟨g, -, hg⟩ := etaleSectionPullback_existsUnique f hX hY M hM V hV W hW s
    (((dmModulePullback f hX hY).obj M).val.obj (op W)) (fun _ => 0)
    (fun _ _ => (add_zero 0).symm) (fun _ _ => (smul_zero _).symm)
  have h₁ := hg (fun z => z) ⟨fun _ _ => rfl, fun c z =>
    congrArg (· • z) (chartFunctionSection_apply W c).symm, hz⟩
  have h₂ := hg (fun _ => 0) ⟨fun _ _ => (add_zero 0).symm, fun _ _ => (smul_zero _).symm, fun _ => rfl⟩
  exact ⟨fun a b => (congrFun (h₁.trans h₂.symm) a).trans (congrFun (h₁.trans h₂.symm) b).symm⟩

/-- If the pullback of a quasi-coherent module has no sections over an affine étale chart `W` mapping to `V`, and the
sections of the module over `V` form a finite module, then every prime of the functions on `W` misses the pullback of
some function on `V` which kills these sections. -/
theorem exists_function_annihilating (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
    (s : (sectionPairPresheaf f V hX hY).obj (op W))
    (hf : Module.Finite ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)) (M.val.obj (op V)))
    (h : Subsingleton (((dmModulePullback f hX hY).obj M).val.obj (op W)))
    (q : Ideal (globalFunctions W.V.obj)) [q.IsPrime] :
    ∃ c : globalFunctions V.V.obj, globalFunctionsMap s.1.hom c ∉ q ∧
      ∀ m : M.val.obj (op V), chartRingSection X V c • m = 0 := by
  let m₀ : Module (globalFunctions V.V.obj) (M.val.obj (op V)) := Module.compHom _
    (show globalFunctions V.V.obj →+*
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op V) from cfs[X,V])
  have hsm : ∀ (c : globalFunctions V.V.obj) (m : M.val.obj (op V)), c • m = chartRingSection X V c • m :=
    fun c m => congrArg (· • m) (chartFunctionSection_apply V c)
  have hfin : Module.Finite (globalFunctions V.V.obj) (M.val.obj (op V)) := by
    refine moduleFinite_of_surjective_action (cfs[X,V]) ?_ (fun _ _ => rfl) hf
    intro y
    obtain ⟨c, hc⟩ := (chartRingSection_bijective X V).2 y
    exact ⟨c, (chartFunctionSection_apply V c).trans hc⟩
  obtain ⟨c, hc, hc'⟩ := exists_annihilator_not_mem (M := M.val.obj (op V)) (globalFunctionsMap s.1.hom) q
    (fun g ga gs x => by
      obtain ⟨g', ⟨h0, -, h2⟩, -⟩ := etaleSectionPullback_existsUnique f hX hY M hM V hV W hW s q.ResidueField g ga
        (fun a x => by rw [← hsm, gs, Algebra.smul_def])
      have h3 : g' 0 = 0 := by
        have h4 := h0 0 0
        rwa [add_zero, left_eq_add] at h4
      exact (h2 x).symm.trans ((congrArg g' (h.elim (etaleSectionPullbackPub f hX hY M V W s x) 0)).trans h3))
  exact ⟨c, hc, fun m => (hsm c m).symm.trans (hc' m)⟩

/-- If a function on an affine étale chart kills the sections of a quasi-coherent module and becomes invertible on a
smaller affine étale chart, the module has no sections there. -/
theorem subsingleton_sections_of_isUnit (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (hV : IsAffineEtaleObject V)
    (hV' : IsAffineEtaleObject V') (j : V' ⟶ V) (c : globalFunctions V.V.obj)
    (hc : IsUnit (globalFunctionsMap (EtaleSiteHom.φ j).hom c))
    (h : ∀ m : M.val.obj (op V), chartRingSection X V c • m = 0) : Subsingleton (M.val.obj (op V')) := by
  let O := (structureSheafCommRing X.toSchPseudofunctor).obj
  letI : Algebra (O.obj (op V)) (O.obj (op V')) := (O.map j.op).hom.toAlgebra
  letI : Module (O.obj (op V)) (M.val.obj (op V')) := Module.compHom _ (O.map j.op).hom
  have : IsScalarTower (O.obj (op V)) (O.obj (op V')) (M.val.obj (op V')) :=
    ⟨fun a b n => mul_smul ((O.map j.op).hom a) b n⟩
  have hb := etaleAffineSectionsBaseChange hX hM hV hV' j
  have hu : IsUnit (cfs[X,V'] (globalFunctionsMap (EtaleSiteHom.φ j).hom c)) := hc.map _
  have hz : ∀ m : M.val.obj (op V), (show M.val.obj (op V') from (M.val.map j.op).hom m) = 0 := by
    intro m
    let r : O.obj (op V) := cfs[X,V] c
    have h1 : (show M.val.obj (op V') from (M.val.map j.op).hom (r • m)) =
        ((O.map j.op).hom r) • (show M.val.obj (op V') from (M.val.map j.op).hom m) :=
      (M.val.map j.op).hom.map_smul r m
    have h2 : r • m = 0 := (congrArg (· • m) (chartFunctionSection_apply V c)).trans (h m)
    have h3 : (O.map j.op).hom r = cfs[X,V'] (globalFunctionsMap (EtaleSiteHom.φ j).hom c) :=
      chartFunctionSection_restrict j c
    have h4 : (show M.val.obj (op V') from (M.val.map j.op).hom (r • m)) = 0 :=
      (congrArg (M.val.map j.op).hom h2).trans (map_zero _)
    rw [h4, h3] at h1
    exact (hu.smul_eq_zero).1 h1.symm
  have key : ∀ n : M.val.obj (op V'), n = 0 := by
    intro n
    induction n using hb.inductionOn with
    | tmul m => exact hz m
    | smul r n hn => rw [hn, smul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- Finiteness of the sections of a quasi-coherent module passes to smaller affine étale charts. -/
theorem affineSections_finite_of_hom (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (hV : IsAffineEtaleObject V)
    (hV' : IsAffineEtaleObject V') (j : V' ⟶ V)
    (hf : Module.Finite ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)) (M.val.obj (op V))) :
    Module.Finite ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V')) (M.val.obj (op V')) := by
  let O := (structureSheafCommRing X.toSchPseudofunctor).obj
  letI : Algebra (O.obj (op V)) (O.obj (op V')) := (O.map j.op).hom.toAlgebra
  letI : Module (O.obj (op V)) (M.val.obj (op V')) := Module.compHom _ (O.map j.op).hom
  have : IsScalarTower (O.obj (op V)) (O.obj (op V')) (M.val.obj (op V')) :=
    ⟨fun a b n => mul_smul ((O.map j.op).hom a) b n⟩
  have hb := etaleAffineSectionsBaseChange hX hM hV hV' j
  exact hb.finite

end HodgeAtoms.Stack
