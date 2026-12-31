module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_lifts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_etale_exact
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_chart_site
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafifiedDirectSum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
import Mathlib.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Unit[" X "]" =>
  SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

local notation "Ch[" A "," v "," hv "]" =>
  (AlgebraicSpaceEtaleObject.mk (AlgSpace.ofScheme.obj A) v hv)

/-- A pullback of a quasi-coherent module vanishes when every point of the source is sent to a chart of the target over
which the module has no sections. -/
theorem isZero_pullback_of_empty_charts {X Y : StackInGroupoids.{0}} (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (M : DifferentialStackModules X)
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M)
    (h : ∀ z : StackPoints Y, ∃ (A : Scheme.{0}) (_ : IsAffine A) (v : StackInGroupoids.Hom (schemeStack A) X)
      (hv : IsRepresentableWith (HoldsViaSome @Etale) v) (a : A),
      StackPoints.ofScheme v a = stackPointsMap f z ∧ Subsingleton (M.val.obj (op Ch[A, v, hv]))) :
    IsZero ((dmModulePullback f hX hY).obj M) := by
  refine isZero_of_etaleCover hY _ fun U s => ?_
  let c : (schemeStack U.U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap U.chart.inv.hom ≫
      (U.object.v : (ofAlgSpace U.object.V).toSchPseudofunctor ⟶ _)
  have hc : IsRepresentableWith (HoldsViaSome @Etale) c :=
    compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff U.chart.inv).1 (iso_isEtaleSpaceHom U.chart.symm))
      U.object.isEtale
  let b : (Ch[U.U, c, hc] : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶ U.object :=
    (⟨U.chart.inv, Iso.refl _⟩ : EtaleSiteHom _ _)
  have key : ∀ y : U.U, ∃ (O : Scheme.{0}) (p : O ⟶ U.U) (_ : Etale p) (o : O)
      (hw : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap p).vcomp c)), p o = y ∧
      Subsingleton (((dmModulePullback f hX hY).obj M).val.obj (op Ch[O, (schemeStackMap p).vcomp c, hw])) := by
    intro y
    obtain ⟨A, hA, v, hv, a, ha, hs⟩ := h (StackPoints.ofScheme c y)
    obtain ⟨O, hO, p, hp, k, o, hw, t, ho, -, -⟩ := exists_chart_pair f hX hY c hc v hv y a ha
    exact ⟨O, p, hp, o, hw, ho, subsingleton_pullback_sections f hX hY M hM _
      (isAffineEtaleObject_schemeChart v hv) _ (isAffineEtaleObject_schemeChart _ hw) t hs⟩
  choose O p hp o hw ho hs using key
  let g : ∀ y : U.U, (Ch[O y, (schemeStackMap (p y)).vcomp c, hw y] :
      AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶ U.object := fun y =>
    (⟨AlgSpace.ofScheme.map (p y), Iso.refl _⟩ : EtaleSiteHom _ Ch[U.U, c, hc]) ≫ b
  refine ⟨U.U, _, g, ⟨?_, fun x => ?_⟩, fun y => (hs y).elim _ _⟩
  · rintro _ _ ⟨y⟩
    have := hp y
    exact isEtaleSpaceHom_comp _ _ (isEtaleSpaceHom_ofSchemeMap (p y)) (iso_isEtaleSpaceHom U.chart.symm)
  · obtain ⟨y, hy⟩ := exists_schemePoint_eq U.U (Points.map U.chart.hom.hom x)
    refine ⟨_, g y, ⟨y⟩, schemePoint (O y) (o y), ?_⟩
    have h1 : (EtaleSiteHom.φ (g y)).hom = yoneda.map (p y) ≫ U.chart.inv.hom := rfl
    have h2 : U.chart.hom.hom ≫ U.chart.inv.hom = 𝟙 _ := congrArg InducedCategory.Hom.hom U.chart.hom_inv_id
    rw [h1, points_map_comp, schemePoint_map, ho, hy, ← points_map_comp, h2, points_map_id]

/-- If a pullback of a quasi-coherent module of finite type vanishes, every point of the source is sent to a chart of
the target over which the module has no sections. -/
theorem exists_empty_chart_of_isZero_pullback {X Y : StackInGroupoids.{0}} (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (M : DifferentialStackModules X)
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M) (hf : M.IsFiniteType)
    (h : IsZero ((dmModulePullback f hX hY).obj M)) (z : StackPoints Y) :
    ∃ (A : Scheme.{0}) (_ : IsAffine A) (v : StackInGroupoids.Hom (schemeStack A) X)
      (hv : IsRepresentableWith (HoldsViaSome @Etale) v) (a : A),
      StackPoints.ofScheme v a = stackPointsMap f z ∧ Subsingleton (M.val.obj (op Ch[A, v, hv])) := by
  obtain ⟨T, hT, c, hc, y, rfl⟩ := exists_affine_etale_chart_point hY z
  obtain ⟨A, hA, v, hv, a, ha, hfin⟩ := exists_finite_chart_point hX M hM hf
    (stackPointsMap f (StackPoints.ofScheme c y))
  obtain ⟨O, hO, p, hp, k, o, hw, s, ho, hs, hk⟩ := exists_chart_pair f hX hY c hc v hv y a ha
  let q : globalFunctions (yoneda.obj O) →+* O.residueField o :=
    (O.evaluation ⊤ o trivial).hom.comp (representedGlobalSectionsEvaluation O).toRingHom
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  obtain ⟨r, hr, hr'⟩ := exists_function_annihilating f hX hY M hM _ (isAffineEtaleObject_schemeChart v hv) _
    (isAffineEtaleObject_schemeChart _ hw) s hfin (Stacks.subsingleton_of_isZero h _) (RingHom.ker q)
  rw [hs] at hr
  have h1 : O.evaluation ⊤ o trivial (k.appTop.hom (representedGlobalSectionsEvaluation A r)) ≠ 0 := by
    rw [representedGlobalSectionsEvaluation_map]
    exact fun h0 => hr (RingHom.mem_ker.2 h0)
  have h2 : k o ∈ A.basicOpen (representedGlobalSectionsEvaluation A r) := by
    have h3 := (O.evaluation_ne_zero_iff_mem_basicOpen o trivial _).1 h1
    have h4 := Scheme.preimage_basicOpen_top k (representedGlobalSectionsEvaluation A r)
    have h5 : o ∈ k ⁻¹ᵁ A.basicOpen (representedGlobalSectionsEvaluation A r) := by rw [h4]; exact h3
    exact h5
  obtain ⟨A', hA', v', hv', a', ha', hs'⟩ := exists_empty_chart_of_annihilated hX M hM v hv r hr' (k o) h2
  exact ⟨A', hA', v', hv', a', ha'.trans hk, hs'⟩

/-- The support of a quasi-coherent module `W` of finite type on a separated finite-type
Deligne–Mumford stack is a closed substack: `W` vanishes on the open complement, and every map along which `W`
pulls back to zero factors through that complement. -/
theorem exists_moduleSupport {Z : StackOver S} (hZ : IsSeparatedDMFiniteType Z)
    (W : DifferentialStackModules Z.X)
    (hq : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) W)
    (hf : W.IsFiniteType) :
    ∃ T : ClosedSubstack Z.X,
      (∀ hU : IsDeligneMumford (T.openComplement Z).1.X,
        IsZero ((dmModulePullback (T.openComplement Z).2.left hZ.1 hU).obj W)) ∧
      ∀ {G : StackOver S} (hG : IsDeligneMumford G.X) (g : StackOver.Hom G Z),
        IsZero ((dmModulePullback g.left hZ.1 hG).obj W) →
          ∃ g' : StackOver.Hom G (T.openComplement Z).1,
            g'.left.vcomp (T.openComplement Z).2.left = g.left := by
  let O : Set (StackPoints Z.X) := {z | ∃ (A : Scheme.{0}) (_ : IsAffine A)
    (v : StackInGroupoids.Hom (schemeStack A) Z.X) (hv : IsRepresentableWith (HoldsViaSome @Etale) v) (a : A),
    StackPoints.ofScheme v a = z ∧ Subsingleton (W.val.obj (op Ch[A, v, hv]))}
  have hO : @IsOpen _ (StackPoints.instTopologicalSpace Z.X) O := by
    rw [@isOpen_iff_forall_mem_open]
    rintro z ⟨A, hA, v, hv, a, rfl, hs⟩
    refine ⟨Set.range (StackPoints.ofScheme v), ?_, isOpen_range_ofScheme v hv, ⟨a, rfl⟩⟩
    rintro _ ⟨a', rfl⟩
    exact ⟨A, hA, v, hv, a', rfl, hs⟩
  obtain ⟨T, hT⟩ := exists_closedSubstack_with_point_range hZ Oᶜ
    (by
      rw [dmFiniteTypeProperStacks_pointsTopology]
      exact (@isClosed_compl_iff _ (StackPoints.instTopologicalSpace Z.X) O).2 hO)
  refine ⟨T, fun hU => isZero_pullback_of_empty_charts _ hZ.1 hU W hq fun z => ?_, fun hG g hg =>
    liftOpenComplement_of_points T g fun x hx => ?_⟩
  · have h1 : stackPointsMap (T.openComplement Z).2.left z ∈ (Set.range (stackPointsMap (T.inclusionOver Z).left))ᶜ := by
      rw [← range_openComplement_eq]
      exact ⟨z, rfl⟩
    rw [hT, compl_compl] at h1
    exact h1
  · rw [hT] at hx
    exact hx (exists_empty_chart_of_isZero_pullback g.left hZ.1 hG W hq hf hg x)

end HodgeAtoms.Stack
