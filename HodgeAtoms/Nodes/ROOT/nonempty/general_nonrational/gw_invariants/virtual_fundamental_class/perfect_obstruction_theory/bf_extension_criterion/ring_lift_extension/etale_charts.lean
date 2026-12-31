module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import StacksFrontier.CategoryTheory.FiberedInGroupoids.CostructuredArrowTerminalPullback
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affineEtaleChartFamily
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.dm_total_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.fibred_groupoid_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.etale_chart_overlap

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The morphism from a scheme `S` classified by the restriction of `x` along `f : S ⟶ T` is the
morphism of scheme stacks given by `f` followed by the morphism classified by `x`. -/
theorem nonempty_classifying_restrict_iso (X : StackInGroupoids.{u}) {S T : Scheme.{u}} (f : S ⟶ T)
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    Nonempty ((show (schemeStack S).toSchPseudofunctor ⟶ X.toSchPseudofunctor from
        (HodgeAtoms.schemeStackMap f).vcomp ((StackInGroupoids.yonedaEquiv T X).inverse.obj x)) ≅
      (StackInGroupoids.yonedaEquiv S X).inverse.obj
        ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)) := by
  let E := StackInGroupoids.yonedaEquiv T X
  obtain ⟨e⟩ := eval_vcomp_schemeStackMap f (E.inverse.obj x)
  exact ⟨(StackInGroupoids.yonedaEquiv S X).unitIso.app _ ≪≫
    (StackInGroupoids.yonedaEquiv S X).inverse.mapIso
      (e ≪≫ (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (E.counitIso.app x))⟩

/-- The restriction of an étale chart of a stack along an étale morphism is an étale chart. -/
theorem isEtaleChart_of_hom {X : StackInGroupoids.{u}} {w v : CoGrothendieck X.toSchPseudofunctor}
    (s : w ⟶ v) (hs : Etale s.base)
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      ((StackInGroupoids.yonedaEquiv v.base X).inverse.obj v.fiber)) :
    IsRepresentableWith (HoldsViaSome @Etale)
      ((StackInGroupoids.yonedaEquiv w.base X).inverse.obj w.fiber) := by
  have hiso : IsIso s.fiber := (X.isGroupoid w.base).all_isIso _
  obtain ⟨e⟩ := nonempty_classifying_restrict_iso X s.base v.fiber
  have h1 := isRepresentableWith_etale_ofPresheafHom_vcomp s.base _ hv
  have h2 : IsRepresentableWith (HoldsViaSome @Etale) ((HodgeAtoms.schemeStackMap s.base).vcomp
      ((StackInGroupoids.yonedaEquiv v.base X).inverse.obj v.fiber)) := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact h1
  exact isRepresentableWith_of_iso
    (e ≪≫ (StackInGroupoids.yonedaEquiv w.base X).inverse.mapIso (asIso s.fiber).symm) h2

/-- A morphism of the total category of a stack restricts, near a point of the base of its source,
to a morphism between objects over affine open subschemes. -/
private theorem exists_affine_shrink {X : StackInGroupoids.{u}}
    {q w : CoGrothendieck X.toSchPseudofunctor} (k : q ⟶ w) (y : q.base) :
    ∃ (q₀ w₀ : CoGrothendieck X.toSchPseudofunctor) (e : q₀ ⟶ q) (k₀ : q₀ ⟶ w₀) (j : w₀ ⟶ w),
      IsAffine q₀.base ∧ IsAffine w₀.base ∧ Etale e.base ∧ Etale j.base ∧
        y ∈ Set.range e.base ∧ k₀ ≫ j = e ≫ k := by
  have hg := totalCategory_isFiberedInGroupoids X
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := w.base.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (k.base y)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ := q.base.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ (k.base ⁻¹ᵁ U : Set q.base) from hyU) (k.base ⁻¹ᵁ U).isOpen
  obtain ⟨q₀, hq₀, e, he⟩ := hg.exists_lift_eqToHom q (Scheme.Opens.ι V)
  obtain ⟨w₀, hw₀, j, hj⟩ := hg.exists_lift_eqToHom w (Scheme.Opens.ι U)
  have hVaff : IsAffine V := hV
  have hUaff : IsAffine U := hU
  have hfac : IsOpenImmersion.lift (Scheme.Opens.ι U) ((Scheme.Opens.ι V) ≫ k.base) (by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      simpa using hVU) ≫ (Scheme.Opens.ι U) = (Scheme.Opens.ι V) ≫ k.base := IsOpenImmersion.lift_fac _ _ _
  have hq₁ : q₀.base = (V : Scheme.{u}) := hq₀
  have hw₁ : w₀.base = (U : Scheme.{u}) := hw₀
  have he' : e.base = eqToHom hq₁ ≫ Scheme.Opens.ι V := he
  have hj' : j.base = eqToHom hw₁ ≫ Scheme.Opens.ι U := hj
  obtain ⟨k₀, -, hk₀⟩ := exists_fill hg j (e ≫ k)
    (eqToHom hq₁ ≫ IsOpenImmersion.lift (Scheme.Opens.ι U) (Scheme.Opens.ι V ≫ k.base) _ ≫
      eqToHom hw₁.symm) (by
      change (eqToHom hq₁ ≫ _ ≫ eqToHom hw₁.symm) ≫ j.base = e.base ≫ k.base
      rw [he', hj', Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, hfac])
  refine ⟨q₀, w₀, e, k₀, j, ?_, ?_, ?_, ?_, ?_, hk₀⟩
  · rw [hq₁]
    exact hVaff
  · rw [hw₁]
    exact hUaff
  · rw [he']
    infer_instance
  · rw [hj']
    infer_instance
  · have h1 : eqToHom hq₁.symm ≫ e.base = Scheme.Opens.ι V := by
      rw [he', eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact ⟨(eqToHom hq₁.symm : (V : Scheme.{u}) ⟶ q₀.base) ⟨y, hyV⟩,
      (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun m : (V : Scheme.{u}) ⟶ q.base =>
        m ⟨y, hyV⟩) h1)⟩

/-- Every object of a Deligne-Mumford stack maps, étale locally on its base, to an affine étale
chart. -/
theorem exists_affine_etaleChart {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (x : CoGrothendieck X.toSchPseudofunctor) (y : x.base) :
    ∃ (r v : CoGrothendieck X.toSchPseudofunctor) (a : r ⟶ x) (_ : r ⟶ v),
      (IsAffine v.base ∧ IsRepresentableWith (HoldsViaSome @Etale)
        ((StackInGroupoids.yonedaEquiv v.base X).inverse.obj v.fiber)) ∧
      IsAffine r.base ∧ Etale a.base ∧ y ∈ Set.range a.base := by
  obtain ⟨U, a, haE, haS⟩ := hX.exists_etale_atlas
  obtain ⟨V, e, s, -, he, ⟨y₀, hy₀⟩, ⟨θ⟩⟩ := exists_affine_etale_lift_through_atlas a haE haS
    ((StackInGroupoids.yonedaEquiv x.base X).inverse.obj x.fiber) y
  let v₀ : CoGrothendieck X.toSchPseudofunctor :=
    ⟨U, (StackInGroupoids.yonedaEquiv U X).functor.obj a⟩
  have hv₀ : IsRepresentableWith (HoldsViaSome @Etale)
      ((StackInGroupoids.yonedaEquiv v₀.base X).inverse.obj v₀.fiber) :=
    isRepresentableWith_of_iso ((StackInGroupoids.yonedaEquiv U X).unitIso.app a) haE
  obtain ⟨θ₁⟩ := eval_vcomp_schemeStackMap e
    ((StackInGroupoids.yonedaEquiv x.base X).inverse.obj x.fiber)
  obtain ⟨θ₂⟩ := eval_vcomp_schemeStackMap s a
  let κ : (X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x.fiber ≅
      (X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj v₀.fiber :=
    (X.toSchPseudofunctor.map e.op.toLoc).toFunctor.mapIso
        ((StackInGroupoids.yonedaEquiv x.base X).counitIso.app x.fiber).symm ≪≫
      θ₁.symm ≪≫ (StackInGroupoids.yonedaEquiv V X).functor.mapIso θ ≪≫ θ₂
  let r : CoGrothendieck X.toSchPseudofunctor :=
    ⟨V, (X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x.fiber⟩
  let a' : r ⟶ x := ⟨e, 𝟙 _⟩
  let c : r ⟶ v₀ := ⟨s, κ.hom⟩
  have ha' : Etale a'.base := he
  obtain ⟨r₀, v, m, c₀, j, h1, h2, h3, h4, ⟨z, hz⟩, -⟩ := exists_affine_shrink c y₀
  refine ⟨r₀, v, m ≫ a', c₀, ⟨h2, isEtaleChart_of_hom j h4 hv₀⟩, h1, ?_, z, ?_⟩
  · change Etale (m.base ≫ a'.base)
    infer_instance
  · change (m.base ≫ a'.base) z = y
    rw [Scheme.Hom.comp_apply, hz]
    exact hy₀

/-- Two morphisms from one object to étale charts of a stack factor, étale locally on the base,
through one affine étale chart that is étale over the first one. -/
theorem exists_affine_etaleChart_overlap_etale {X : StackInGroupoids.{u}}
    {r v₁ v₂ : CoGrothendieck X.toSchPseudofunctor} (c₁ : r ⟶ v₁) (c₂ : r ⟶ v₂)
    (hv₁ : IsRepresentableWith (HoldsViaSome @Etale)
      ((StackInGroupoids.yonedaEquiv v₁.base X).inverse.obj v₁.fiber))
    (hv₂ : IsRepresentableWith (HoldsViaSome @Etale)
      ((StackInGroupoids.yonedaEquiv v₂.base X).inverse.obj v₂.fiber)) (y : r.base) :
    ∃ (s v : CoGrothendieck X.toSchPseudofunctor) (m : s ⟶ r) (c : s ⟶ v) (n₁ : v ⟶ v₁)
      (n₂ : v ⟶ v₂), (IsAffine v.base ∧ IsRepresentableWith (HoldsViaSome @Etale)
        ((StackInGroupoids.yonedaEquiv v.base X).inverse.obj v.fiber)) ∧ IsAffine s.base ∧
        Etale m.base ∧ Etale n₁.base ∧ y ∈ Set.range m.base ∧ c ≫ n₁ = m ≫ c₁ ∧ c ≫ n₂ = m ≫ c₂ := by
  obtain ⟨w, s₁, s₂, hs₁, hw⟩ := exists_etale_overlap v₂ v₁ hv₂
  obtain ⟨q, e, k, heE, heS, hk₁, hk₂⟩ := hw r c₁ c₂
  obtain ⟨y₀, hy₀⟩ := heS.surj y
  obtain ⟨q₀, v, m, c, j, h1, h2, h3, h4, ⟨z, hz⟩, h5⟩ := exists_affine_shrink k y₀
  refine ⟨q₀, v, m ≫ e, c, j ≫ s₁, j ≫ s₂,
    ⟨h2, isEtaleChart_of_hom j h4 (isEtaleChart_of_hom s₁ hs₁ hv₁)⟩, h1, ?_, ?_, ⟨z, ?_⟩, ?_, ?_⟩
  · change Etale (m.base ≫ e.base)
    infer_instance
  · change Etale (j.base ≫ s₁.base)
    infer_instance
  · change (m.base ≫ e.base) z = y
    rw [Scheme.Hom.comp_apply, hz, hy₀]
  · rw [← Category.assoc, h5, Category.assoc, hk₁, Category.assoc]
  · rw [← Category.assoc, h5, Category.assoc, hk₂, Category.assoc]

/-- Two morphisms from one object to étale charts of a stack factor, étale locally on the base,
through one affine étale chart. -/
theorem exists_affine_etaleChart_overlap {X : StackInGroupoids.{u}}
    {r v₁ v₂ : CoGrothendieck X.toSchPseudofunctor} (c₁ : r ⟶ v₁) (c₂ : r ⟶ v₂)
    (hv₁ : IsRepresentableWith (HoldsViaSome @Etale)
      ((StackInGroupoids.yonedaEquiv v₁.base X).inverse.obj v₁.fiber))
    (hv₂ : IsRepresentableWith (HoldsViaSome @Etale)
      ((StackInGroupoids.yonedaEquiv v₂.base X).inverse.obj v₂.fiber)) (y : r.base) :
    ∃ (s v : CoGrothendieck X.toSchPseudofunctor) (m : s ⟶ r) (c : s ⟶ v) (n₁ : v ⟶ v₁)
      (n₂ : v ⟶ v₂), (IsAffine v.base ∧ IsRepresentableWith (HoldsViaSome @Etale)
        ((StackInGroupoids.yonedaEquiv v.base X).inverse.obj v.fiber)) ∧ IsAffine s.base ∧
        Etale m.base ∧ y ∈ Set.range m.base ∧ c ≫ n₁ = m ≫ c₁ ∧ c ≫ n₂ = m ≫ c₂ := by
  obtain ⟨s, v, m, c, n₁, n₂, hv, hA, hE, -, h⟩ :=
    exists_affine_etaleChart_overlap_etale c₁ c₂ hv₁ hv₂ y
  exact ⟨s, v, m, c, n₁, n₂, hv, hA, hE, h⟩

end HodgeAtoms.Stack
