module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_hodge_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The scheme of arrows of a separated DM chart gives a natural, pointwise
surjective family of overlap points, compatible with the two projections. -/
@[blueprint "chart_overlap_scheme_presentation"]
theorem chartOverlapSchemePresentation {B : Scheme.{u}} (X : StackOver B)
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    {U : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let Uobj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj U, t, ht⟩
    let hW : IsAlgebraicSpace (chartFibrePresheaf Uobj Uobj) :=
      chartFibrePresheaf_isAlgebraicSpace X.X hDM Uobj Uobj
    let hv : IsRepresentableWith (HoldsViaSome @Etale)
        (show (ofAlgSpace ⟨chartFibrePresheaf Uobj Uobj, hW⟩).toSchPseudofunctor ⟶
            X.X.toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom (chartFibreFst Uobj Uobj) ≫ Uobj.v) :=
      compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale Uobj Uobj hW)) ht
    let Robj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
      chartFibreObject hW hv
    let π1 : Robj ⟶ Uobj := chartFibreProj₁ hW hv
    let π2 : Robj ⟶ Uobj := chartFibreProj₂ hW hv
    ∃ (uB : U ⟶ B) (G : Scheme.{u}) (s t' : G ⟶ U) (d : U ⟶ G)
      (h : s ≫ uB = t' ≫ uB)
      (a : ∀ {T : Scheme.{u}}, (T ⟶ G) → (AlgSpace.ofScheme.obj T ⟶ Robj.V)),
      Etale s ∧ Etale t' ∧ IsFinite (pullback.lift s t' h) ∧
      d ≫ s = 𝟙 U ∧ d ≫ t' = 𝟙 U ∧
      (∀ {T : Scheme.{u}} (r : T ⟶ G),
        yoneda.preimage ((a r).hom ≫ (EtaleSiteHom.φ π1).hom) = r ≫ s ∧
        yoneda.preimage ((a r).hom ≫ (EtaleSiteHom.φ π2).hom) = r ≫ t') ∧
      (∀ {S T : Scheme.{u}} (g : S ⟶ T) (r : T ⟶ G),
        a (g ≫ r) = AlgSpace.ofScheme.map g ≫ a r) ∧
      ∀ {T : Scheme.{u}} (γ : AlgSpace.ofScheme.obj T ⟶ Robj.V), ∃ r, a r = γ := by
  intro Uobj hW hv Robj π1 π2
  classical
  -- The structure morphism `U → B` induced by the chart `t`.
  set uB : U ⟶ B := yoneda.preimage (homOfStrongTrans (t.vcomp X.toBase)) with huB
  have hstr : ∀ {T : Scheme.{u}} (x : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      X.str ((t.app ⟨op T⟩).toFunctor.obj x) = pt (yoneda.obj U) x ≫ uB := by
    intro T x
    have h1 : (homOfStrongTrans (t.vcomp X.toBase)).app (op T) (pt (yoneda.obj U) x) =
        pt (yoneda.obj U) x ≫ uB := by
      have h2 : yoneda.map (pt (yoneda.obj U) x) ≫
          homOfStrongTrans (t.vcomp X.toBase) =
          yoneda.map (pt (yoneda.obj U) x ≫ uB) := by
        rw [huB, yoneda.map_comp, yoneda.map_preimage]
      have h3 := congrFun (congrArg (fun α => α.app (op T)) h2) (𝟙 T)
      simpa using h3
    calc X.str ((t.app ⟨op T⟩).toFunctor.obj x)
        = (homOfStrongTrans (t.vcomp X.toBase)).app (op T) (pt (yoneda.obj U) x) :=
          congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B) (op T)) rfl
      _ = pt (yoneda.obj U) x ≫ uB := h1
  set Uov : Over B := Over.mk uB with hUov
  set p : StackOver.Hom ⟨schemeStack Uov.left, schemeStackMap Uov.hom⟩ X :=
    StackOver.Hom.mk' t (fun T x => by
      rw [hstr]
      show pt (yoneda.obj U) x ≫ uB =
        (⟨schemeStack Uov.left, schemeStackMap Uov.hom⟩ : StackOver B).str x
      rw [StackOver.str,
        ← (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T)).symm_apply_apply x,
        schemeStackMap_app_obj_point]
      simp [pt]
      rfl) with hp
  obtain ⟨G0, sOver, tOver, compOver, idOver, invOver,
    isoOfRG, hsid, htid, hsinv, htinv, hscomp, htcomp, _, _, _, _, _,
    hEtS, hEtT, hfinG, hr_nat, hr_surj, hr_inj, hr_id, hr_inv, hr_comp⟩ :=
    StacksKeelMoriHodgeBridge.etaleGroupoidScheme_of_etaleAtlas X hDM
      hSep Uov p (by
        rw [show p.left = t from rfl]
        exact ht)
  have hf12 : tOver.left ≫ uB = sOver.left ≫ uB := tOver.w.trans sOver.w.symm
  let point : ∀ {T : Scheme.{u}}, (T ⟶ G0.left) →
      (chartFibrePresheaf Uobj Uobj).obj (op T) :=
    fun {_} r => ⟨Discrete.mk (r ≫ tOver.left), Discrete.mk (r ≫ sOver.left), isoOfRG r⟩
  let a : ∀ {T : Scheme.{u}}, (T ⟶ G0.left) → (AlgSpace.ofScheme.obj T ⟶ Robj.V) :=
    fun {T} r => (AlgSpace.homFromSchemeEquiv T Robj.V).symm (point r)
  have ha : ∀ {T : Scheme.{u}} (r : T ⟶ G0.left),
      AlgSpace.homFromSchemeEquiv T Robj.V (a r) = point r :=
    fun _ => Equiv.apply_symm_apply _ _
  -- Both the restriction law and surjectivity are equalities of triples
  -- after transport along the two projection equations.
  have eqPoint : ∀ {T : Scheme.{u}} (r : T ⟶ G0.left)
      (y : (chartFibrePresheaf Uobj Uobj).obj (op T))
      (h₁ : r ≫ tOver.left = y.fst.as) (h₂ : r ≫ sOver.left = y.snd.as),
      (isoOfRG r).hom =
        (p.left.app ⟨op T⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
          (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩)) h₁)) ≫ y.iso.hom ≫
        (p.left.app ⟨op T⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
          (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩)) h₂.symm)) →
      point r = y := by
    intro T r y
    rcases y with ⟨⟨x⟩, ⟨z⟩, i⟩
    intro h₁ h₂
    change r ≫ tOver.left = x at h₁
    change r ≫ sOver.left = z at h₂
    subst x z
    intro he
    let F := (p.left.app ⟨op T⟩).toFunctor
    have trim : ∀ (x z : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩)
        (f : F.obj x ⟶ F.obj z), F.map (𝟙 x) ≫ f ≫ F.map (𝟙 z) = f := by
      intro x z f
      exact (congrArg₂ (fun l r => l ≫ f ≫ r) (F.map_id x) (F.map_id z)).trans
        ((Category.id_comp _).trans (Category.comp_id f))
    have hi : isoOfRG r = i := Iso.ext (he.trans
      (trim ⟨⟨r ≫ tOver.left⟩⟩ ⟨⟨r ≫ sOver.left⟩⟩ i.hom))
    subst i
    exact Eq.refl (point r)
  refine ⟨uB, G0.left, tOver.left, sOver.left, idOver.left, hf12, @a, hEtT, hEtS, hfinG,
    congrArg Over.Hom.left htid, congrArg Over.Hom.left hsid, ?_, ?_, ?_⟩
  · intro T r
    have hp1 : a r ≫ EtaleSiteHom.φ π1 = AlgSpace.ofScheme.map (r ≫ tOver.left) := by
      apply (AlgSpace.homFromSchemeEquiv _ _).injective
      rw [AlgSpace.homFromSchemeEquiv_postcomp, ha, AlgSpace.homFromSchemeEquiv_apply]
      simp only [AlgSpace.ofScheme_map_hom, yoneda_map_app]
      exact Eq.refl (r ≫ tOver.left)
    have hp2 : a r ≫ EtaleSiteHom.φ π2 = AlgSpace.ofScheme.map (r ≫ sOver.left) := by
      apply (AlgSpace.homFromSchemeEquiv _ _).injective
      rw [AlgSpace.homFromSchemeEquiv_postcomp, ha, AlgSpace.homFromSchemeEquiv_apply]
      simp only [AlgSpace.ofScheme_map_hom, yoneda_map_app]
      exact Eq.refl (r ≫ sOver.left)
    constructor
    · apply yoneda.map_injective
      rw [yoneda.map_preimage, ← AlgSpace.ofScheme_map_hom, ← hp1]
      rfl
    · apply yoneda.map_injective
      rw [yoneda.map_preimage, ← AlgSpace.ofScheme_map_hom, ← hp2]
      rfl
  · intro S T g r
    apply (AlgSpace.homFromSchemeEquiv _ _).injective
    rw [ha, AlgSpace.homFromSchemeEquiv_precomp, ha]
    apply eqPoint (g ≫ r) _ (Category.assoc g r tOver.left) (Category.assoc g r sOver.left)
    have hmap := twoFibreProduct_map_obj_iso_hom.{u, u + 1} p.left p.left g.op
      (⟨ULift.up (point r).fst, ULift.up (point r).snd, (point r).iso⟩ :
        CategoricalPullback (p.left.app ⟨op T⟩).toFunctor (p.left.app ⟨op T⟩).toFunctor)
    have join : ∀ {A B C D E F : X.X.toSchPseudofunctor.obj ⟨op S⟩}
        (l : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) (z : E ⟶ F)
        (m : B ⟶ E), m = b ≫ c ≫ d →
          l ≫ b ≫ c ≫ d ≫ z = l ≫ m ≫ z := by
      intro A B C D E F l b c d z m hm
      rw [hm, Category.assoc b, Category.assoc c]
    exact (hr_nat g r).trans (join _ _ _ _ _ _ hmap)
  · intro T γ
    let y := AlgSpace.homFromSchemeEquiv T Robj.V γ
    obtain ⟨r, h₁, h₂, he⟩ := hr_surj y.fst.as y.snd.as y.iso
    refine ⟨r, (AlgSpace.homFromSchemeEquiv _ _).injective ?_⟩
    rw [ha]
    exact eqPoint r y h₁ h₂ he

end HodgeAtoms.Stack
