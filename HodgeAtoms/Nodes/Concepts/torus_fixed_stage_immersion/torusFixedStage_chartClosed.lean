module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.representable_immersion_of_fibres

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.AffineScheme

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_diagonal_eq_locus

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

attribute [local instance] CategoryTheory.uliftCategory


/-- Two objects of a 2-fibre product of scheme stacks with the same first and second components
become isomorphic after pullback along `u` iff the pullbacks of their structure isomorphisms agree. -/
private theorem chartClosed_iso_iff
    {X : StackInGroupoids.{u}} {U V C Y : Scheme.{u}}
    {q₁ : (Stack.schemeStack U).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {q₂ : (Stack.schemeStack V).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    (u : Y ⟶ C)
    (a₀ : (Stack.schemeStack U).toSchPseudofunctor.obj ⟨op C⟩)
    (b₀ : (Stack.schemeStack V).toSchPseudofunctor.obj ⟨op C⟩)
    (η₁ η₂ : (q₁.app ⟨op C⟩).toFunctor.obj a₀ ≅ (q₂.app ⟨op C⟩).toFunctor.obj b₀) :
    Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₁ q₂ u.op).obj ⟨a₀, b₀, η₁⟩ ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₁ q₂ u.op).obj ⟨a₀, b₀, η₂⟩) ↔
      (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map η₁.hom =
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map η₂.hom := by
  let n₁ := (Cat.Hom.toNatIso (q₁.naturality u.op.toLoc)).app a₀
  let n₂ := (Cat.Hom.toNatIso (q₂.naturality u.op.toLoc)).app b₀
  have hiso : ∀ η : (q₁.app ⟨op C⟩).toFunctor.obj a₀ ≅ (q₂.app ⟨op C⟩).toFunctor.obj b₀,
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₁ q₂ u.op).obj ⟨a₀, b₀, η⟩).iso.hom =
        n₁.hom ≫ (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map η.hom ≫ n₂.inv :=
    fun _ => rfl
  constructor
  · rintro ⟨e⟩
    have hf := congrArg (q₁.app ⟨op Y⟩).toFunctor.map (Stack.hom_schemeFibre_eq e.hom.fst (𝟙 _))
    have hs := congrArg (q₂.app ⟨op Y⟩).toFunctor.map (Stack.hom_schemeFibre_eq e.hom.snd (𝟙 _))
    have hf' := hf.trans (CategoryTheory.Functor.map_id _ _)
    have hs' := hs.trans (CategoryTheory.Functor.map_id _ _)
    have key :
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₁ q₂ u.op).obj ⟨a₀, b₀, η₁⟩).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₁ q₂ u.op).obj ⟨a₀, b₀, η₂⟩).iso.hom :=
      (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hs'.symm).trans
        (e.hom.w.symm.trans ((congrArg (· ≫ _) hf').trans (Category.id_comp _))))
    rw [hiso η₁, hiso η₂] at key
    exact (cancel_mono n₂.inv).1 ((cancel_epi n₁.hom).1 key)
  · intro h
    have key :
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₁ q₂ u.op).obj ⟨a₀, b₀, η₁⟩).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₁ q₂ u.op).obj ⟨a₀, b₀, η₂⟩).iso.hom :=
      (hiso η₁).trans ((congrArg (fun k => n₁.hom ≫ k ≫ n₂.inv) h).trans (hiso η₂).symm)
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (key.symm.trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))))

/-- Retyping the legs of `F.objOf sC` along equalities yields an isomorphic categorical pullback
object, hence the same point of `F.space`. -/
private theorem chartClosed_pointOf_retype
    {X : SchPseudofunctor.{u}} {W P C : Scheme.{u}}
    {p : (Stack.schemeStack W).toSchPseudofunctor.StrongTrans X}
    {z : (Stack.schemeStack P).toSchPseudofunctor.StrongTrans X}
    (F : Stack.SpaceRep p z) (sC : F.space.obj (op C))
    {x₀ : (Stack.schemeStack W).toSchPseudofunctor.obj ⟨op C⟩}
    {y₀ : (Stack.schemeStack P).toSchPseudofunctor.obj ⟨op C⟩}
    (hf : (F.objOf sC).fst = x₀) (hs : (F.objOf sC).snd = y₀) :
    F.pointOf (⟨x₀, y₀,
      (p.app ⟨op C⟩).toFunctor.mapIso (eqToIso hf.symm) ≪≫ (F.objOf sC).iso ≪≫
        (z.app ⟨op C⟩).toFunctor.mapIso (eqToIso hs)⟩ :
      CategoricalPullback (p.app ⟨op C⟩).toFunctor (z.app ⟨op C⟩).toFunctor) = sC := by
  have he : F.objOf sC ≅
      (⟨x₀, y₀,
        (p.app ⟨op C⟩).toFunctor.mapIso (eqToIso hf.symm) ≪≫ (F.objOf sC).iso ≪≫
          (z.app ⟨op C⟩).toFunctor.mapIso (eqToIso hs)⟩ :
        CategoricalPullback (p.app ⟨op C⟩).toFunctor (z.app ⟨op C⟩).toFunctor) :=
    CategoricalPullback.mkIso (eqToIso hf) (eqToIso hs) (by
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, ← Category.assoc,
        ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
        Category.id_comp])
  exact ((F.pointOf_eq_iff).2 ⟨he.symm⟩).trans (F.pointOf_objOf sC)

/-- In a Deligne–Mumford stack over `S` with separated diagonal, the locus where two isomorphisms
between the same scheme-valued objects over `C` agree is represented by a closed subscheme of `C`. -/
private theorem chartClosed_section_eqLocus
    {S : Scheme.{u}} (X₀ : Stack.StackOver S)
    (hDM : IsDeligneMumford X₀.X)
    (hSep : ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
      Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
        Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
      ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    {C : Scheme.{u}}
    (a b : (Stack.schemeStack C).toSchPseudofunctor.StrongTrans X₀.X.toSchPseudofunctor)
    (hab : Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
      Pseudofunctor.StrongTrans.vcomp b X₀.toBase)
    (θ₁ θ₂ : (a.app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C)) ≅
      (b.app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C))) :
    ∃ (E : Scheme.{u}) (e₁ : E ⟶ C), IsClosedImmersion e₁ ∧
      ∀ (Y : Scheme.{u}) (u : Y ⟶ C),
        (X₀.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map θ₁.hom =
          (X₀.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map θ₂.hom ↔
        ∃ d : Y ⟶ E, d ≫ e₁ = u := by
  obtain ⟨R, -⟩ :=
    ((Stack.isRepresentableWith_iff a).1 (hDM.isAlgebraicStack.diagonal C a)).2.2 C b
  have hsepHom : Stack.IsSeparatedHom R.isomToBase := hSep C a b hab R
  let objR (θ : (a.app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C)) ≅
      (b.app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C))) :
      CategoricalPullback (a.app ⟨op C⟩).toFunctor (b.app ⟨op C⟩).toFunctor :=
    ⟨Stack.schemePt (𝟙 C), Stack.schemePt (𝟙 C), θ⟩
  have hprojR : ∀ θ, R.toSource.app (op C) (R.pointOf (objR θ)) = 𝟙 C ∧
      R.toBase.app (op C) (R.pointOf (objR θ)) = 𝟙 C := by
    intro θ
    constructor
    · rw [R.toSource_pointOf]
      exact Stack.objEquiv_schemePt (T := C) (d := op C) (𝟙 C)
    · rw [R.toBase_pointOf]
      exact Stack.objEquiv_schemePt (T := C) (d := op C) (𝟙 C)
  let liftR (θ : (a.app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C)) ≅
      (b.app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C))) :
      yoneda.obj C ⟶ equalizer R.toSource R.toBase :=
    equalizer.lift (yonedaEquiv.symm (R.pointOf (objR θ))) (by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
        (hprojR θ).1, (hprojR θ).2])
  have hliftR_toBase : ∀ θ,
      (show yoneda.obj C ⟶ R.isomSpace from liftR θ) ≫ R.isomToBase = yoneda.map (𝟙 C) := by
    intro θ
    rw [R.isomToBase_eq, yoneda.map_id]
    have h1 : liftR θ ≫ equalizer.ι R.toSource R.toBase ≫ R.toBase = 𝟙 _ := by
      rw [← Category.assoc, equalizer.lift_ι]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, (hprojR θ).2]
      rfl
    exact h1
  obtain ⟨E, e₁, he₁, hE⟩ := Stack.atlasCompositeDiagonalEqLocus R.isomToBase hsepHom
    (show yoneda.obj C ⟶ R.isomSpace from liftR θ₁)
    (show yoneda.obj C ⟶ R.isomSpace from liftR θ₂)
    (𝟙 C) (hliftR_toBase θ₁) (hliftR_toBase θ₂)
  refine ⟨E, e₁, he₁, fun Y u => ?_⟩
  have hR_iff : yoneda.map u ≫ (show yoneda.obj C ⟶ R.isomSpace from liftR θ₁) =
        yoneda.map u ≫ (show yoneda.obj C ⟶ R.isomSpace from liftR θ₂) ↔
      (X₀.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map θ₁.hom =
        (X₀.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map θ₂.hom := by
    have key : ∀ θ, (yoneda.map u ≫ liftR θ) ≫ equalizer.ι R.toSource R.toBase =
        yonedaEquiv.symm (R.pointOf
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u.op).obj (objR θ))) := by
      intro θ
      rw [Category.assoc, equalizer.lift_ι, R.pointOf_restrict]
      exact yonedaEquiv_symm_naturality_left u R.space (R.pointOf (objR θ))
    have hEq : yoneda.map u ≫ liftR θ₁ = yoneda.map u ≫ liftR θ₂ ↔
        (X₀.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map θ₁.hom =
          (X₀.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map θ₂.hom := by
      rw [← chartClosed_iso_iff u (Stack.schemePt (𝟙 C)) (Stack.schemePt (𝟙 C)) θ₁ θ₂,
        ← R.pointOf_eq_iff, ← cancel_mono (equalizer.ι R.toSource R.toBase), key θ₁, key θ₂]
      exact yonedaEquiv.symm.injective.eq_iff
    exact hEq
  rw [← hR_iff, hE (yoneda.obj Y) (yoneda.map u)]
  constructor
  · rintro ⟨ℓE, hℓE⟩
    refine ⟨yoneda.preimage ℓE, ?_⟩
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage]
    exact hℓE
  · rintro ⟨d, rfl⟩
    exact ⟨yoneda.map d, (yoneda.map_comp d e₁).symm⟩

/-- Two sections of a scheme chart over a common base object have closed equalizer when the chart scheme and the stack diagonal are separated. -/
theorem torusFixedStage_chartClosed
    {S : Scheme.{u}} (X : FppfSliceStack S)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    {P W : Scheme.{u}} (hW : IsAffine W)
    (p : (Stack.schemeStack W).toSchPseudofunctor.StrongTrans
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor)
    (z : (Stack.schemeStack P).toSchPseudofunctor.StrongTrans
        (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor) (F : Stack.SpaceRep p z) (s t' : F.space.obj (op P))
    (hs : F.toBase.app (op P) s = 𝟙 P) (ht : F.toBase.app (op P) t' = 𝟙 P) :
    ∃ (E : Scheme.{u}) (e : E ⟶ P), IsClosedImmersion e ∧
      (∀ (Y : Scheme.{u}) (c : Y ⟶ P),
        F.space.map c.op s = F.space.map c.op t' ↔ ∃ d : Y ⟶ E, d ≫ e = c) := by
  have : IsAffine W := hW
  let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
  let w₁ : P ⟶ W := F.toSource.app (op P) s
  let w₂ : P ⟶ W := F.toSource.app (op P) t'
  let C : Scheme.{u} := equalizer w₁ w₂
  let iC : C ⟶ P := equalizer.ι w₁ w₂
  have hiC_closed : IsClosedImmersion iC := inferInstance
  have hwC_eq : iC ≫ w₁ = iC ≫ w₂ := equalizer.condition w₁ w₂
  let wC : C ⟶ W := iC ≫ w₁
  let sC : F.space.obj (op C) := F.space.map iC.op s
  let tC : F.space.obj (op C) := F.space.map iC.op t'
  have hsC_src : F.toSource.app (op C) sC = wC :=
    F.toSource.naturality_apply iC.op s
  have htC_src : F.toSource.app (op C) tC = wC :=
    (F.toSource.naturality_apply iC.op t').trans hwC_eq.symm
  have hsC_base : F.toBase.app (op C) sC = iC := by
    have h1 : F.toBase.app (op C) sC = iC ≫ F.toBase.app (op P) s :=
      F.toBase.naturality_apply iC.op s
    rw [h1, hs, Category.comp_id]
  have htC_base : F.toBase.app (op C) tC = iC := by
    have h1 : F.toBase.app (op C) tC = iC ≫ F.toBase.app (op P) t' :=
      F.toBase.naturality_apply iC.op t'
    rw [h1, ht, Category.comp_id]
  have hschemePt : ∀ {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ} (f : d.unop ⟶ T),
      Stack.schemePt f = (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) d).symm f := by
    intro T d f
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) d).injective
    rw [Stack.objEquiv_schemePt, Equiv.apply_symm_apply]
  let a : (Stack.schemeStack C).toSchPseudofunctor.StrongTrans X₀.X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap wC).vcomp p
  let b : (Stack.schemeStack C).toSchPseudofunctor.StrongTrans X₀.X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap iC).vcomp z
  have hab_base : Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
      Pseudofunctor.StrongTrans.vcomp b X₀.toBase := by
    apply Stack.strongTrans_ofPresheaf_ext
    rintro ⟨d⟩ x
    let u : d.unop ⟶ C := x.down.as
    let su : F.space.obj d := F.space.map u.op sC
    have hsu_src : F.toSource.app d su = u ≫ wC := by
      have h1 : F.toSource.app d su = u ≫ F.toSource.app (op C) sC :=
        F.toSource.naturality_apply u.op sC
      rw [h1, hsC_src]
    have hsu_base : F.toBase.app d su = u ≫ iC := by
      have h1 : F.toBase.app d su = u ≫ F.toBase.app (op C) sC :=
        F.toBase.naturality_apply u.op sC
      rw [h1, hsC_base]
    have hx_eq : x = (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) d).symm u := rfl
    have hf_su : (F.objOf su).fst = ((HodgeAtoms.schemeStackMap wC).app ⟨d⟩).toFunctor.obj x := by
      rw [F.objOf_fst, hsu_src, hx_eq, Stack.schemeStackMap_app_obj_point, hschemePt]
    have hs_su : (F.objOf su).snd = ((HodgeAtoms.schemeStackMap iC).app ⟨d⟩).toFunctor.obj x := by
      rw [F.objOf_snd, hsu_base, hx_eq, Stack.schemeStackMap_app_obj_point, hschemePt]
    let iso_su : (a.app ⟨d⟩).toFunctor.obj x ≅ (b.app ⟨d⟩).toFunctor.obj x :=
      (p.app ⟨d⟩).toFunctor.mapIso (eqToIso hf_su.symm) ≪≫ (F.objOf su).iso ≪≫
        (z.app ⟨d⟩).toFunctor.mapIso (eqToIso hs_su)
    have hobj : ((Pseudofunctor.StrongTrans.vcomp a X₀.toBase).app ⟨d⟩).toFunctor.obj x =
        ((Pseudofunctor.StrongTrans.vcomp b X₀.toBase).app ⟨d⟩).toFunctor.obj x :=
      Stack.eq_of_hom_schemeFibre ((X₀.toBase.app ⟨d⟩).toFunctor.map iso_su.hom)
    exact congrArg (fun o => o.down.as) hobj
  let x₀ : (Stack.schemeStack W).toSchPseudofunctor.obj ⟨op C⟩ :=
    ((HodgeAtoms.schemeStackMap wC).app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C))
  let y₀ : (Stack.schemeStack P).toSchPseudofunctor.obj ⟨op C⟩ :=
    ((HodgeAtoms.schemeStackMap iC).app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C))
  have hx₀ : x₀ = Stack.schemePt wC := by
    have h := Stack.schemeStackMap_app_obj_point wC (b := op C) (𝟙 C)
    rw [Category.id_comp, ← hschemePt, ← hschemePt] at h
    exact h
  have hy₀ : y₀ = Stack.schemePt iC := by
    have h := Stack.schemeStackMap_app_obj_point iC (b := op C) (𝟙 C)
    rw [Category.id_comp, ← hschemePt, ← hschemePt] at h
    exact h
  have hf₁ : (F.objOf sC).fst = x₀ := by
    rw [F.objOf_fst, hsC_src, hx₀]
  have hs₁ : (F.objOf sC).snd = y₀ := by
    rw [F.objOf_snd, hsC_base, hy₀]
  have hf₂ : (F.objOf tC).fst = x₀ := by
    rw [F.objOf_fst, htC_src, hx₀]
  have hs₂ : (F.objOf tC).snd = y₀ := by
    rw [F.objOf_snd, htC_base, hy₀]
  let θ₁ : (a.app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C)) ≅
      (b.app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C)) :=
    (p.app ⟨op C⟩).toFunctor.mapIso (eqToIso hf₁.symm) ≪≫ (F.objOf sC).iso ≪≫
      (z.app ⟨op C⟩).toFunctor.mapIso (eqToIso hs₁)
  let θ₂ : (a.app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C)) ≅
      (b.app ⟨op C⟩).toFunctor.obj (Stack.schemePt (𝟙 C)) :=
    (p.app ⟨op C⟩).toFunctor.mapIso (eqToIso hf₂.symm) ≪≫ (F.objOf tC).iso ≪≫
      (z.app ⟨op C⟩).toFunctor.mapIso (eqToIso hs₂)
  have ho₁' : F.pointOf (⟨x₀, y₀, θ₁⟩ :
      CategoricalPullback (p.app ⟨op C⟩).toFunctor (z.app ⟨op C⟩).toFunctor) = sC :=
    chartClosed_pointOf_retype F sC hf₁ hs₁
  have ho₂' : F.pointOf (⟨x₀, y₀, θ₂⟩ :
      CategoricalPullback (p.app ⟨op C⟩).toFunctor (z.app ⟨op C⟩).toFunctor) = tC :=
    chartClosed_pointOf_retype F tC hf₂ hs₂
  obtain ⟨E, e₁, he₁, hE⟩ := chartClosed_section_eqLocus X₀ hDM hSep a b hab_base θ₁ θ₂
  have hC_iff : ∀ (Y : Scheme.{u}) (u : Y ⟶ C),
      F.space.map u.op sC = F.space.map u.op tC ↔ ∃ d : Y ⟶ E, d ≫ e₁ = u := by
    intro Y u
    rw [← ho₁', ← ho₂', ← F.pointOf_restrict, ← F.pointOf_restrict, F.pointOf_eq_iff]
    exact (chartClosed_iso_iff u x₀ y₀ θ₁ θ₂).trans (hE Y u)
  have hcomp : ∀ {Y : Scheme.{u}} (u : Y ⟶ C) (x : F.space.obj (op P)),
      F.space.map u.op (F.space.map iC.op x) = F.space.map (u ≫ iC).op x := fun u x => by
    rw [op_comp, F.space.map_comp]
    exact (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
  have : IsClosedImmersion e₁ := he₁
  refine ⟨E, e₁ ≫ iC, inferInstance, fun Y c => ?_⟩
  constructor
  · intro hc
    have hsrc : c ≫ w₁ = c ≫ w₂ := by
      have h1 : F.toSource.app (op Y) (F.space.map c.op s) = c ≫ w₁ :=
        F.toSource.naturality_apply c.op s
      have h2 : F.toSource.app (op Y) (F.space.map c.op t') = c ≫ w₂ :=
        F.toSource.naturality_apply c.op t'
      rw [← h1, ← h2, hc]
    let u : Y ⟶ C := equalizer.lift c hsrc
    have hu : u ≫ iC = c := equalizer.lift_ι c hsrc
    have hCu : F.space.map u.op sC = F.space.map u.op tC :=
      (hcomp u s).trans ((congrArg (fun m : Y ⟶ P => F.space.map m.op s) hu).trans
        (hc.trans ((congrArg (fun m : Y ⟶ P => F.space.map m.op t') hu.symm).trans
          (hcomp u t').symm)))
    obtain ⟨d, hd⟩ := (hC_iff Y u).1 hCu
    exact ⟨d, by rw [← Category.assoc, hd, hu]⟩
  · rintro ⟨d, rfl⟩
    have hCu : F.space.map (d ≫ e₁).op sC = F.space.map (d ≫ e₁).op tC :=
      (hC_iff Y (d ≫ e₁)).2 ⟨d, rfl⟩
    have h1 := (hcomp (d ≫ e₁) s).symm.trans (hCu.trans (hcomp (d ≫ e₁) t'))
    rw [Category.assoc] at h1
    exact h1

end HodgeAtoms
