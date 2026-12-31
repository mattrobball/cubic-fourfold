module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_stack_automorphism_thickening
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_diagonal_eq_locus
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Pulling an endomorphism back along a composite is trivial exactly when pulling it back twice
is. -/
private theorem dmLocus_map_comp (F : SchPseudofunctor.{u}) {A B C : Scheme.{u}} (f : B ⟶ A)
    (g : C ⟶ B) {x : F.obj (.mk (op A))} (φ : x ⟶ x) :
    (F.map (g ≫ f).op.toLoc).toFunctor.map φ = 𝟙 _ ↔
      (F.map g.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map φ) = 𝟙 _ := by
  let N := Cat.Hom.toNatIso (F.mapComp f.op.toLoc g.op.toLoc)
  have hn : (F.map (g ≫ f).op.toLoc).toFunctor.map φ ≫ N.hom.app x =
      N.hom.app x ≫
        (F.map g.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map φ) :=
    N.hom.naturality φ
  constructor
  · intro h
    rw [h] at hn
    exact (cancel_epi (N.hom.app x)).1 (hn.symm.trans ((Category.id_comp _).trans
      (Category.comp_id _).symm))
  · intro h
    rw [h] at hn
    exact (cancel_mono (N.hom.app x)).1 (hn.trans ((Category.comp_id _).trans
      (Category.id_comp _).symm))

/-- Conjugating an endomorphism by an isomorphism does not change where it is trivial. -/
private theorem dmLocus_map_conj {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {a x : A} (i : a ≅ x) (φ : x ⟶ x) :
    F.map (i.hom ≫ φ ≫ i.inv) = 𝟙 _ ↔ F.map φ = 𝟙 _ := by
  constructor
  · intro h
    have e : φ = i.inv ≫ (i.hom ≫ φ ≫ i.inv) ≫ i.hom := by simp
    rw [e, F.map_comp, F.map_comp, h, Category.id_comp, ← F.map_comp, i.inv_hom_id, F.map_id]
  · intro h
    rw [F.map_comp, F.map_comp, h, Category.id_comp, ← F.map_comp, i.hom_inv_id, F.map_id]

/-- A point of the target of a surjective morphism lifts after enlarging its field. -/
private theorem dmLocus_geometric_lift {Q V : Scheme.{u}} (q : Q ⟶ V) [Surjective q]
    {Ω : Type u} [Field Ω] (v : Spec (.of Ω) ⟶ V) :
    ∃ (Ω' : Type u) (_ : Field Ω') (m : Spec (.of Ω') ⟶ Spec (.of Ω))
      (l : Spec (.of Ω') ⟶ Q), l ≫ q = m ≫ v := by
  obtain ⟨Ω', _, _, _, y, hy⟩ := Scheme.Hom.exists_comp_eq_specMap_comp_of_surjective q v
  exact ⟨Ω', inferInstance, _, y, hy⟩

variable {X : StackInGroupoids.{u}} {V : Scheme.{u}}
  {t : (schemeStack V).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}

/-- The identity section of `V`, as an object of the stack of `V`. -/
private abbrev dmLocusSection (V : Scheme.{u}) :
    (schemeStack V).toSchPseudofunctor.obj ⟨op V⟩ :=
  (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)

/-- The object of the isomorphism fibre product given by an endomorphism of the universal
object. -/
private abbrev dmLocusObj
    (θ : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V)) :
    CategoricalPullback (t.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor :=
  ⟨dmLocusSection V, dmLocusSection V, θ⟩

/-- The pulled back objects of two endomorphisms are isomorphic exactly when the pulled back
endomorphisms agree; here one of them is the identity. -/
private theorem dmLocus_iso_iff {W : Scheme.{u}} (w : W ⟶ V)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V)) :
    Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj (dmLocusObj θ) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj (dmLocusObj (Iso.refl _))) ↔
      (X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map θ.hom = 𝟙 _ := by
  let n := (Cat.Hom.toNatIso (t.naturality w.op.toLoc)).app (dmLocusSection V)
  have hiso : ∀ η : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj (dmLocusObj η)).iso.hom =
        n.hom ≫ (X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map η.hom ≫ n.inv :=
    fun _ => rfl
  have disc : ∀ (s : (schemeStack V).toSchPseudofunctor.obj ⟨op W⟩) (f : s ⟶ s), f = 𝟙 s := by
    intro s f
    have : Subsingleton (s ⟶ s) :=
      inferInstanceAs (Subsingleton ((show ULift.{u + 1} (Discrete (W ⟶ V)) from s) ⟶
        (show ULift.{u + 1} (Discrete (W ⟶ V)) from s)))
    exact Subsingleton.elim _ _
  constructor
  · rintro ⟨e⟩
    have hf := congrArg (t.app ⟨op W⟩).toFunctor.map (disc _ e.hom.fst)
    have hs := congrArg (t.app ⟨op W⟩).toFunctor.map (disc _ e.hom.snd)
    have hf' := hf.trans (CategoryTheory.Functor.map_id _ _)
    have hs' := hs.trans (CategoryTheory.Functor.map_id _ _)
    have key : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
        (dmLocusObj θ)).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
          (dmLocusObj (Iso.refl ((t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V))))).iso.hom :=
      (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hs'.symm).trans
        (e.hom.w.symm.trans ((congrArg (· ≫ _) hf').trans (Category.id_comp _))))
    have k : n.hom ≫ (X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map θ.hom ≫ n.inv =
        n.hom ≫ (X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map (𝟙 _) ≫ n.inv := key
    exact ((cancel_mono n.inv).1 ((cancel_epi n.hom).1 k)).trans
      (CategoryTheory.Functor.map_id _ _)
  · intro h
    have key : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
        (dmLocusObj θ)).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
          (dmLocusObj (Iso.refl ((t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V))))).iso.hom :=
      (congrArg (fun k => n.hom ≫ k ≫ n.inv)
        (h.trans (CategoryTheory.Functor.map_id _ _).symm) :)
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (key.symm.trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))))

/-- The point of the representing space given by an endomorphism of the universal object. -/
private noncomputable def dmLocusPoint (R : SpaceRep t t)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V)) : R.space.obj (op V) :=
  R.pointOf (dmLocusObj θ)

/-- Both projections of the point of an endomorphism are the identity. -/
private theorem dmLocusPoint_proj (R : SpaceRep t t)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V)) :
    R.toSource.app (op V) (dmLocusPoint R θ) = 𝟙 V ∧
      R.toBase.app (op V) (dmLocusPoint R θ) = 𝟙 V := by
  obtain ⟨e⟩ := R.objOf_pointOf_iso (dmLocusObj θ)
  constructor
  · rw [SpaceRep.toSource_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e.hom.fst
  · rw [SpaceRep.toBase_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e.hom.snd

/-- The section of the isomorphism space given by an endomorphism of the universal object. -/
private noncomputable def dmLocusLift (R : SpaceRep t t)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V)) :
    yoneda.obj V ⟶ equalizer R.toSource R.toBase :=
  equalizer.lift (yonedaEquiv.symm (dmLocusPoint R θ)) (by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
      (dmLocusPoint_proj R θ).1, (dmLocusPoint_proj R θ).2])

private theorem dmLocusLift_toBase (R : SpaceRep t t)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V)) :
    (show yoneda.obj V ⟶ R.isomSpace from dmLocusLift R θ) ≫ R.isomToBase = 𝟙 _ := by
  have h : dmLocusLift R θ ≫ equalizer.ι R.toSource R.toBase ≫ R.toBase = 𝟙 _ := by
    unfold dmLocusLift
    rw [equalizer.lift_ι_assoc]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, (dmLocusPoint_proj R θ).2]
    rfl
  rw [R.isomToBase_eq]
  exact h

/-- Restrictions of the two sections agree exactly when the endomorphism becomes trivial. -/
private theorem dmLocusLift_eq_iff (R : SpaceRep t t)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V)) {W : Scheme.{u}} (w : W ⟶ V) :
    yoneda.map w ≫ dmLocusLift R θ = yoneda.map w ≫ dmLocusLift R (Iso.refl _) ↔
      (X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map θ.hom = 𝟙 _ := by
  have key : ∀ η : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V),
      (yoneda.map w ≫ dmLocusLift R η) ≫ equalizer.ι R.toSource R.toBase =
        yonedaEquiv.symm (R.pointOf
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj (dmLocusObj η))) := by
    intro η
    rw [Category.assoc]
    unfold dmLocusLift
    rw [equalizer.lift_ι, R.pointOf_restrict]
    exact yonedaEquiv_symm_naturality_left w R.space (dmLocusPoint R η)
  rw [← dmLocus_iso_iff w θ, ← R.pointOf_eq_iff,
    ← cancel_mono (equalizer.ι R.toSource R.toBase), key θ, key (Iso.refl _)]
  exact yonedaEquiv.symm.injective.eq_iff

/-- The locus where an endomorphism of the universal object of a Deligne–Mumford stack is
trivial is open. -/
private theorem dmLocus_universal (hX : IsDeligneMumford X)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V)) :
    ∃ (E : Scheme.{u}) (ε : E ⟶ V), IsOpenMap ε ∧
      (X.toSchPseudofunctor.map ε.op.toLoc).toFunctor.map θ.hom = 𝟙 _ ∧
      ∀ (Ω : Type u) [Field Ω] (v : Spec (.of Ω) ⟶ V),
        (X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map θ.hom = 𝟙 _ →
          Set.range v ⊆ Set.range ε := by
  obtain ⟨R, -⟩ := ((isRepresentableWith_iff t).1 (hX.isAlgebraicStack.diagonal V t)).2.2 V t
  obtain ⟨π, hπ, hπ'⟩ := unramified_diagonal_of_dm X (show
    dmFiniteTypeProperStacks.IsDeligneMumfordStack X from hX) V t t R
  let h : π.U ⟶ V := yoneda.preimage (π.a ≫ R.isomToBase)
  have : FormallyUnramified h := hπ
  have : LocallyOfFiniteType h := hπ'
  have rep := π.isEtaleAtlas.etale.rep
  let σ : yoneda.obj V ⟶ R.isomSpace := dmLocusLift R θ
  let σ₀ : yoneda.obj V ⟶ R.isomSpace := dmLocusLift R (Iso.refl _)
  let q : rep.pullback σ₀ ⟶ V := rep.snd σ₀
  let q' : rep.pullback σ ⟶ V := rep.snd σ
  have hq : Etale q := π.isEtaleAtlas.etale.property_snd σ₀
  have hq' : Etale q' := π.isEtaleAtlas.etale.property_snd σ
  have hqs : Surjective q := π.isEtaleAtlas.surjective.property_snd σ₀
  have hqs' : Surjective q' := π.isEtaleAtlas.surjective.property_snd σ
  let r : rep.pullback σ₀ ⟶ π.U := yoneda.preimage (rep.fst σ₀)
  let r' : rep.pullback σ ⟶ π.U := yoneda.preimage (rep.fst σ)
  have hr : yoneda.map r ≫ π.a = yoneda.map q ≫ σ₀ := by
    rw [yoneda.map_preimage]
    exact (rep.isPullback σ₀).w
  have hr' : yoneda.map r' ≫ π.a = yoneda.map q' ≫ σ := by
    rw [yoneda.map_preimage]
    exact (rep.isPullback σ).w
  have hrh : r ≫ h = q := by
    apply yoneda.map_injective
    rw [Functor.map_comp, show yoneda.map h = π.a ≫ R.isomToBase from yoneda.map_preimage _,
      ← Category.assoc, hr, Category.assoc, dmLocusLift_toBase, Category.comp_id]
  have hrh' : r' ≫ h = q' := by
    apply yoneda.map_injective
    rw [Functor.map_comp, show yoneda.map h = π.a ≫ R.isomToBase from yoneda.map_preimage _,
      ← Category.assoc, hr', Category.assoc, dmLocusLift_toBase, Category.comp_id]
  let p : pullback q q' ⟶ π.U := pullback.fst q q' ≫ r
  let p' : pullback q q' ⟶ π.U := pullback.snd q q' ≫ r'
  have hpp : p ≫ h = p' ≫ h := by
    simp only [p, p', Category.assoc, hrh, hrh']
    exact pullback.condition
  let m : pullback q q' ⟶ pullback h h := pullback.lift p p' hpp
  let E := pullback m (pullback.diagonal h)
  let i : E ⟶ pullback q q' := pullback.fst m (pullback.diagonal h)
  let d : E ⟶ π.U := pullback.snd m (pullback.diagonal h)
  have hid : i ≫ p = d := by
    have := congrArg (· ≫ pullback.fst h h) (pullback.condition (f := m)
      (g := pullback.diagonal h))
    simpa [i, d, m] using this
  have hid' : i ≫ p' = d := by
    have := congrArg (· ≫ pullback.snd h h) (pullback.condition (f := m)
      (g := pullback.diagonal h))
    simpa [i, d, m] using this
  let ε : E ⟶ V := i ≫ pullback.fst q q' ≫ q
  have hε : ε = i ≫ pullback.snd q q' ≫ q' := congrArg (i ≫ ·) pullback.condition
  have : IsOpenImmersion i := inferInstance
  have : Etale (pullback.fst q q') := inferInstance
  have : Etale ε := inferInstance
  refine ⟨E, ε, ε.isOpenMap, (dmLocusLift_eq_iff R θ ε).1 ?_, ?_⟩
  · have e₀ : yoneda.map ε ≫ σ₀ = yoneda.map (i ≫ p) ≫ π.a := by
      simp only [ε, p, Functor.map_comp, Category.assoc, hr]
    have e₁ : yoneda.map ε ≫ σ = yoneda.map (i ≫ p') ≫ π.a := by
      rw [hε]
      simp only [p', Functor.map_comp, Category.assoc, hr']
    change yoneda.map ε ≫ σ = yoneda.map ε ≫ σ₀
    rw [e₀, e₁, hid, hid']
  · intro Ω _ v hv
    obtain ⟨Ω₁, _, m₁, l₁, h₁⟩ := dmLocus_geometric_lift q v
    let v₁ : Spec (.of Ω₁) ⟶ V := m₁ ≫ v
    have hv₁ : yoneda.map v₁ ≫ σ = yoneda.map v₁ ≫ σ₀ :=
      (dmLocusLift_eq_iff R θ v₁).2 ((dmLocus_map_comp _ v m₁ _).2 (by
        rw [hv, CategoryTheory.Functor.map_id]))
    have hsq : yoneda.map (l₁ ≫ r) ≫ π.a = yoneda.map v₁ ≫ σ := by
      rw [hv₁, Functor.map_comp, Category.assoc, hr, ← Category.assoc, ← Functor.map_comp, h₁]
    let k := (rep.isPullback σ).lift (yoneda.map (l₁ ≫ r)) (yoneda.map v₁) hsq
    let l₂ : Spec (.of Ω₁) ⟶ rep.pullback σ := yoneda.preimage k
    have hl₂q : l₂ ≫ q' = v₁ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage]
      exact (rep.isPullback σ).lift_snd _ _ _
    have hl₂r : l₂ ≫ r' = l₁ ≫ r := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      exact (rep.isPullback σ).lift_fst _ _ _
    let w : Spec (.of Ω₁) ⟶ pullback q q' := pullback.lift l₁ l₂ (h₁.trans hl₂q.symm)
    have hw : w ≫ m = (l₁ ≫ r) ≫ pullback.diagonal h := by
      apply pullback.hom_ext
      · simp [w, m, p]
      · simp [w, m, p', hl₂r]
    let e : Spec (.of Ω₁) ⟶ E := pullback.lift w (l₁ ≫ r) hw
    have he : e ≫ ε = v₁ := by
      simp only [e, ε, i, w]
      rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, h₁]
    rintro _ ⟨z, rfl⟩
    obtain ⟨z₁⟩ : Nonempty (Spec (.of Ω₁)) := inferInstance
    refine ⟨e z₁, ?_⟩
    rw [← Scheme.Hom.comp_apply, he]
    change v (m₁ z₁) = v z
    exact congrArg v (Subsingleton.elim _ _)

/-- On a Deligne–Mumford stack, the locus of a scheme where an automorphism of an object over it
becomes trivial is an open subscheme. -/
@[blueprint "dm_automorphism_trivial_locus"]
theorem dmStackAut_trivialLocus {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {V : Scheme.{u}} {x : X.toSchPseudofunctor.obj (.mk (op V))} (γ : x ⟶ x) :
    ∃ O : V.Opens, ∀ (W : Scheme.{u}) (g : W ⟶ V),
      (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map γ = 𝟙 _ ↔ Set.range g ⊆ O := by
  let t : (schemeStack V).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv V X).inverse.obj x
  let j : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅ x :=
    eqToIso (yonedaEquiv_inverse_obj V V X x (𝟙 V)) ≪≫
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op V⟩)).app x
  have : IsIso γ := (X.isGroupoid V).all_isIso γ
  let θ : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) := j ≪≫ asIso γ ≪≫ j.symm
  have hθ : ∀ (W : Scheme.{u}) (g : W ⟶ V),
      (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map θ.hom = 𝟙 _ ↔
        (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map γ = 𝟙 _ := by
    intro W g
    have e : θ.hom = j.hom ≫ γ ≫ j.inv := by simp [θ]
    rw [e]
    exact dmLocus_map_conj _ j γ
  obtain ⟨E, ε, hopen, htriv, hpt⟩ := dmLocus_universal hX θ
  refine ⟨⟨Set.range ε, hopen.isOpen_range⟩, fun W g => ?_⟩
  rw [← hθ]
  constructor
  · rintro hg _ ⟨w, rfl⟩
    have h := (dmLocus_map_comp X.toSchPseudofunctor g (W.fromSpecResidueField w) θ.hom).2
      (by rw [hg, CategoryTheory.Functor.map_id])
    refine hpt _ (W.fromSpecResidueField w ≫ g) h ?_
    obtain ⟨z⟩ : Nonempty (Spec (W.residueField w)) := inferInstance
    refine ⟨z, ?_⟩
    change g (W.fromSpecResidueField w z) = g w
    rw [Scheme.fromSpecResidueField_apply]
  · intro hg
    let k := pullback.snd g ε
    have : Surjective (pullback.fst g ε) := by
      refine ⟨fun w => ?_⟩
      obtain ⟨e, he⟩ := hg ⟨w, rfl⟩
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := ε) w e he.symm
      exact ⟨z, hz⟩
    have hz : (X.toSchPseudofunctor.map (pullback.fst g ε ≫ g).op.toLoc).toFunctor.map θ.hom =
        𝟙 _ := by
      rw [pullback.condition]
      exact (dmLocus_map_comp _ ε (pullback.snd g ε) _).2
        (by rw [htriv, CategoryTheory.Functor.map_id])
    have : IsIso ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map θ.hom) :=
      inferInstance
    exact dmStackAut_eq_id_of_surjective hX (pullback.fst g ε)
      (asIso ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map θ.hom))
      ((dmLocus_map_comp _ g (pullback.fst g ε) _).1 hz)

/-- On a separated Deligne-Mumford stack over a scheme, the locus of a scheme where an
automorphism of an object over it becomes trivial is also closed. -/
@[blueprint "dm_automorphism_trivial_locus_isClosed"]
theorem dmStackAut_trivialLocus_isClosed {S : Scheme.{u}} (𝒳 : StackOver S)
    (hDM : IsDeligneMumford 𝒳.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack 𝒳)
    {V : Scheme.{u}} {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (γ : x ⟶ x) :
    ∃ O : V.Opens, IsClosed (O : Set V) ∧ ∀ (W : Scheme.{u}) (g : W ⟶ V),
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map γ = 𝟙 _ ↔ Set.range g ⊆ O := by
  obtain ⟨O, hO⟩ := dmStackAut_trivialLocus hDM γ
  refine ⟨O, ?_, hO⟩
  let t : (schemeStack V).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv V 𝒳.X).inverse.obj x
  let j : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅ x :=
    eqToIso (yonedaEquiv_inverse_obj V V 𝒳.X x (𝟙 V)) ≪≫
      (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId ⟨op V⟩)).app x
  have : IsIso γ := (𝒳.X.isGroupoid V).all_isIso γ
  let θ : (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (dmLocusSection V) := j ≪≫ asIso γ ≪≫ j.symm
  have hθ : ∀ (W : Scheme.{u}) (g : W ⟶ V),
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map θ.hom = 𝟙 _ ↔
        (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map γ = 𝟙 _ := by
    intro W g
    have e : θ.hom = j.hom ≫ γ ≫ j.inv := by simp [θ]
    rw [e]
    exact dmLocus_map_conj _ j γ
  obtain ⟨R, -⟩ := ((isRepresentableWith_iff t).1 (hDM.isAlgebraicStack.diagonal V t)).2.2 V t
  obtain ⟨-, hsep'⟩ := (dmFiniteTypeProperStacks_isSeparated_iff 𝒳).1 hSep
  have hproper : IsProperHom R.isomToBase := hsep' V t t rfl R
  have hsepHom : IsSeparatedHom R.isomToBase := ((isProperHom_iff R.isomToBase).1 hproper).1
  obtain ⟨E, e, he, hE⟩ := atlasCompositeDiagonalEqLocus R.isomToBase hsepHom
    (show yoneda.obj V ⟶ R.isomSpace from dmLocusLift R θ)
    (show yoneda.obj V ⟶ R.isomSpace from dmLocusLift R (Iso.refl _)) (𝟙 V)
    ((dmLocusLift_toBase R θ).trans (yoneda.map_id V).symm)
    ((dmLocusLift_toBase R (Iso.refl _)).trans (yoneda.map_id V).symm)
  have hagree : ∀ (W : Scheme.{u}) (w : W ⟶ V),
      (yoneda.map w ≫ dmLocusLift R θ = yoneda.map w ≫ dmLocusLift R (Iso.refl _)) ↔
        (𝒳.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map γ = 𝟙 _ :=
    fun W w => (dmLocusLift_eq_iff R θ w).trans (hθ W w)
  have hOr : (O : Set V) = Set.range e := by
    apply Set.Subset.antisymm
    · intro v hv
      have htriv : (𝒳.X.toSchPseudofunctor.map O.ι.op.toLoc).toFunctor.map γ = 𝟙 _ :=
        (hO O.toScheme O.ι).2 (by rw [Scheme.Opens.range_ι])
      obtain ⟨ℓE, hℓE⟩ := (hE _ (yoneda.map O.ι)).1 ((hagree _ O.ι).2 htriv)
      have hf : yoneda.preimage ℓE ≫ e = O.ι := by
        apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_preimage]
        exact hℓE
      refine ⟨yoneda.preimage ℓE ⟨v, hv⟩, ?_⟩
      have h2 := congrArg (fun m : O.toScheme ⟶ V => m ⟨v, hv⟩) hf
      exact h2
    · rintro v ⟨x, rfl⟩
      have htriv : (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map γ = 𝟙 _ :=
        (hagree E e).1 ((hE _ (yoneda.map e)).2
          ⟨yoneda.map (𝟙 E), by rw [yoneda.map_id, Category.id_comp]⟩)
      exact (hO E e).1 htriv ⟨x, rfl⟩
  rw [hOr]
  exact he.isClosedEmbedding.isClosed_range

end HodgeAtoms.Stack
