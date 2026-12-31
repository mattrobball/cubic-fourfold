module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
public import HodgeAtoms.Nodes.«def».stack_layer.dm_automorphism_trivial_locus
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pull_map_inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_diagonal_eq_locus
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Pulling an endomorphism back along a composite is trivial exactly when pulling it back twice
is. -/
theorem sepDiag_dmLocus_map_comp (F : SchPseudofunctor.{u}) {A B C : Scheme.{u}} (f : B ⟶ A)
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
theorem sepDiag_dmLocus_map_conj {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {a x : A} (i : a ≅ x) (φ : x ⟶ x) :
    F.map (i.hom ≫ φ ≫ i.inv) = 𝟙 _ ↔ F.map φ = 𝟙 _ := by
  constructor
  · intro h
    have e : φ = i.inv ≫ (i.hom ≫ φ ≫ i.inv) ≫ i.hom := by simp
    rw [e, F.map_comp, F.map_comp, h, Category.id_comp, ← F.map_comp, i.inv_hom_id, F.map_id]
  · intro h
    rw [F.map_comp, F.map_comp, h, Category.id_comp, ← F.map_comp, i.hom_inv_id, F.map_id]

variable {X : StackInGroupoids.{u}} {V : Scheme.{u}}
  {t : (schemeStack V).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}

/-- The identity section of `V`, as an object of the stack of `V`. -/
abbrev sepDiag_dmLocusSection (V : Scheme.{u}) :
    (schemeStack V).toSchPseudofunctor.obj ⟨op V⟩ :=
  (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)

/-- The object of the isomorphism fibre product given by an endomorphism of the universal
object. -/
abbrev sepDiag_dmLocusObj
    (θ : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V)) :
    CategoricalPullback (t.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor :=
  ⟨sepDiag_dmLocusSection V, sepDiag_dmLocusSection V, θ⟩

/-- The pulled back objects of two endomorphisms are isomorphic exactly when the pulled back
endomorphisms agree; here one of them is the identity. -/
theorem sepDiag_dmLocus_iso_iff {W : Scheme.{u}} (w : W ⟶ V)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V)) :
    Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
        (sepDiag_dmLocusObj θ) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
        (sepDiag_dmLocusObj (Iso.refl _))) ↔
      (X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map θ.hom = 𝟙 _ := by
  let n := (Cat.Hom.toNatIso (t.naturality w.op.toLoc)).app (sepDiag_dmLocusSection V)
  have hiso : ∀ η : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
          (sepDiag_dmLocusObj η)).iso.hom =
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
        (sepDiag_dmLocusObj θ)).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
          (sepDiag_dmLocusObj (Iso.refl ((t.app ⟨op V⟩).toFunctor.obj
            (sepDiag_dmLocusSection V))))).iso.hom :=
      (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hs'.symm).trans
        (e.hom.w.symm.trans ((congrArg (· ≫ _) hf').trans (Category.id_comp _))))
    have k : n.hom ≫ (X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map θ.hom ≫ n.inv =
        n.hom ≫ (X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map (𝟙 _) ≫ n.inv := key
    exact ((cancel_mono n.inv).1 ((cancel_epi n.hom).1 k)).trans
      (CategoryTheory.Functor.map_id _ _)
  · intro h
    have key : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
        (sepDiag_dmLocusObj θ)).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
          (sepDiag_dmLocusObj (Iso.refl ((t.app ⟨op V⟩).toFunctor.obj
            (sepDiag_dmLocusSection V))))).iso.hom :=
      (congrArg (fun k => n.hom ≫ k ≫ n.inv)
        (h.trans (CategoryTheory.Functor.map_id _ _).symm) :)
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (key.symm.trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))))

/-- The point of the representing space given by an endomorphism of the universal object. -/
noncomputable def sepDiag_dmLocusPoint (R : SpaceRep t t)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V)) : R.space.obj (op V) :=
  R.pointOf (sepDiag_dmLocusObj θ)

/-- Both projections of the point of an endomorphism are the identity. -/
theorem sepDiag_dmLocusPoint_proj (R : SpaceRep t t)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V)) :
    R.toSource.app (op V) (sepDiag_dmLocusPoint R θ) = 𝟙 V ∧
      R.toBase.app (op V) (sepDiag_dmLocusPoint R θ) = 𝟙 V := by
  obtain ⟨e⟩ := R.objOf_pointOf_iso (sepDiag_dmLocusObj θ)
  constructor
  · rw [SpaceRep.toSource_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e.hom.fst
  · rw [SpaceRep.toBase_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e.hom.snd

/-- The section of the isomorphism space given by an endomorphism of the universal object. -/
noncomputable def sepDiag_dmLocusLift (R : SpaceRep t t)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V)) :
    yoneda.obj V ⟶ equalizer R.toSource R.toBase :=
  equalizer.lift (yonedaEquiv.symm (sepDiag_dmLocusPoint R θ)) (by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
      (sepDiag_dmLocusPoint_proj R θ).1, (sepDiag_dmLocusPoint_proj R θ).2])

theorem sepDiag_dmLocusLift_toBase (R : SpaceRep t t)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V)) :
    (show yoneda.obj V ⟶ R.isomSpace from sepDiag_dmLocusLift R θ) ≫ R.isomToBase = 𝟙 _ := by
  have h : sepDiag_dmLocusLift R θ ≫ equalizer.ι R.toSource R.toBase ≫ R.toBase = 𝟙 _ := by
    unfold sepDiag_dmLocusLift
    rw [equalizer.lift_ι_assoc]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, (sepDiag_dmLocusPoint_proj R θ).2]
    rfl
  rw [R.isomToBase_eq]
  exact h

/-- Restrictions of the two sections agree exactly when the endomorphism becomes trivial. -/
theorem sepDiag_dmLocusLift_eq_iff (R : SpaceRep t t)
    (θ : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V)) {W : Scheme.{u}} (w : W ⟶ V) :
    yoneda.map w ≫ sepDiag_dmLocusLift R θ =
        yoneda.map w ≫ sepDiag_dmLocusLift R (Iso.refl _) ↔
      (X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map θ.hom = 𝟙 _ := by
  have key : ∀ η : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V),
      (yoneda.map w ≫ sepDiag_dmLocusLift R η) ≫ equalizer.ι R.toSource R.toBase =
        yonedaEquiv.symm (R.pointOf
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t t w.op).obj
            (sepDiag_dmLocusObj η))) := by
    intro η
    rw [Category.assoc]
    unfold sepDiag_dmLocusLift
    rw [equalizer.lift_ι, R.pointOf_restrict]
    exact yonedaEquiv_symm_naturality_left w R.space (sepDiag_dmLocusPoint R η)
  rw [← sepDiag_dmLocus_iso_iff w θ, ← R.pointOf_eq_iff,
    ← cancel_mono (equalizer.ι R.toSource R.toBase), key θ, key (Iso.refl _)]
  exact yonedaEquiv.symm.injective.eq_iff

/-- On a Deligne-Mumford stack with separated diagonal, the locus of a scheme where an
automorphism of an object over it becomes trivial is clopen; in particular it is closed. -/
theorem dmStackAut_trivialLocus_isClosed_of_sepDiag {S : Scheme.{u}} (𝒳 : StackOver S)
    (hDM : IsDeligneMumford 𝒳.X)
    (hSep : ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) 𝒳.X),
      Pseudofunctor.StrongTrans.vcomp a 𝒳.toBase =
        Pseudofunctor.StrongTrans.vcomp b 𝒳.toBase →
      ∀ P : SpaceRep a b, IsSeparatedHom P.isomToBase)
    {V : Scheme.{u}} {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (γ : x ⟶ x) :
    ∃ O : V.Opens, IsClosed (O : Set V) ∧ ∀ (W : Scheme.{u}) (g : W ⟶ V),
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map γ = 𝟙 _ ↔ Set.range g ⊆ O := by
  obtain ⟨O, hO⟩ := dmStackAut_trivialLocus hDM γ
  refine ⟨O, ?_, hO⟩
  let t : (schemeStack V).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv V 𝒳.X).inverse.obj x
  let j : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅ x :=
    eqToIso (yonedaEquiv_inverse_obj V V 𝒳.X x (𝟙 V)) ≪≫
      (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId ⟨op V⟩)).app x
  have : IsIso γ := (𝒳.X.isGroupoid V).all_isIso γ
  let θ : (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) ≅
      (t.app ⟨op V⟩).toFunctor.obj (sepDiag_dmLocusSection V) := j ≪≫ asIso γ ≪≫ j.symm
  have hθ : ∀ (W : Scheme.{u}) (g : W ⟶ V),
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map θ.hom = 𝟙 _ ↔
        (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map γ = 𝟙 _ := by
    intro W g
    have e : θ.hom = j.hom ≫ γ ≫ j.inv := by simp [θ]
    rw [e]
    exact sepDiag_dmLocus_map_conj _ j γ
  obtain ⟨R, -⟩ := ((isRepresentableWith_iff t).1 (hDM.isAlgebraicStack.diagonal V t)).2.2 V t
  have hsepHom : IsSeparatedHom R.isomToBase := hSep V t t rfl R
  obtain ⟨E, e, he, hE⟩ := atlasCompositeDiagonalEqLocus R.isomToBase hsepHom
    (show yoneda.obj V ⟶ R.isomSpace from sepDiag_dmLocusLift R θ)
    (show yoneda.obj V ⟶ R.isomSpace from sepDiag_dmLocusLift R (Iso.refl _)) (𝟙 V)
    ((sepDiag_dmLocusLift_toBase R θ).trans (yoneda.map_id V).symm)
    ((sepDiag_dmLocusLift_toBase R (Iso.refl _)).trans (yoneda.map_id V).symm)
  have hagree : ∀ (W : Scheme.{u}) (w : W ⟶ V),
      (yoneda.map w ≫ sepDiag_dmLocusLift R θ =
          yoneda.map w ≫ sepDiag_dmLocusLift R (Iso.refl _)) ↔
        (𝒳.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.map γ = 𝟙 _ :=
    fun W w => (sepDiag_dmLocusLift_eq_iff R θ w).trans (hθ W w)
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

namespace HodgeAtoms

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- In a Deligne-Mumford slice stack with separated diagonal, the arrows along which an
automorphism becomes trivial are those landing in a closed (and open) subscheme. -/
theorem sliceAut_trivialLocus_isClosed_of_sepDiag {S : Scheme.{u}} (X : FppfSliceStack S)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    (V : Over S) {x : X.val.obj ⟨op V⟩} (γ : x ⟶ x) :
    ∃ O : V.left.Opens, IsClosed (O : Set V.left) ∧ ∀ (b : Over S) (h : b ⟶ V),
      (X.val.map h.op.toLoc).toFunctor.map γ = 𝟙 _ ↔ Set.range h.left ⊆ O := by
  obtain ⟨R, v, rfl⟩ := Over.mk_surjective V
  change R ⟶ S at v
  let γ1 := (Stack.inclFibre (F := X.val) R v).map γ
  obtain ⟨O, hclosed, hO⟩ := Stack.dmStackAut_trivialLocus_isClosed_of_sepDiag
    (Stack.StackOver.ofSlice X.val X.property.1 X.property.2) hDM hSep γ1
  refine ⟨O, hclosed, fun b h => ?_⟩
  obtain ⟨R', v', rfl⟩ := Over.mk_surjective b
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective h
  change R' ⟶ R at f
  change f ≫ v = v' at hf
  subst v'
  refine Iff.trans ?_ (hO R' f)
  change _ ↔ (SliceExtension.pull (F := X.val) f).map γ1 = 𝟙 _
  have e : (SliceExtension.pull (F := X.val) f).map γ1 =
      (Stack.inclFibre (F := X.val) R' (f ≫ v)).map
        ((X.val.map (Over.homMk f rfl : Over.mk (f ≫ v) ⟶ Over.mk v).op.toLoc).toFunctor.map
          γ) := Stack.pull_map_inclFibre f v γ
  constructor
  · intro hγ
    refine e.trans ?_
    exact (congrArg (Stack.inclFibre (F := X.val) R' (f ≫ v)).map hγ).trans
      (CategoryTheory.Functor.map_id _ _)
  · intro hγ
    have h2 : (Stack.inclFibre (F := X.val) R' (f ≫ v)).map
          ((X.val.map (Over.homMk f rfl : Over.mk (f ≫ v) ⟶ Over.mk v).op.toLoc).toFunctor.map
            γ) =
        𝟙 ((Stack.inclFibre (F := X.val) R' (f ≫ v)).obj
          ((X.val.map (Over.homMk f rfl : Over.mk (f ≫ v) ⟶ Over.mk v).op.toLoc).toFunctor.obj
            x)) := e.symm.trans hγ
    exact (Stack.inclFibre (F := X.val) R' (f ≫ v)).map_injective
      (h2.trans (CategoryTheory.Functor.map_id _ _).symm)

end HodgeAtoms
