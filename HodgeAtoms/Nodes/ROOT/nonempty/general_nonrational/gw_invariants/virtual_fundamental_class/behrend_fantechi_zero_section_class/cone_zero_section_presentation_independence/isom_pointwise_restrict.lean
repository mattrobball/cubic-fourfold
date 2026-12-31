module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pt_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsBigFppfRepresentable
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

open StacksBridge

attribute [local instance] CategoryTheory.uliftCategory

/-- Transport depends on the source transformation only up to equality. -/
private theorem transpIso_congr_left {G : SchPseudofunctor.{u}} {S₁ S₂ X Z : Scheme.{u}}
    {α α' : (schemeStack S₁).toSchPseudofunctor ⟶ G} {β : (schemeStack S₂).toSchPseudofunctor ⟶ G}
    (h : α = α') (v : Z ⟶ X) {p : X ⟶ S₁} {q : X ⟶ S₂}
    (e : (α.app ⟨op X⟩).toFunctor.obj (mapObj p) ≅ (β.app ⟨op X⟩).toFunctor.obj (mapObj q))
    (e' : (α'.app ⟨op X⟩).toFunctor.obj (mapObj p) ≅ (β.app ⟨op X⟩).toFunctor.obj (mapObj q))
    (he : HEq e e') : HEq (transpIso (α := α) (β := β) v e) (transpIso (α := α') (β := β) v e') := by
  subst h
  cases he
  rfl

/-- Transport does not see how the source transformation is bracketed. -/
private theorem transpIso_vcomp_assoc {G H : SchPseudofunctor.{u}} {W T : Scheme.{u}} {V : Scheme.{u}}
    (g : W ⟶ T) (r : G ⟶ H) (a : (schemeStack T).toSchPseudofunctor ⟶ G) (v : V ⟶ W)
    (e : (((HodgeAtoms.schemeStackMap g).vcomp (a.vcomp r)).app ⟨op W⟩).toFunctor.obj
      (mapObj (𝟙 W)) ≅ ((a.vcomp r).app ⟨op W⟩).toFunctor.obj (mapObj g)) :
    transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp (a.vcomp r)) (β := a.vcomp r) v e =
      transpIso (α := ((HodgeAtoms.schemeStackMap g).vcomp a).vcomp r) (β := a.vcomp r) v e :=
  eq_of_heq (transpIso_congr_left (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) a r).symm
    v e e HEq.rfl)

/-- The identification of the value of the composite of `schemeStackMap g` with `a` at the
identity point of `W` with the value of `a` at `g`. -/
noncomputable def schemeStackMapCompObjIso {G : SchPseudofunctor.{u}} {W T : Scheme.{u}}
    (g : W ⟶ T) (a : (schemeStack T).toSchPseudofunctor ⟶ G) :
    (((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨op W⟩).toFunctor.obj (mapObj (𝟙 W)) ≅
      (a.app ⟨op W⟩).toFunctor.obj (mapObj g) :=
  eqToIso (by
    have h1 : ((HodgeAtoms.schemeStackMap g).app ⟨op W⟩).toFunctor.obj (mapObj (𝟙 W)) =
        mapObj (𝟙 W ≫ g) := by
      rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq, HodgeAtoms.schemeStackMap_def]
      try rfl
    have h : ((HodgeAtoms.schemeStackMap g).app ⟨op W⟩).toFunctor.obj (mapObj (𝟙 W)) =
        mapObj g := by
      rw [h1, Category.id_comp]
    show (a.app ⟨op W⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap g).app ⟨op W⟩).toFunctor.obj (mapObj (𝟙 W))) = _
    rw [h])

/-- The identification of the value of `(schemeStackMap g).vcomp a` at `v` with the value of
`a` at `v ≫ g`, obtained by restricting `schemeStackMapCompObjIso g a` along `v` and
casting along `v = v ≫ 𝟙 W`. -/
noncomputable def schemeStackMapCompObjIsoAt {G : SchPseudofunctor.{u}} {W T : Scheme.{u}}
    (g : W ⟶ T) (a : (schemeStack T).toSchPseudofunctor ⟶ G) {V : Scheme.{u}} (v : V ⟶ W) :
    (((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨op V⟩).toFunctor.obj (mapObj v) ≅
      (a.app ⟨op V⟩).toFunctor.obj (mapObj (v ≫ g)) :=
  (eqToIso (congrArg (fun (q : V ⟶ W) =>
      (((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨op V⟩).toFunctor.obj (mapObj q))
    (show v = v ≫ 𝟙 W by simp)) :
    (((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨op V⟩).toFunctor.obj (mapObj v) ≅
      (((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨op V⟩).toFunctor.obj (mapObj (v ≫ 𝟙 W))) ≪≫
    transpIso v (schemeStackMapCompObjIso g a)

/-- Restriction of sections of the pointwise isomorphism presheaf along a morphism of
schemes: a section over `V` of `isomPointwise ((schemeStackMap g).vcomp a) ((schemeStackMap g).vcomp b)`
is sent to the section over `V` of `isomPointwise a b` with base morphism composed with `g`
and the same fibre isomorphism, transported along the object identifications. -/
noncomputable def isomPointwiseRestrict {G : SchPseudofunctor.{u}} {W T : Scheme.{u}}
    (g : W ⟶ T) (a b : (schemeStack T).toSchPseudofunctor ⟶ G) :
    isomPointwise ((HodgeAtoms.schemeStackMap g).vcomp a)
        ((HodgeAtoms.schemeStackMap g).vcomp b) ⟶ isomPointwise a b where
  app X := TypeCat.ofHom fun x =>
    Sigma.mk (x.1 ≫ g)
      ((schemeStackMapCompObjIsoAt g a x.1).symm ≪≫ x.2 ≪≫ schemeStackMapCompObjIsoAt g b x.1)
  naturality := by
    intro X Y f
    refine ConcreteCategory.ext_apply fun ⟨v, j⟩ => ?_
    change (Sigma.mk ((f.unop ≫ v) ≫ g)
        ((schemeStackMapCompObjIsoAt g a (f.unop ≫ v)).symm ≪≫
          transpIso f.unop j ≪≫ schemeStackMapCompObjIsoAt g b (f.unop ≫ v)) :
        isomPointwiseObj a b Y) =
      Sigma.mk (f.unop ≫ (v ≫ g))
        (transpIso (α := a) (β := b) f.unop
          ((schemeStackMapCompObjIsoAt g a v).symm ≪≫ j ≪≫ schemeStackMapCompObjIsoAt g b v))
    have hcompA : transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp a) (β := a) f.unop
        (transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp a) (β := a) v
          (schemeStackMapCompObjIso g a)) =
      (eqToIso (congrArg (fun (q : unop Y ⟶ W) =>
          (((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨Y⟩).toFunctor.obj (mapObj q))
        (Category.assoc f.unop v (𝟙 W)))).symm ≪≫
        transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp a) (β := a) (f.unop ≫ v)
          (schemeStackMapCompObjIso g a) ≪≫
        eqToIso (congrArg (fun (q : unop Y ⟶ T) =>
          (a.app ⟨Y⟩).toFunctor.obj (mapObj q)) (Category.assoc f.unop v g)) :=
      transpIso_comp_iso (u := Opposite.op v) (v := f) (i := schemeStackMapCompObjIso g a)
    have hcompB : transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp b) (β := b) f.unop
        (transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp b) (β := b) v
          (schemeStackMapCompObjIso g b)) =
      (eqToIso (congrArg (fun (q : unop Y ⟶ W) =>
          (((HodgeAtoms.schemeStackMap g).vcomp b).app ⟨Y⟩).toFunctor.obj (mapObj q))
        (Category.assoc f.unop v (𝟙 W)))).symm ≪≫
        transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp b) (β := b) (f.unop ≫ v)
          (schemeStackMapCompObjIso g b) ≪≫
        eqToIso (congrArg (fun (q : unop Y ⟶ T) =>
          (b.app ⟨Y⟩).toFunctor.obj (mapObj q)) (Category.assoc f.unop v g)) :=
      transpIso_comp_iso (u := Opposite.op v) (v := f) (i := schemeStackMapCompObjIso g b)
    have heqA : transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp a)
        (β := (HodgeAtoms.schemeStackMap g).vcomp a) f.unop
        (eqToIso (congrArg (fun (q : unop X ⟶ W) =>
          (((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨X⟩).toFunctor.obj (mapObj q))
          (show v = v ≫ 𝟙 W by simp))) =
      eqToIso (congrArg (fun (q : unop Y ⟶ W) =>
          (((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨Y⟩).toFunctor.obj (mapObj q))
        (congrArg (f.unop ≫ ·) (show v = v ≫ 𝟙 W by simp))) :=
      transpIso_eqToIso (α := (HodgeAtoms.schemeStackMap g).vcomp a) (f := f.unop)
        (h := show v = v ≫ 𝟙 W by simp)
    have heqB : transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp b)
        (β := (HodgeAtoms.schemeStackMap g).vcomp b) f.unop
        (eqToIso (congrArg (fun (q : unop X ⟶ W) =>
          (((HodgeAtoms.schemeStackMap g).vcomp b).app ⟨X⟩).toFunctor.obj (mapObj q))
          (show v = v ≫ 𝟙 W by simp))) =
      eqToIso (congrArg (fun (q : unop Y ⟶ W) =>
          (((HodgeAtoms.schemeStackMap g).vcomp b).app ⟨Y⟩).toFunctor.obj (mapObj q))
        (congrArg (f.unop ≫ ·) (show v = v ≫ 𝟙 W by simp))) :=
      transpIso_eqToIso (α := (HodgeAtoms.schemeStackMap g).vcomp b) (f := f.unop)
        (h := show v = v ≫ 𝟙 W by simp)
    refine Sigma.ext (Category.assoc _ _ _) (heq_of_eq ?_)
    simp only [schemeStackMapCompObjIsoAt, Iso.trans_symm, transpIso_transIso,
      transpIso_symmIso]
    rw [hcompA, hcompB, heqA, heqB]
    apply Iso.ext
    simp [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom, eqToHom_trans,
      Category.id_comp, Category.comp_id]
    show 𝟙 _ ≫ ((transpIso f.unop j).hom ≫
        (transpIso (f.unop ≫ v) (schemeStackMapCompObjIso g b)).hom) =
      𝟙 _ ≫ ((transpIso f.unop j).hom ≫
        (𝟙 _ ≫ (transpIso (f.unop ≫ v) (schemeStackMapCompObjIso g b)).hom))
    rw [Category.id_comp, Category.id_comp, Category.id_comp]

/-- The section formula for `isomPointwiseRestrict`: the section `(v, j)` over `V` is sent to
`(v ≫ g, cₐ⁻¹ ≪≫ j ≪≫ c_b)`, where `cₐ` is the identification of the value of
`schemeStackMap g ≫ a` at `v` with the value of `a` at `v ≫ g` obtained by restricting
`schemeStackMapCompObjIso g a` along `v` (and `c_b` likewise). -/
theorem isomPointwiseRestrict_apply {G : SchPseudofunctor.{u}} {W T : Scheme.{u}}
    (g : W ⟶ T) (a b : (schemeStack T).toSchPseudofunctor ⟶ G)
    {V : Scheme.{u}} (v : V ⟶ W)
    (j : (((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨op V⟩).toFunctor.obj (mapObj v) ≅
      (((HodgeAtoms.schemeStackMap g).vcomp b).app ⟨op V⟩).toFunctor.obj (mapObj v)) :
    (isomPointwiseRestrict g a b).app (op V) ⟨v, j⟩ =
      Sigma.mk (v ≫ g)
        (show (a.app ⟨op V⟩).toFunctor.obj (mapObj (v ≫ g)) ≅
            (b.app ⟨op V⟩).toFunctor.obj (mapObj (v ≫ g)) from
          (schemeStackMapCompObjIsoAt g a v).symm ≪≫ j ≪≫ schemeStackMapCompObjIsoAt g b v) := by
  rfl

/-- Restriction of pointwise isomorphism sections lies over the base change along `g`:
composing with the structure morphism of `isomPointwise a b` is composing with the structure
morphism of the pulled-back pointwise presheaf followed by `yoneda.map g`. -/
theorem isomPointwiseRestrict_toBase {G : SchPseudofunctor.{u}} {W T : Scheme.{u}}
    (g : W ⟶ T) (a b : (schemeStack T).toSchPseudofunctor ⟶ G) :
    isomPointwiseRestrict g a b ≫ isomPointwiseToBase a b =
      isomPointwiseToBase ((HodgeAtoms.schemeStackMap g).vcomp a)
        ((HodgeAtoms.schemeStackMap g).vcomp b) ≫ yoneda.map g := by
  ext V x
  obtain ⟨v, j⟩ := x
  show (isomPointwiseToBase a b).app V ((isomPointwiseRestrict g a b).app V ⟨v, j⟩) =
    (yoneda.map g).app V ((isomPointwiseToBase _ _).app V ⟨v, j⟩)
  rw [isomPointwiseRestrict_apply, isomPointwiseToBase_app, isomPointwiseToBase_app]
  rfl

/-- The restriction square for pointwise isomorphism presheaves along a morphism of schemes
is a pullback square: a section of `isomPointwise a b` whose base morphism factors through
`g` as `v ≫ g` comes from a unique section over `v`. -/
theorem isomPointwiseRestrict_isPullback {G : SchPseudofunctor.{u}} {W T : Scheme.{u}}
    (g : W ⟶ T) (a b : (schemeStack T).toSchPseudofunctor ⟶ G) :
    IsPullback (isomPointwiseRestrict g a b)
      (isomPointwiseToBase ((HodgeAtoms.schemeStackMap g).vcomp a)
        ((HodgeAtoms.schemeStackMap g).vcomp b))
      (isomPointwiseToBase a b) (yoneda.map g) := by
  classical
  refine Stacks.CategoryTheory.Presheaf.isPullback_of_forall_app ?_ (fun Vop => ?_)
  · apply CategoryTheory.NatTrans.ext
    funext V
    refine ConcreteCategory.ext_apply fun ⟨v, j⟩ => ?_
    have h := congrArg (fun η => η.app V ⟨v, j⟩) (isomPointwiseRestrict_toBase g a b)
    simpa using h
  · obtain ⟨V⟩ := Vop
    rw [CategoryTheory.Limits.Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine ConcreteCategory.ext_apply fun ⟨v, j⟩ => ?_
      have h := congrArg (fun η => η.app (op V) ⟨v, j⟩) (isomPointwiseRestrict_toBase g a b)
      simpa using h
    · intro x₁ y₁ h
      obtain ⟨v, j⟩ := x₁
      obtain ⟨v', j'⟩ := y₁
      obtain ⟨ht, hf0eq⟩ := h
      rw [isomPointwiseToBase_app, isomPointwiseToBase_app] at hf0eq
      have hv : v = v' := hf0eq
      subst hv
      rw [isomPointwiseRestrict_apply, isomPointwiseRestrict_apply] at ht
      have hjeq : j = j' := by
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp ht).2
        have h3 := congrArg
          (fun i => schemeStackMapCompObjIsoAt g a v ≪≫ i ≪≫
            (schemeStackMapCompObjIsoAt g b v).symm) h2
        simpa [Iso.trans_assoc] using h3
      exact congrArg (Sigma.mk v) hjeq
    · intro x₂ x₃ hx
      obtain ⟨w, i⟩ := x₂
      rw [isomPointwiseToBase_app] at hx
      have hw : w = x₃ ≫ g := hx
      subst hw
      refine ⟨Sigma.mk x₃
        (schemeStackMapCompObjIsoAt g a x₃ ≪≫ i ≪≫
          (schemeStackMapCompObjIsoAt g b x₃).symm), ?_, ?_⟩
      · rw [isomPointwiseRestrict_apply]
        refine congrArg (Sigma.mk (x₃ ≫ g)) (Iso.ext ?_)
        simp [Iso.trans_hom, Iso.symm_hom, Iso.trans_assoc]
      · rw [isomPointwiseToBase_app]

/-- Restriction along `g` commutes with applying a strong transformation, up to the
associativity identification of triple composites of strong transformations: restricting and
then applying `r` agrees with applying `r` to the restricted transformations, reassociating,
and then restricting. -/
theorem isomPointwiseRestrict_comp {G H : SchPseudofunctor.{u}} {W T : Scheme.{u}}
    (g : W ⟶ T) (r : G ⟶ H)
    (a b : (schemeStack T).toSchPseudofunctor ⟶ G) :
    isomPointwiseRestrict g a b ≫ isomPointwiseComp r a b =
      (isomPointwiseComp r ((HodgeAtoms.schemeStackMap g).vcomp a)
          ((HodgeAtoms.schemeStackMap g).vcomp b) ≫
        (isomPointwiseIsoOfIso
          (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) a r))
          (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) b r))).hom) ≫
        isomPointwiseRestrict g (a.vcomp r) (b.vcomp r) := by
  apply CategoryTheory.NatTrans.ext
  funext V
  refine ConcreteCategory.ext_apply fun ⟨v, j⟩ => ?_
  change (isomPointwiseComp r a b).app V ((isomPointwiseRestrict g a b).app V ⟨v, j⟩) =
    (isomPointwiseRestrict g (a.vcomp r) (b.vcomp r)).app V
      ((isomPointwiseIsoOfIso
        (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) a r))
        (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) b r))).hom.app V
        ((isomPointwiseComp r ((HodgeAtoms.schemeStackMap g).vcomp a)
          ((HodgeAtoms.schemeStackMap g).vcomp b)).app V ⟨v, j⟩))
  rw [isomPointwiseRestrict_apply, isomPointwiseComp_apply, isomPointwiseComp_apply,
    isomPointwiseIsoOfIso_apply, isomPointwiseRestrict_apply]
  refine congrArg (Sigma.mk (v ≫ g)) ?_
  have hmapA : (r.app ⟨op W⟩).toFunctor.mapIso (schemeStackMapCompObjIso g a) =
      schemeStackMapCompObjIso g (a.vcomp r) := by
    apply Iso.ext
    simp only [schemeStackMapCompObjIso, Functor.mapIso_hom, CategoryTheory.eqToIso.hom,
      eqToHom_map]
  have hmapB : (r.app ⟨op W⟩).toFunctor.mapIso (schemeStackMapCompObjIso g b) =
      schemeStackMapCompObjIso g (b.vcomp r) := by
    apply Iso.ext
    simp only [schemeStackMapCompObjIso, Functor.mapIso_hom, CategoryTheory.eqToIso.hom,
      eqToHom_map]
  have hasA : strongTransIsoCompAt
        (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) a r)) (mapObj v) =
      eqToIso (congrArg (fun β => (β.app ⟨V⟩).toFunctor.obj (mapObj v))
        (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) a r)) := by
    apply Iso.ext
    simp [strongTransIsoCompAt_hom]
  have hasB : strongTransIsoCompAt
        (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) b r)) (mapObj v) =
      eqToIso (congrArg (fun β => (β.app ⟨V⟩).toFunctor.obj (mapObj v))
        (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) b r)) := by
    apply Iso.ext
    simp [strongTransIsoCompAt_hom]
  have hvA : (r.app ⟨op (unop V)⟩).toFunctor.mapIso
        (transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp a) (β := a) v
          (schemeStackMapCompObjIso g a)) =
      transpIso (α := ((HodgeAtoms.schemeStackMap g).vcomp a).vcomp r) (β := a.vcomp r) v
        ((r.app ⟨op W⟩).toFunctor.mapIso (schemeStackMapCompObjIso g a)) := by
    apply Iso.ext
    have h1 : ∀ x, ((((HodgeAtoms.schemeStackMap g).vcomp a).vcomp r).naturality
          v.op.toLoc).hom.toNatTrans.app x =
        (r.app ⟨op (unop V)⟩).toFunctor.map
            ((((HodgeAtoms.schemeStackMap g).vcomp a).naturality v.op.toLoc).hom.toNatTrans.app x) ≫
          (r.naturality v.op.toLoc).hom.toNatTrans.app
            ((((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨op W⟩).toFunctor.obj x) := by
      intro x
      simp [Pseudofunctor.StrongTrans.vcomp]
      convert Category.id_comp _ using 1
      try rfl
    have h2 : ∀ x, ((a.vcomp r).naturality v.op.toLoc).inv.toNatTrans.app x =
        (r.naturality v.op.toLoc).inv.toNatTrans.app
            ((a.app ⟨op W⟩).toFunctor.obj x) ≫
          (r.app ⟨op (unop V)⟩).toFunctor.map
            (((a.naturality v.op.toLoc).inv.toNatTrans.app x)) := by
      intro x
      simp [Pseudofunctor.StrongTrans.vcomp]
      convert Category.id_comp _ using 1
      try rfl
    have hn : (r.app ⟨op (unop V)⟩).toFunctor.map
          ((G.map v.op.toLoc).toFunctor.map (schemeStackMapCompObjIso g a).hom) ≫
          (r.naturality v.op.toLoc).hom.toNatTrans.app
            ((a.app ⟨op W⟩).toFunctor.obj (mapObj g)) =
        (r.naturality v.op.toLoc).hom.toNatTrans.app
            ((((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨op W⟩).toFunctor.obj (mapObj (𝟙 W))) ≫
          (H.map v.op.toLoc).toFunctor.map
            ((r.app ⟨op W⟩).toFunctor.map (schemeStackMapCompObjIso g a).hom) :=
      (r.naturality v.op.toLoc).hom.toNatTrans.naturality (schemeStackMapCompObjIso g a).hom
    have hcancel : (r.naturality v.op.toLoc).hom.toNatTrans.app
          ((a.app ⟨op W⟩).toFunctor.obj (mapObj g)) ≫
          (r.naturality v.op.toLoc).inv.toNatTrans.app
            ((a.app ⟨op W⟩).toFunctor.obj (mapObj g)) = 𝟙 _ :=
      Cat.Hom.hom_inv_id_toNatTrans_app (r.naturality v.op.toLoc) _
    refine Eq.symm ((transpIso_hom (α := ((HodgeAtoms.schemeStackMap g).vcomp a).vcomp r)
      (β := a.vcomp r) v _).trans ?_)
    change _ = (r.app ⟨op (unop V)⟩).toFunctor.map
      (transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp a) (β := a) v
        (schemeStackMapCompObjIso g a)).hom
    rw [transpIso_hom, appCompIso_hom, appCompIso_inv, appCompIso_hom, appCompIso_inv, h1, h2]
    simp only [Functor.map_comp, eqToHom_map, Functor.mapIso_hom]
    simp only [Category.assoc]
    rw [← reassoc_of% hn, reassoc_of% hcancel]
  have hvB : (r.app ⟨op (unop V)⟩).toFunctor.mapIso
        (transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp b) (β := b) v
          (schemeStackMapCompObjIso g b)) =
      transpIso (α := ((HodgeAtoms.schemeStackMap g).vcomp b).vcomp r) (β := b.vcomp r) v
        ((r.app ⟨op W⟩).toFunctor.mapIso (schemeStackMapCompObjIso g b)) := by
    apply Iso.ext
    have h1 : ∀ x, ((((HodgeAtoms.schemeStackMap g).vcomp b).vcomp r).naturality
          v.op.toLoc).hom.toNatTrans.app x =
        (r.app ⟨op (unop V)⟩).toFunctor.map
            ((((HodgeAtoms.schemeStackMap g).vcomp b).naturality v.op.toLoc).hom.toNatTrans.app x) ≫
          (r.naturality v.op.toLoc).hom.toNatTrans.app
            ((((HodgeAtoms.schemeStackMap g).vcomp b).app ⟨op W⟩).toFunctor.obj x) := by
      intro x
      simp [Pseudofunctor.StrongTrans.vcomp]
      convert Category.id_comp _ using 1
      try rfl
    have h2 : ∀ x, ((b.vcomp r).naturality v.op.toLoc).inv.toNatTrans.app x =
        (r.naturality v.op.toLoc).inv.toNatTrans.app
            ((b.app ⟨op W⟩).toFunctor.obj x) ≫
          (r.app ⟨op (unop V)⟩).toFunctor.map
            (((b.naturality v.op.toLoc).inv.toNatTrans.app x)) := by
      intro x
      simp [Pseudofunctor.StrongTrans.vcomp]
      convert Category.id_comp _ using 1
      try rfl
    have hn : (r.app ⟨op (unop V)⟩).toFunctor.map
          ((G.map v.op.toLoc).toFunctor.map (schemeStackMapCompObjIso g b).hom) ≫
          (r.naturality v.op.toLoc).hom.toNatTrans.app
            ((b.app ⟨op W⟩).toFunctor.obj (mapObj g)) =
        (r.naturality v.op.toLoc).hom.toNatTrans.app
            ((((HodgeAtoms.schemeStackMap g).vcomp b).app ⟨op W⟩).toFunctor.obj (mapObj (𝟙 W))) ≫
          (H.map v.op.toLoc).toFunctor.map
            ((r.app ⟨op W⟩).toFunctor.map (schemeStackMapCompObjIso g b).hom) :=
      (r.naturality v.op.toLoc).hom.toNatTrans.naturality (schemeStackMapCompObjIso g b).hom
    have hcancel : (r.naturality v.op.toLoc).hom.toNatTrans.app
          ((b.app ⟨op W⟩).toFunctor.obj (mapObj g)) ≫
          (r.naturality v.op.toLoc).inv.toNatTrans.app
            ((b.app ⟨op W⟩).toFunctor.obj (mapObj g)) = 𝟙 _ :=
      Cat.Hom.hom_inv_id_toNatTrans_app (r.naturality v.op.toLoc) _
    refine Eq.symm ((transpIso_hom (α := ((HodgeAtoms.schemeStackMap g).vcomp b).vcomp r)
      (β := b.vcomp r) v _).trans ?_)
    change _ = (r.app ⟨op (unop V)⟩).toFunctor.map
      (transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp b) (β := b) v
        (schemeStackMapCompObjIso g b)).hom
    rw [transpIso_hom, appCompIso_hom, appCompIso_inv, appCompIso_hom, appCompIso_inv, h1, h2]
    simp only [Functor.map_comp, eqToHom_map, Functor.mapIso_hom]
    simp only [Category.assoc]
    rw [← reassoc_of% hn, reassoc_of% hcancel]
  have step1 : (r.app ⟨V⟩).toFunctor.mapIso
        ((schemeStackMapCompObjIsoAt g a v).symm ≪≫ j ≪≫ schemeStackMapCompObjIsoAt g b v) =
      ((r.app ⟨V⟩).toFunctor.mapIso (schemeStackMapCompObjIsoAt g a v)).symm ≪≫
        (r.app ⟨V⟩).toFunctor.mapIso j ≪≫
        (r.app ⟨V⟩).toFunctor.mapIso (schemeStackMapCompObjIsoAt g b v) := by
    simp [Functor.mapIso_trans, Functor.mapIso_symm]
  have step2A : (r.app ⟨V⟩).toFunctor.mapIso (schemeStackMapCompObjIsoAt g a v) =
      eqToIso (congrArg (fun (q : unop V ⟶ W) =>
          (((HodgeAtoms.schemeStackMap g).vcomp (a.vcomp r)).app ⟨V⟩).toFunctor.obj (mapObj q))
        (show v = v ≫ 𝟙 W by simp)) ≪≫
        transpIso (α := ((HodgeAtoms.schemeStackMap g).vcomp a).vcomp r) (β := a.vcomp r) v
          (schemeStackMapCompObjIso g (a.vcomp r)) := by
    show (r.app ⟨op (unop V)⟩).toFunctor.mapIso
        ((eqToIso (congrArg (fun (q : unop V ⟶ W) =>
            (((HodgeAtoms.schemeStackMap g).vcomp a).app ⟨op (unop V)⟩).toFunctor.obj (mapObj q))
          (show v = v ≫ 𝟙 W by simp))) ≪≫
          transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp a) (β := a) v
            (schemeStackMapCompObjIso g a)) = _
    rw [Functor.mapIso_trans, hvA, hmapA]
    apply Iso.ext
    simp [eqToHom_map]
  have step2B : (r.app ⟨V⟩).toFunctor.mapIso (schemeStackMapCompObjIsoAt g b v) =
      eqToIso (congrArg (fun (q : unop V ⟶ W) =>
          (((HodgeAtoms.schemeStackMap g).vcomp (b.vcomp r)).app ⟨V⟩).toFunctor.obj (mapObj q))
        (show v = v ≫ 𝟙 W by simp)) ≪≫
        transpIso (α := ((HodgeAtoms.schemeStackMap g).vcomp b).vcomp r) (β := b.vcomp r) v
          (schemeStackMapCompObjIso g (b.vcomp r)) := by
    show (r.app ⟨op (unop V)⟩).toFunctor.mapIso
        ((eqToIso (congrArg (fun (q : unop V ⟶ W) =>
            (((HodgeAtoms.schemeStackMap g).vcomp b).app ⟨op (unop V)⟩).toFunctor.obj (mapObj q))
          (show v = v ≫ 𝟙 W by simp))) ≪≫
          transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp b) (β := b) v
            (schemeStackMapCompObjIso g b)) = _
    rw [Functor.mapIso_trans, hvB, hmapB]
    apply Iso.ext
    simp [eqToHom_map]
  rw [step1, step2A, step2B, hasA, hasB]
  apply Iso.ext
  simp [schemeStackMapCompObjIsoAt, Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
    eqToHom_trans]
  have hαA : transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp (a.vcomp r)) (β := a.vcomp r) v
        (schemeStackMapCompObjIso g (a.vcomp r)) =
      transpIso (α := ((HodgeAtoms.schemeStackMap g).vcomp a).vcomp r) (β := a.vcomp r) v
        (schemeStackMapCompObjIso g (a.vcomp r)) :=
    transpIso_vcomp_assoc g r a v _
  have hαB : transpIso (α := (HodgeAtoms.schemeStackMap g).vcomp (b.vcomp r)) (β := b.vcomp r) v
        (schemeStackMapCompObjIso g (b.vcomp r)) =
      transpIso (α := ((HodgeAtoms.schemeStackMap g).vcomp b).vcomp r) (β := b.vcomp r) v
        (schemeStackMapCompObjIso g (b.vcomp r)) :=
    transpIso_vcomp_assoc g r b v _
  rw [hαA, hαB]
  exact (congrArg
    (fun x => (transpIso (α := ((HodgeAtoms.schemeStackMap g).vcomp a).vcomp r) (β := a.vcomp r) v
      (schemeStackMapCompObjIso g (a.vcomp r))).inv ≫ x)
    (Category.id_comp ((r.app ⟨V⟩).toFunctor.map j.hom ≫
      (transpIso (α := ((HodgeAtoms.schemeStackMap g).vcomp b).vcomp r) (β := b.vcomp r) v
        (schemeStackMapCompObjIso g (b.vcomp r))).hom))).symm

/-- The square mixing restriction along `g` and the map induced by a strong transformation
`r` between pointwise isomorphism presheaves is a pullback square, by pasting the two
restriction pullback squares along `yoneda.map g`. -/
theorem isomPointwiseRestrict_comp_isPullback {G H : SchPseudofunctor.{u}} {W T : Scheme.{u}}
    (g : W ⟶ T) (r : G ⟶ H)
    (a b : (schemeStack T).toSchPseudofunctor ⟶ G) :
    IsPullback (isomPointwiseRestrict g a b)
      (isomPointwiseComp r ((HodgeAtoms.schemeStackMap g).vcomp a)
          ((HodgeAtoms.schemeStackMap g).vcomp b) ≫
        (isomPointwiseIsoOfIso
          (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) a r))
          (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) b r))).hom)
      (isomPointwiseComp r a b)
      (isomPointwiseRestrict g (a.vcomp r) (b.vcomp r)) := by
  refine IsPullback.of_bot (s := ?_) (p := isomPointwiseRestrict_comp g r a b)
    (t := isomPointwiseRestrict_isPullback g (a.vcomp r) (b.vcomp r))
  have h1 : (isomPointwiseIsoOfIso
        (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) a r))
        (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) b r))).hom ≫
      isomPointwiseToBase ((HodgeAtoms.schemeStackMap g).vcomp (a.vcomp r))
        ((HodgeAtoms.schemeStackMap g).vcomp (b.vcomp r)) =
    isomPointwiseToBase (((HodgeAtoms.schemeStackMap g).vcomp a).vcomp r)
      (((HodgeAtoms.schemeStackMap g).vcomp b).vcomp r) := by
    ext V x
    obtain ⟨v, j⟩ := x
    show (isomPointwiseToBase _ _).app V
        ((isomPointwiseIsoOfIso _ _).hom.app V ⟨v, j⟩) =
      (isomPointwiseToBase _ _).app V ⟨v, j⟩
    rw [isomPointwiseIsoOfIso_apply, isomPointwiseToBase_app, isomPointwiseToBase_app]
  rw [Category.assoc, h1, isomPointwiseComp_toBase, isomPointwiseComp_toBase]
  exact isomPointwiseRestrict_isPullback g a b

end HodgeAtoms.Stack
