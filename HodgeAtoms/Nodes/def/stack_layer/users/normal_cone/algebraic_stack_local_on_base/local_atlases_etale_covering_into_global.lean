module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `F` and `G` be pseudofunctors from schemes to categories in a universe `u`, let `f : F ⟶ G`
be a strong transformation, let `T` be a scheme and `t : h_T ⟶ G` a strong transformation from the
stack of `T`, and let `q_i : h_{U_i} ⟶ h_T` be a jointly surjective family of strong transformations
representable by étale maps, indexed by a type `I` in universe `u`. Assume that for every `i` the
2-fibre product of `f` and `t ∘ q_i` is represented by an algebraic space. Let `P` be the presheaf
of isomorphism classes of the 2-fibre product of `f` and `t`. Then there is a family of schemes `V_i`
and morphisms of presheaves `a_i :  h_{V_i} → P` such that each `a_i` is an étale morphism of
presheaves, and the family is jointly surjective after every base change to a scheme. -/
@[blueprint "local_atlases_etale_covering_into_global"]
theorem local_atlases_etale_covering_into_global
    {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G)
    {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    {I : Type u} (U : I → Scheme.{u})
    (q : ∀ i, ((schemeStack (U i)).toSchPseudofunctor).StrongTrans
      ((schemeStack T).toSchPseudofunctor))
    (hq_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i))
    (hq_joint : ∀ (x : T), ∃ (i : I)
      (R : SpaceRep (q i) (Pseudofunctor.StrongTrans.id _))
      (y : Points R.space), Points.map R.toBase y = schemePoint T x)
    (hlocal : ∀ i, Nonempty (SpaceRep f (Pseudofunctor.StrongTrans.vcomp (q i) t)))
    [∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))] :
    ∃ (V : I → Scheme.{u})
      (a : ∀ i, yoneda.obj (V i) ⟶ isoClassPresheaf
        (fun b : Scheme.{u}ᵒᵖ =>
          CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
        (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
        (fun b => twoFibreProductMapId.{u, u + 1} f t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)),
      ∃ (ha : ∀ i, MorphismProperty.presheaf @Etale (a i)),
      ∀ ⦃T' : Scheme.{u}⦄ (g : yoneda.obj T' ⟶ isoClassPresheaf
          (fun b : Scheme.{u}ᵒᵖ =>
            CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
          (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
          (fun b => twoFibreProductMapId.{u, u + 1} f t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)) (x : T'),
        ∃ i, x ∈ Set.range ((ha i).rep.snd g) := by
  classical
  let D : Scheme.{u}ᵒᵖ → Type (u + 1) := fun b =>
    CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let M : ∀ {b b' : Scheme.{u}ᵒᵖ}, (b ⟶ b') → (D b ⥤ D b') :=
    fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v
  let mId : ∀ b, M (𝟙 b) ≅ 𝟭 (D b) := fun b => twoFibreProductMapId.{u, u + 1} f t b
  let mComp : ∀ {b₀ b₁ b₂ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂),
      M (v ≫ w) ≅ M v ⋙ M w := fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl
  let P : SchemePresheaf.{u} := isoClassPresheaf D M mId mComp
  -- Step 1: Extract `g i : U i ⟶ T`, `W i`, `aW i : W i ⟶ U i` with `Surjective (aW i)`,
  -- `Etale (aW i ≫ g i)`, and `{aW i ≫ g i}` jointly surjective on `T`.
  let g : ∀ i : I, U i ⟶ T := fun i =>
    (((q i).app ⟨op (U i)⟩).toFunctor.obj
      (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ from ⟨⟨𝟙 (U i)⟩⟩)).down.as
  have hq_apply : ∀ (i : I) {Z : Scheme.{u}} (h : Z ⟶ U i),
      ((q i).app ⟨op Z⟩).toFunctor.obj
        (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨h⟩⟩) =
      (show (schemeStack T).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨h ≫ g i⟩⟩) := by
    intro i Z h
    have hnat := (Cat.Hom.toNatIso ((q i).naturality h.op.toLoc)).hom.app
      (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ from ⟨⟨𝟙 (U i)⟩⟩)
    have h1 : (((schemeStack (U i)).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
        (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ from ⟨⟨𝟙 (U i)⟩⟩)) =
        (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨h⟩⟩) :=
      ULift.ext (Discrete.ext (Category.comp_id h))
    have h2 : (((q i).app ⟨op Z⟩).toFunctor.obj
        (((schemeStack (U i)).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ from ⟨⟨𝟙 (U i)⟩⟩))) =
        (((schemeStack T).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          (((q i).app ⟨op (U i)⟩).toFunctor.obj
            (show (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ from ⟨⟨𝟙 (U i)⟩⟩))) :=
      ULift.ext (Discrete.ext (Discrete.eq_of_hom hnat))
    rw [h1] at h2
    exact h2
  have hFieldSub : ∀ {K : Scheme.{u}}, IsSpecOfField K → Subsingleton K ∧ Nonempty K := by
    intro K hK
    obtain ⟨K₀, hK₀, ⟨e⟩⟩ := hK
    let _ := hK₀.toField
    let e : K ≅ Spec (CommRingCat.of K₀) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv (Classical.arbitrary (PrimeSpectrum K₀))⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  let evalPt : Points (yoneda.obj T) → T :=
    Points.lift (fun a => (show a.S ⟶ T from a.x) (Classical.choice (hFieldSub a.isSpecOfField).2)) (by
      rintro a b ⟨L, hL, iL, jL, hEq⟩
      let l₀ : L := Classical.choice (hFieldSub hL).2
      let ax : a.S ⟶ T := a.x
      let bx : b.S ⟶ T := b.x
      have hcomp : iL ≫ ax = jL ≫ bx := hEq
      have h1 : ax (iL l₀) = bx (jL l₀) := by
        simpa [Scheme.Hom.comp_apply] using congrArg (fun φ : L ⟶ T => φ l₀) hcomp
      have ha : iL l₀ = Classical.choice (hFieldSub a.isSpecOfField).2 :=
        @Subsingleton.elim _ (hFieldSub a.isSpecOfField).1 _ _
      have hb : jL l₀ = Classical.choice (hFieldSub b.isSpecOfField).2 :=
        @Subsingleton.elim _ (hFieldSub b.isSpecOfField).1 _ _
      rw [← ha, ← hb]
      exact h1)
  have heval_scheme : ∀ t₀ : T, evalPt (schemePoint T t₀) = t₀ := by
    intro t₀
    dsimp only [evalPt, schemePoint]
    rw [Points.lift_mk]
    exact T.fromSpecResidueField_apply t₀ _
  have hEtChart : ∀ i : I, ∃ (W : Scheme.{u}) (aW : W ⟶ U i),
      Surjective aW ∧ Etale (aW ≫ g i) := by
    intro i
    obtain ⟨R₀, π₀, hπ₀⟩ := (hq_etale i).2.2 T (Pseudofunctor.StrongTrans.id _)
    let toU : R₀.space ⟶ yoneda.obj (U i) :=
      { app := fun b => TypeCat.ofHom fun r =>
          (((R₀.equiv b).obj (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨r⟩⟩)).fst).down.as
        naturality := fun b b' φ => by
          ext r
          have hnat := ((R₀.naturality φ).hom.app
            (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨r⟩⟩)).fst
          exact Discrete.eq_of_hom hnat }
    have htoU_base : toU ≫ yoneda.map (g i) = R₀.toBase := by
      ext b r
      let c := (R₀.equiv b).obj (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨r⟩⟩)
      have hiso : (show (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ from
          ((q i).app ⟨b⟩).toFunctor.obj c.fst) = c.snd :=
        ULift.ext (Discrete.ext (Discrete.eq_of_hom c.iso.hom))
      have hfst := hq_apply i c.fst.down.as
      exact congrArg (fun z => z.down.as) (hfst.symm.trans hiso)
    have htoU_iso : IsIso toU := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro b
      rw [isIso_iff_bijective]
      constructor
      · intro r₁ r₂ hr
        let c₁ := (R₀.equiv b).obj (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨r₁⟩⟩)
        let c₂ := (R₀.equiv b).obj (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨r₂⟩⟩)
        have hfst_eq : c₁.fst = c₂.fst := ULift.ext (Discrete.ext hr)
        have hsnd_eq : c₁.snd = c₂.snd := by
          have h1 : c₁.snd = ((q i).app ⟨b⟩).toFunctor.obj c₁.fst :=
            (ULift.ext (Discrete.ext (Discrete.eq_of_hom c₁.iso.hom))).symm
          have h2 : c₂.snd = ((q i).app ⟨b⟩).toFunctor.obj c₂.fst :=
            (ULift.ext (Discrete.ext (Discrete.eq_of_hom c₂.iso.hom))).symm
          rw [h1, h2, hfst_eq]
        have hc_hom : c₁ ⟶ c₂ :=
          { fst := eqToHom hfst_eq
            snd := eqToHom hsnd_eq
            w := by
              cases ((q i).app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫ c₂.iso.hom
              cases c₁.iso.hom ≫ eqToHom hsnd_eq; rfl }
        have := R₀.isEquivalence b
        exact Discrete.eq_of_hom ((R₀.equiv b).preimage hc_hom)
      · intro h
        let c : Limits.CategoricalPullback (((q i).app ⟨b⟩).toFunctor)
            (((Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor).app ⟨b⟩).toFunctor) :=
          { fst := show (schemeStack (U i)).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨h⟩⟩
            snd := show (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨h ≫ g i⟩⟩
            iso := eqToIso (hq_apply i h) }
        have := R₀.isEquivalence b
        let r_obj := (R₀.equiv b).objPreimage c
        refine ⟨r_obj.down.as, ?_⟩
        exact Discrete.eq_of_hom ((R₀.equiv b).objObjPreimageIso c).hom.fst
    let aW : π₀.U ⟶ U i := yoneda.preimage (π₀.a ≫ toU)
    have haW_yon : yoneda.map aW = π₀.a ≫ toU := yoneda.map_preimage _
    have hpb : IsPullback (𝟙 (yoneda.obj π₀.U)) (yoneda.map aW) π₀.a (inv toU) := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      rw [Category.id_comp, haW_yon, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have haW_surj : Surjective aW :=
      π₀.isEtaleAtlas.surjective.property (inv toU) (𝟙 _) aW hpb
    have hcomp : aW ≫ g i = yoneda.preimage (π₀.a ≫ R₀.toBase) := by
      apply yoneda.map_injective
      rw [Functor.map_comp, haW_yon, Category.assoc, htoU_base, yoneda.map_preimage]
    exact ⟨π₀.U, aW, haW_surj, hcomp ▸ hπ₀⟩
  choose W aW haW_surj haW_et using hEtChart
  have hjoint_W : ∀ t₀ : T, ∃ (i : I) (w : W i), (aW i ≫ g i) w = t₀ := by
    intro t₀
    obtain ⟨i, R', y, hy⟩ := hq_joint t₀
    obtain ⟨pt₀, rfl⟩ := Points.exists_rep y
    let c := (R'.equiv (op pt₀.S)).obj
      (show ULift.{u + 1} (Discrete (R'.space.obj (op pt₀.S))) from ⟨⟨pt₀.x⟩⟩)
    let u : pt₀.S ⟶ U i := c.fst.down.as
    let rbase : pt₀.S ⟶ T := R'.toBase.app (op pt₀.S) pt₀.x
    have hu_eq : u ≫ g i = rbase := by
      have hiso : ((q i).app ⟨op pt₀.S⟩).toFunctor.obj c.fst = c.snd :=
        ULift.ext (Discrete.ext (Discrete.eq_of_hom c.iso.hom))
      exact congrArg (fun z => z.down.as) ((hq_apply i u).symm.trans hiso)
    have hgt : g i (u (Classical.choice (hFieldSub pt₀.isSpecOfField).2)) = t₀ := by
      have h1 := congrArg evalPt hy
      rw [heval_scheme, Points.map_mk] at h1
      dsimp only [evalPt] at h1
      rw [Points.lift_mk] at h1
      change rbase (Classical.choice (hFieldSub pt₀.isSpecOfField).2) = t₀ at h1
      rw [← hu_eq, Scheme.Hom.comp_apply] at h1
      exact h1
    obtain ⟨w, hw⟩ := (haW_surj i).surj (u (Classical.choice (hFieldSub pt₀.isSpecOfField).2))
    exact ⟨i, w, by rw [Scheme.Hom.comp_apply, hw, hgt]⟩
  -- Step 2: Projection `πT : P ⟶ yoneda.obj T`.
  let liftP {b : Scheme.{u}ᵒᵖ} {α : Type u} (fn : D b → α)
      (hfn : ∀ c₁ c₂, Nonempty (c₁ ≅ c₂) → fn c₁ = fn c₂) (z : P.obj b) : α :=
    Quotient.lift fn (fun c₁ c₂ h => hfn c₁ c₂ h)
      ((equivShrink.{u} (Quotient (isIsomorphicSetoid (D b)))).symm z)
  have liftP_isoClass : ∀ {b : Scheme.{u}ᵒᵖ} {α : Type u} (fn : D b → α)
      (hfn : ∀ c₁ c₂, Nonempty (c₁ ≅ c₂) → fn c₁ = fn c₂) (c : D b),
      liftP fn hfn (isoClass M mId mComp c) = fn c := by
    intro b α fn hfn c
    dsimp [liftP, isoClass]
    rw [Equiv.symm_apply_apply]; rfl
  let πT : P ⟶ yoneda.obj T :=
    { app := fun b => TypeCat.ofHom (liftP (fun c => pt (yoneda.obj T) (T := b.unop) c.snd)
        (fun _ _ ⟨e⟩ => hom_eq (yoneda.obj T) (T := b.unop) e.hom.snd))
      naturality := fun {b b'} v => by
        apply ConcreteCategory.hom_ext
        intro z
        obtain ⟨c, rfl⟩ := exists_isoClass_eq M mId mComp z
        change liftP _ _ (P.map v (isoClass M mId mComp c)) =
          (yoneda.obj T).map v (liftP _ _ (isoClass M mId mComp c))
        rw [map_isoClass M mId mComp v c, liftP_isoClass, liftP_isoClass]
        rfl }
  -- Step 3: For each `i`, pick `R_i : SpaceRep f ((q i).vcomp t)` and an étale atlas `b_i : U'_i ⟶ R_i.space`,
  -- and pull back `b_i` along `aW i : W i ⟶ U i` to get `V i := U'_i ×_{U i} W i ⟶ P`.
  let R : ∀ i : I, SpaceRep f ((q i).vcomp t) := fun i => Classical.choice (hlocal i)
  let toGlobal (i : I) {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (((q i).vcomp t).app ⟨b⟩).toFunctor) : D b :=
    ⟨c.fst, ((q i).app ⟨b⟩).toFunctor.obj c.snd, c.iso⟩
  let toP (i : I) : (R i).space ⟶ P :=
    { app := fun b => TypeCat.ofHom fun x => isoClass M mId mComp (toGlobal i ((R i).objOf x))
      naturality := fun {b b'} v => by
        apply ConcreteCategory.hom_ext
        intro x
        change isoClass M mId mComp (toGlobal i ((R i).objOf ((R i).space.map v x))) =
          P.map v (isoClass M mId mComp (toGlobal i ((R i).objOf x)))
        rw [map_isoClass M mId mComp v _, isoClass_eq_iff M mId mComp]
        have eNat : (R i).objOf ((R i).space.map v x) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f ((q i).vcomp t) v).obj ((R i).objOf x) :=
          ((R i).naturality v).app (show ULift.{u + 1} (Discrete ((R i).space.obj b)) from ⟨⟨x⟩⟩)
        let e1 : toGlobal i ((R i).objOf ((R i).space.map v x)) ≅
            toGlobal i ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f ((q i).vcomp t) v).obj
              ((R i).objOf x)) :=
          CategoricalPullback.mkIso
            { hom := eNat.hom.fst, inv := eNat.inv.fst
              hom_inv_id := congrArg CategoricalPullback.Hom.fst eNat.hom_inv_id
              inv_hom_id := congrArg CategoricalPullback.Hom.fst eNat.inv_hom_id }
            (((q i).app ⟨b'⟩).toFunctor.mapIso
              { hom := eNat.hom.snd, inv := eNat.inv.snd
                hom_inv_id := congrArg CategoricalPullback.Hom.snd eNat.hom_inv_id
                inv_hom_id := congrArg CategoricalPullback.Hom.snd eNat.inv_hom_id })
            eNat.hom.w
        let c := (R i).objOf x
        let e2 : toGlobal i ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f ((q i).vcomp t) v).obj c) ≅
            (M v).obj (toGlobal i c) :=
          CategoricalPullback.mkIso (Iso.refl _)
            ((Cat.Hom.toNatIso ((q i).naturality v.toLoc)).app c.snd) (by
              erw [(f.app ⟨b'⟩).toFunctor.map_id _, Category.id_comp]
              have hinv : (((q i).vcomp t).naturality v.toLoc).inv.toNatTrans.app c.snd =
                  (t.naturality v.toLoc).inv.toNatTrans.app (((q i).app ⟨b⟩).toFunctor.obj c.snd) ≫
                  (t.app ⟨b'⟩).toFunctor.map (((q i).naturality v.toLoc).inv.toNatTrans.app c.snd) :=
                Pseudofunctor.StrongTrans.comp_naturality_inv_app (q i) t v.toLoc c.snd
              change (f.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
                  (G.map v.toLoc).toFunctor.map c.iso.hom ≫
                  (t.naturality v.toLoc).inv.toNatTrans.app (((q i).app ⟨b⟩).toFunctor.obj c.snd) =
                ((f.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
                  (G.map v.toLoc).toFunctor.map c.iso.hom ≫
                  (((q i).vcomp t).naturality v.toLoc).inv.toNatTrans.app c.snd) ≫
                  (t.app ⟨b'⟩).toFunctor.map (((q i).naturality v.toLoc).hom.toNatTrans.app c.snd)
              have hcancel :
                  ((t.naturality v.toLoc).inv.toNatTrans.app (((q i).app ⟨b⟩).toFunctor.obj c.snd) ≫
                    (t.app ⟨b'⟩).toFunctor.map (((q i).naturality v.toLoc).inv.toNatTrans.app c.snd)) ≫
                    (t.app ⟨b'⟩).toFunctor.map (((q i).naturality v.toLoc).hom.toNatTrans.app c.snd) =
                  (t.naturality v.toLoc).inv.toNatTrans.app (((q i).app ⟨b⟩).toFunctor.obj c.snd) := by
                rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
                  Cat.Hom.inv_hom_id_toNatTrans_app]
                erw [(t.app ⟨b'⟩).toFunctor.map_id _, Category.comp_id]
              rw [hinv]
              calc (f.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
                      (G.map v.toLoc).toFunctor.map c.iso.hom ≫
                      (t.naturality v.toLoc).inv.toNatTrans.app (((q i).app ⟨b⟩).toFunctor.obj c.snd)
                  = (f.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
                      (G.map v.toLoc).toFunctor.map c.iso.hom ≫
                      ((t.naturality v.toLoc).inv.toNatTrans.app (((q i).app ⟨b⟩).toFunctor.obj c.snd) ≫
                        (t.app ⟨b'⟩).toFunctor.map (((q i).naturality v.toLoc).inv.toNatTrans.app c.snd)) ≫
                      (t.app ⟨b'⟩).toFunctor.map (((q i).naturality v.toLoc).hom.toNatTrans.app c.snd) :=
                    congrArg _ (congrArg _ hcancel.symm)
                _ = ((f.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
                      (G.map v.toLoc).toFunctor.map c.iso.hom ≫
                      (t.naturality v.toLoc).inv.toNatTrans.app (((q i).app ⟨b⟩).toFunctor.obj c.snd) ≫
                        (t.app ⟨b'⟩).toFunctor.map (((q i).naturality v.toLoc).inv.toNatTrans.app c.snd)) ≫
                      (t.app ⟨b'⟩).toFunctor.map (((q i).naturality v.toLoc).hom.toNatTrans.app c.snd) := by
                    simp only [Category.assoc])
        exact ⟨e1 ≪≫ e2⟩ }
  -- Key pullback square: `R_i.space ≅ P ×_{h_T} h_{U_i}`.
  have hsq_R : ∀ i : I, IsPullback (toP i) (R i).toBase πT (yoneda.map (g i)) := by
    intro i
    have hw : toP i ≫ πT = (R i).toBase ≫ yoneda.map (g i) := by
      ext b x
      change liftP _ _ (isoClass M mId mComp (toGlobal i ((R i).objOf x))) =
        ((R i).toBase.app b x) ≫ g i
      rw [liftP_isoClass]
      exact congrArg (fun z => z.down.as) (hq_apply i ((R i).toBase.app b x))
    have hpointOf_eq : ∀ {b : Scheme.{u}ᵒᵖ}
        {c d : CategoricalPullback (f.app ⟨b⟩).toFunctor (((q i).vcomp t).app ⟨b⟩).toFunctor},
        (R i).pointOf c = (R i).pointOf d ↔ Nonempty (c ≅ d) := by
      intro b c d
      have := (R i).isEquivalence b
      constructor
      · intro h
        have ec : (R i).objOf ((R i).pointOf c) ≅ c := ((R i).equiv b).asEquivalence.counitIso.app c
        have ed : (R i).objOf ((R i).pointOf d) ≅ d := ((R i).equiv b).asEquivalence.counitIso.app d
        exact ⟨ec.symm ≪≫ eqToIso (congrArg (R i).objOf h) ≪≫ ed⟩
      · rintro ⟨e⟩
        exact hom_eq (R i).space (T := b.unop) (((R i).equiv b).inv.map e.hom)
    have hpb_b : ∀ (b : Scheme.{u}ᵒᵖ),
        (∀ x₁ x₂ : (R i).space.obj b,
          (toP i).app b x₁ = (toP i).app b x₂ → (R i).toBase.app b x₁ = (R i).toBase.app b x₂ →
            x₁ = x₂) ∧
        (∀ (z : P.obj b) (w : b.unop ⟶ U i),
          πT.app b z = w ≫ g i →
            ∃ x : (R i).space.obj b, (toP i).app b x = z ∧ (R i).toBase.app b x = w) := by
      intro b
      constructor
      · intro x₁ x₂ hp hb
        obtain ⟨eG⟩ := (isoClass_eq_iff M mId mComp).1 hp
        have hsnd : ((R i).objOf x₁).snd = ((R i).objOf x₂).snd := by
          apply ULift.ext; apply Discrete.ext; exact hb
        have hc : (R i).objOf x₁ ≅ (R i).objOf x₂ :=
          CategoricalPullback.mkIso
            { hom := eG.hom.fst, inv := eG.inv.fst
              hom_inv_id := congrArg CategoricalPullback.Hom.fst eG.hom_inv_id
              inv_hom_id := congrArg CategoricalPullback.Hom.fst eG.inv_hom_id }
            (eqToIso hsnd) (by
              have hwe := eG.hom.w
              dsimp [toGlobal] at hwe
              change (f.app ⟨b⟩).toFunctor.map eG.hom.fst ≫ ((R i).objOf x₂).iso.hom =
                ((R i).objOf x₁).iso.hom ≫ (((q i).vcomp t).app ⟨b⟩).toFunctor.map (eqToHom hsnd)
              refine hwe.trans (congrArg _ ?_)
              change (t.app ⟨b⟩).toFunctor.map eG.hom.snd =
                (t.app ⟨b⟩).toFunctor.map (((q i).app ⟨b⟩).toFunctor.map (eqToHom hsnd))
              exact congrArg (t.app ⟨b⟩).toFunctor.map Discrete.hom_eq)
        have hx := (hpointOf_eq.2 ⟨hc⟩)
        simpa [(R i).pointOf_objOf] using hx
      · intro z w hzw
        obtain ⟨c, rfl⟩ := exists_isoClass_eq M mId mComp z
        have hcw : pt (yoneda.obj T) (T := b.unop) c.snd = w ≫ g i := by
          simpa [πT, liftP_isoClass] using hzw
        let wObj : (schemeStack (U i)).toSchPseudofunctor.obj ⟨b⟩ :=
          show ULift.{u + 1} (Discrete (b.unop ⟶ U i)) from ⟨⟨w⟩⟩
        have hsnd : c.snd = ((q i).app ⟨b⟩).toFunctor.obj wObj := by
          rw [hq_apply i w]
          apply ULift.ext; apply Discrete.ext; exact hcw
        let cU : CategoricalPullback (f.app ⟨b⟩).toFunctor (((q i).vcomp t).app ⟨b⟩).toFunctor :=
          ⟨c.fst, wObj, c.iso ≪≫ (t.app ⟨b⟩).toFunctor.mapIso (eqToIso hsnd)⟩
        let x : (R i).space.obj b := (R i).pointOf cU
        have := (R i).isEquivalence b
        have ec : (R i).objOf x ≅ cU := ((R i).equiv b).asEquivalence.counitIso.app cU
        refine ⟨x, ?_, ?_⟩
        · change isoClass M mId mComp (toGlobal i ((R i).objOf x)) = isoClass M mId mComp c
          rw [isoClass_eq_iff M mId mComp]
          let e1 : toGlobal i ((R i).objOf x) ≅ toGlobal i cU :=
            CategoricalPullback.mkIso
              { hom := ec.hom.fst, inv := ec.inv.fst
                hom_inv_id := congrArg CategoricalPullback.Hom.fst ec.hom_inv_id
                inv_hom_id := congrArg CategoricalPullback.Hom.fst ec.inv_hom_id }
              (((q i).app ⟨b⟩).toFunctor.mapIso
                { hom := ec.hom.snd, inv := ec.inv.snd
                  hom_inv_id := congrArg CategoricalPullback.Hom.snd ec.hom_inv_id
                  inv_hom_id := congrArg CategoricalPullback.Hom.snd ec.inv_hom_id })
              ec.hom.w
          let e2 : toGlobal i cU ≅ c :=
            CategoricalPullback.mkIso (Iso.refl _) (eqToIso hsnd.symm) (by
              erw [(f.app ⟨b⟩).toFunctor.map_id _, Category.id_comp]
              change c.iso.hom = (c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd)) ≫
                (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm)
              rw [Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                CategoryTheory.Functor.map_id, Category.comp_id])
          exact ⟨e1 ≪≫ e2⟩
        · exact hom_eq (yoneda.obj (U i)) (T := b.unop) ec.hom.snd
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_)
    · intro l
      exact
        { app := fun b => TypeCat.ofHom fun y =>
            Classical.choose ((hpb_b b).2 (l.fst.app b y) (l.snd.app b y)
              (congrArg (fun k : l.pt ⟶ yoneda.obj T => k.app b y) l.condition))
          naturality := fun {b b'} v => by
            apply ConcreteCategory.hom_ext
            intro y
            apply (hpb_b b').1
            · have h1 := (Classical.choose_spec ((hpb_b b).2 (l.fst.app b y) (l.snd.app b y)
                (congrArg (fun k : l.pt ⟶ yoneda.obj T => k.app b y) l.condition))).1
              have h2 := (Classical.choose_spec ((hpb_b b').2 (l.fst.app b' (l.pt.map v y))
                (l.snd.app b' (l.pt.map v y))
                (congrArg (fun k : l.pt ⟶ yoneda.obj T => k.app b' (l.pt.map v y)) l.condition))).1
              change (toP i).app b' _ = (toP i).app b' ((R i).space.map v _)
              calc (toP i).app b' _ = l.fst.app b' (l.pt.map v y) := h2
                _ = P.map v (l.fst.app b y) :=
                  congrArg (fun k : l.pt.obj b ⟶ P.obj b' => k y) (l.fst.naturality v)
                _ = P.map v ((toP i).app b _) := congrArg (P.map v) h1.symm
                _ = (toP i).app b' ((R i).space.map v _) :=
                  congrArg (fun k : (R i).space.obj b ⟶ P.obj b' => k _) ((toP i).naturality v).symm
            · have h1 := (Classical.choose_spec ((hpb_b b).2 (l.fst.app b y) (l.snd.app b y)
                (congrArg (fun k : l.pt ⟶ yoneda.obj T => k.app b y) l.condition))).2
              have h2 := (Classical.choose_spec ((hpb_b b').2 (l.fst.app b' (l.pt.map v y))
                (l.snd.app b' (l.pt.map v y))
                (congrArg (fun k : l.pt ⟶ yoneda.obj T => k.app b' (l.pt.map v y)) l.condition))).2
              change (R i).toBase.app b' _ = (R i).toBase.app b' ((R i).space.map v _)
              calc (R i).toBase.app b' _ = l.snd.app b' (l.pt.map v y) := h2
                _ = (yoneda.obj (U i)).map v (l.snd.app b y) :=
                  congrArg (fun k : l.pt.obj b ⟶ (yoneda.obj (U i)).obj b' => k y) (l.snd.naturality v)
                _ = (yoneda.obj (U i)).map v ((R i).toBase.app b _) :=
                  congrArg ((yoneda.obj (U i)).map v) h1.symm
                _ = (R i).toBase.app b' ((R i).space.map v _) :=
                  congrArg (fun k : (R i).space.obj b ⟶ (yoneda.obj (U i)).obj b' => k _)
                    ((R i).toBase.naturality v).symm }
    · intro l
      ext b y
      exact (Classical.choose_spec ((hpb_b b).2 (l.fst.app b y) (l.snd.app b y)
        (congrArg (fun k : l.pt ⟶ yoneda.obj T => k.app b y) l.condition))).1
    · intro l
      ext b y
      exact (Classical.choose_spec ((hpb_b b).2 (l.fst.app b y) (l.snd.app b y)
        (congrArg (fun k : l.pt ⟶ yoneda.obj T => k.app b y) l.condition))).2
    · intro l m hm₁ hm₂
      ext b y
      apply (hpb_b b).1
      · calc (toP i).app b (m.app b y) = l.fst.app b y :=
            congrArg (fun k : l.pt ⟶ P => k.app b y) hm₁
          _ = _ := (Classical.choose_spec ((hpb_b b).2 (l.fst.app b y) (l.snd.app b y)
            (congrArg (fun k : l.pt ⟶ yoneda.obj T => k.app b y) l.condition))).1.symm
      · calc (R i).toBase.app b (m.app b y) = l.snd.app b y :=
            congrArg (fun k : l.pt ⟶ yoneda.obj (U i) => k.app b y) hm₂
          _ = _ := (Classical.choose_spec ((hpb_b b).2 (l.fst.app b y) (l.snd.app b y)
            (congrArg (fun k : l.pt ⟶ yoneda.obj T => k.app b y) l.condition))).2.symm
  -- Step 4: Build `V i := pullback (uAtlas i ⟶ U i) (aW i)` and `a i : h_{V i} ⟶ P`.
  have hAtlas : ∀ i : I, ∃ (U' : Scheme.{u}) (b' : yoneda.obj U' ⟶ (R i).space), EtaleAtlas b' :=
    fun i => (R i).isAlgebraicSpace.exists_etaleAtlas
  choose U' b' hb' using hAtlas
  let bToU (i : I) : U' i ⟶ U i := yoneda.preimage (b' i ≫ (R i).toBase)
  have hbToU : ∀ i, yoneda.map (bToU i) = b' i ≫ (R i).toBase := fun i => yoneda.map_preimage _
  let V : I → Scheme.{u} := fun i => pullback (bToU i) (aW i)
  let a : ∀ i : I, yoneda.obj (V i) ⟶ P := fun i =>
    yoneda.map (pullback.fst (bToU i) (aW i)) ≫ b' i ≫ toP i
  -- Factor `a i` as `h_{V i} ⟶ R_i ×_{h_{U i}} h_{W i} ⟶ P`, where the first is pullback of `b' i`
  -- (étale surjective) and the second is pullback of `aW i ≫ g i` (étale).
  have hRW_pb : ∀ i : I,
      IsPullback (pullback.fst (R i).toBase (yoneda.map (aW i)) ≫ toP i)
        (pullback.snd (R i).toBase (yoneda.map (aW i))) πT (yoneda.map (aW i ≫ g i)) := by
    intro i
    rw [Functor.map_comp]
    exact (IsPullback.of_hasPullback (R i).toBase (yoneda.map (aW i))).paste_horiz (hsq_R i)
  let bW (i : I) : yoneda.obj (V i) ⟶ pullback (R i).toBase (yoneda.map (aW i)) :=
    pullback.lift (yoneda.map (pullback.fst (bToU i) (aW i)) ≫ b' i)
      (yoneda.map (pullback.snd (bToU i) (aW i))) (by
        rw [Category.assoc, ← hbToU i, ← Functor.map_comp, ← Functor.map_comp, pullback.condition])
  have hbW_pb : ∀ i : I,
      IsPullback (yoneda.map (pullback.fst (bToU i) (aW i))) (bW i)
        (b' i) (pullback.fst (R i).toBase (yoneda.map (aW i))) := by
    intro i
    have h1 := (IsPullback.of_hasPullback (bToU i) (aW i)).map yoneda
    have h2 := IsPullback.of_hasPullback (R i).toBase (yoneda.map (aW i))
    exact (IsPullback.of_right (by simpa [bW, hbToU i] using h1.flip) (by simp [bW]) h2.flip).flip
  have ha_fac : ∀ i : I,
      a i = bW i ≫ (pullback.fst (R i).toBase (yoneda.map (aW i)) ≫ toP i) := by
    intro i
    simp [a, bW]
  have ha_et : ∀ i : I, MorphismProperty.presheaf @Etale (a i) := by
    intro i
    rw [ha_fac i]
    have hBC := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (@Etale.{u})
    have h1 : MorphismProperty.presheaf @Etale (bW i) :=
      hBC.of_isPullback (hbW_pb i) (hb' i).etale
    have : Etale (aW i ≫ g i) := haW_et i
    have h2 : MorphismProperty.presheaf @Etale
        (pullback.fst (R i).toBase (yoneda.map (aW i)) ≫ toP i) :=
      hBC.of_isPullback (hRW_pb i).flip
        (MorphismProperty.relative_map (P := @Etale.{u}) (F := yoneda) (haW_et i))
    let P : MorphismProperty Scheme.{u} := @Etale.{u}
    have : P.IsStableUnderComposition :=
      ⟨fun f g hf hg => by haveI : Etale f := hf; haveI : Etale g := hg; exact inferInstanceAs (Etale (f ≫ g))⟩
    exact (MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := P)).comp_mem
      _ _ h1 h2
  refine ⟨V, a, ha_et, ?_⟩
  -- Step 5: Joint surjectivity after every base change `γ : h_{T'} ⟶ P`.
  intro T' γ x
  let γT : T' ⟶ T := yoneda.preimage (γ ≫ πT)
  have hγT : yoneda.map γT = γ ≫ πT := yoneda.map_preimage _
  obtain ⟨i, w, hw⟩ := hjoint_W (γT x)
  obtain ⟨z, hz1, hz2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback w x hw
  let T'_W : Scheme.{u} := pullback (aW i ≫ g i) γT
  let toRW : yoneda.obj T'_W ⟶ pullback (R i).toBase (yoneda.map (aW i)) :=
    (hRW_pb i).lift (yoneda.map (pullback.snd (aW i ≫ g i) γT) ≫ γ)
      (yoneda.map (pullback.fst (aW i ≫ g i) γT)) (by
        rw [Category.assoc, ← hγT, ← Functor.map_comp, ← Functor.map_comp, pullback.condition])
  let toR : yoneda.obj T'_W ⟶ (R i).space :=
    toRW ≫ pullback.fst (R i).toBase (yoneda.map (aW i))
  obtain ⟨u, hu⟩ := ((hb' i).surjective_snd toR).surj z
  let Z : Scheme.{u} := (hb' i).relativelyRepresentable.pullback toR
  let zToU' : Z ⟶ U' i := (hb' i).relativelyRepresentable.fst' toR
  let zToTW : Z ⟶ T'_W := (hb' i).relativelyRepresentable.snd toR
  have hz_cond : zToU' ≫ bToU i = (zToTW ≫ pullback.fst (aW i ≫ g i) γT) ≫ aW i := by
    apply yoneda.map_injective
    have hw1 : yoneda.map zToU' ≫ b' i = yoneda.map zToTW ≫ toR :=
      ((hb' i).relativelyRepresentable.isPullback' toR).w
    have hw2 : toRW ≫ pullback.snd (R i).toBase (yoneda.map (aW i)) =
        yoneda.map (pullback.fst (aW i ≫ g i) γT) :=
      (hRW_pb i).lift_snd _ _ _
    calc yoneda.map (zToU' ≫ bToU i)
        = (yoneda.map zToU' ≫ b' i) ≫ (R i).toBase := by
          rw [Functor.map_comp, hbToU i, Category.assoc]
      _ = (yoneda.map zToTW ≫ toRW) ≫ pullback.fst (R i).toBase (yoneda.map (aW i)) ≫ (R i).toBase := by
          rw [hw1]; simp [toR, Category.assoc]
      _ = (yoneda.map zToTW ≫ toRW) ≫ pullback.snd (R i).toBase (yoneda.map (aW i)) ≫ yoneda.map (aW i) := by
          rw [pullback.condition]
      _ = (yoneda.map zToTW ≫ (toRW ≫ pullback.snd (R i).toBase (yoneda.map (aW i)))) ≫ yoneda.map (aW i) := by
          simp only [Category.assoc]
      _ = yoneda.map ((zToTW ≫ pullback.fst (aW i ≫ g i) γT) ≫ aW i) := by
          rw [hw2, Functor.map_comp, Functor.map_comp]
  let zToV : Z ⟶ V i := pullback.lift zToU' (zToTW ≫ pullback.fst (aW i ≫ g i) γT) hz_cond
  let zToPb : Z ⟶ (ha_et i).rep.pullback γ :=
    (ha_et i).rep.lift (yoneda.map zToV) (zToTW ≫ pullback.snd (aW i ≫ g i) γT) (by
      have hw1 : yoneda.map zToU' ≫ b' i = yoneda.map zToTW ≫ toR :=
        ((hb' i).relativelyRepresentable.isPullback' toR).w
      have hw3 : toRW ≫ pullback.fst (R i).toBase (yoneda.map (aW i)) ≫ toP i =
          yoneda.map (pullback.snd (aW i ≫ g i) γT) ≫ γ :=
        (hRW_pb i).lift_fst _ _ _
      calc yoneda.map zToV ≫ a i
          = yoneda.map (zToV ≫ pullback.fst (bToU i) (aW i)) ≫ b' i ≫ toP i := by
            simp only [a, Functor.map_comp, Category.assoc]
        _ = (yoneda.map zToU' ≫ b' i) ≫ toP i := by
            rw [pullback.lift_fst, Category.assoc]
        _ = yoneda.map zToTW ≫ toRW ≫ pullback.fst (R i).toBase (yoneda.map (aW i)) ≫ toP i := by
            rw [hw1]; simp only [toR, Category.assoc]
        _ = yoneda.map (zToTW ≫ pullback.snd (aW i ≫ g i) γT) ≫ γ := by
            rw [hw3, Functor.map_comp, Category.assoc])
  refine ⟨i, zToPb u, ?_⟩
  rw [← Scheme.Hom.comp_apply, (ha_et i).rep.lift_snd, Scheme.Hom.comp_apply, hu, hz2]

end HodgeAtoms.Stack
