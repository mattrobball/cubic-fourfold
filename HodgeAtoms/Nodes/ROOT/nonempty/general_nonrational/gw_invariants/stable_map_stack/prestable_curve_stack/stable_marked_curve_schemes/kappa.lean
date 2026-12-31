module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.scheme_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.curve_iso
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero
import HodgeAtoms.Nodes.def.stack_layer.pseudofunctor_shrink_homs
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.scheme_model_trivial
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family».api
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_to_full

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- Stability of the dual graph over a separably closed field is invariant under
isomorphism of pointed prestable families: both dual graphs are stable iff the constant
prestable map on the family is a stable fibre. -/
theorem dualGraph_isStable_of_pointedIso {K : Type u} [Field K] [IsSepClosed K] {r : ℕ}
    {P₁ P₂ : PointedPrestableFamily (Spec (.of K)) r} (e : P₁ ≅ P₂)
    (hP : P₁.dualGraph.IsStable) : P₂.dualGraph.IsStable := by
  rw [← PrestableMap.isStableFiber_const_iff (q := 𝟙 (Spec (.of K))) P₁
    (𝟙 (Spec (.of K))) (Category.id_comp _)] at hP
  rw [← PrestableMap.isStableFiber_const_iff (q := 𝟙 (Spec (.of K))) P₂
    (𝟙 (Spec (.of K))) (Category.id_comp _)]
  refine PrestableMap.IsStableFiber.of_iso
    (PrestableMap.isoMk
      (F := PrestableMap.const (q := 𝟙 (Spec (.of K))) P₁ (𝟙 (Spec (.of K)))
        (Category.id_comp _))
      (G := PrestableMap.const (q := 𝟙 (Spec (.of K))) P₂ (𝟙 (Spec (.of K)))
        (Category.id_comp _)) e ?_) hP
  simp [PrestableMap.const, e.hom.hom_comp_toBase]

/-- If the constant prestable map on a pointed family `Q` is stable, then the marked
algebraic-space family of `Q` is stable: a scheme model of a geometric fibre of the
algebraic-space family is isomorphic to the corresponding fibre of `Q`, whose dual graph
is stable by the constant-map criterion. -/
theorem ofPointed_isStable_of_isStableMap_const {S V : Scheme.{u}} {q : V ⟶ S} {r : ℕ}
    (Q : PointedPrestableFamily S r) (σ : S ⟶ V) (hσ : σ ≫ q = 𝟙 S)
    (hQ : (PrestableMap.const Q σ hσ).IsStableMap) :
    (MarkedCurveFamily.ofPointed Q).IsStable := by
  rw [MarkedCurveFamily.isStable_def]
  intro K _ _ sK F P eP ⟨heP_base, heP_mark⟩
  let eP_pull : MarkedCurveFamily.ofPointed P ≅ MarkedCurveFamily.ofPointed (Q.pullback sK) :=
    { hom := MarkedCurveFamily.homMk eP.hom heP_base heP_mark
      inv := MarkedCurveFamily.homMk eP.inv
        ((Iso.inv_comp_eq eP).2 heP_base.symm)
        (fun j => (Iso.comp_inv_eq eP).2 (heP_mark j).symm)
      hom_inv_id := MarkedCurveFamily.hom_ext eP.hom_inv_id
      inv_hom_id := MarkedCurveFamily.hom_ext eP.inv_hom_id } ≪≫
    (MarkedCurveFamily.ofPointedPullbackIso sK Q).symm
  let ψK : P.total ≅ (Q.pullback sK).total :=
    yoneda.preimageIso
      { hom := eP_pull.hom.1.left.hom
        inv := eP_pull.inv.1.left.hom
        hom_inv_id := by
          have h := congrArg (fun φ => φ.1.left.hom) eP_pull.hom_inv_id
          rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
          exact h
        inv_hom_id := by
          have h := congrArg (fun φ => φ.1.left.hom) eP_pull.inv_hom_id
          rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
          exact h }
  have hψK_hom : yoneda.map ψK.hom = eP_pull.hom.1.left.hom := yoneda.map_preimage _
  have hψK_base : ψK.hom ≫ (Q.pullback sK).toBase = P.toBase := by
    apply Functor.map_injective yoneda
    rw [Functor.map_comp, hψK_hom]
    have h := congrArg InducedCategory.Hom.hom (Over.w eP_pull.hom.1)
    exact h
  have hψK_mark : ∀ j, P.marking j ≫ ψK.hom = (Q.pullback sK).marking j := fun j => by
    apply Functor.map_injective yoneda
    rw [Functor.map_comp, hψK_hom]
    have h := congrArg InducedCategory.Hom.hom (eP_pull.hom.2 j)
    exact h
  let φK : P ≅ Q.pullback sK :=
    { hom := ⟨ψK.hom, hψK_base, hψK_mark⟩
      inv := ⟨ψK.inv, by rw [← hψK_base, ← Category.assoc, ψK.inv_hom_id, Category.id_comp],
        fun j => by rw [← hψK_mark j, Category.assoc, ψK.hom_inv_id, Category.comp_id]⟩
      hom_inv_id := PointedPrestableFamily.hom_ext ψK.hom_inv_id
      inv_hom_id := PointedPrestableFamily.hom_ext ψK.inv_hom_id }
  have hQ_pull : PrestableMap.IsStableMap (q := 𝟙 (Spec (.of K)))
      ⟨Q.pullback sK, (Q.pullback sK).toBase, Category.comp_id _⟩ := by
    have h1 : (PrestableMap.const (q := 𝟙 (Spec (.of K))) (Q.pullback sK)
        (𝟙 (Spec (.of K))) (Category.id_comp _)).IsStableMap := by
      rw [PrestableMap.isStableMap_const_iff (q := 𝟙 (Spec (.of K)))
        (P := Q.pullback sK) (σ := 𝟙 (Spec (.of K))) (hσ := Category.id_comp _)]
      intro Ω _ _ x
      haveI : IsSepClosed Ω := inferInstance
      exact dualGraph_isStable_of_pointedIso
        (PointedPrestableFamily.pullbackCompIso Q sK x).symm
        ((PrestableMap.isStableMap_const_iff (q := q) (P := Q) (σ := σ) hσ).mp hQ Ω
          (x ≫ sK))
    exact PrestableMap.IsStableMap.of_iso
      (PrestableMap.isoMk
        (F := PrestableMap.const (q := 𝟙 (Spec (.of K))) (Q.pullback sK)
          (𝟙 (Spec (.of K))) (Category.id_comp _))
        (G := ⟨Q.pullback sK, (Q.pullback sK).toBase, Category.comp_id _⟩)
        (Iso.refl (Q.pullback sK)) (by
          simp only [PrestableMap.const_map, Iso.refl_hom,
            PointedPrestableFamily.id_hom, Category.comp_id]
          exact Category.id_comp _)) h1
  exact PrestableMap.IsStableMap.of_iso
    (PrestableMap.isoMk
      (F := ⟨Q.pullback sK, (Q.pullback sK).toBase, Category.comp_id _⟩)
      (G := ⟨P, P.toBase, Category.comp_id _⟩) φK.symm
      (by simpa [Iso.symm_hom] using φK.inv.hom_comp_toBase)) hQ_pull

/-- The constant prestable map on the source curve of a stable marked map to the base
itself, through the canonical section of the pullback target, is stable: postcomposing
with the isomorphism `pullback.snd (𝟙 B) T.hom` identifies both it and the given stable
map with the same prestable map to the identity of the test scheme. -/
theorem isStableMap_const_curve_of_slice {B : Scheme.{u}} {r : ℕ} {T : Over B}
    (x : (stableMapSlicePseudofunctor (𝟙 B) r).obj ⟨op T⟩) :
    (PrestableMap.const (q := pullback.snd (𝟙 B) T.hom)
      x.obj.of.obj.curve
      (pullback.lift T.hom (𝟙 T.left) (by simp)) (by simp)).IsStableMap := by
  have hx : x.obj.of.obj.IsStableMap := (stableMapObjectProperty_prop_iff).mp x.property
  let σ : T.left ⟶ pullback (𝟙 B) T.hom := pullback.lift T.hom (𝟙 T.left) (by simp)
  have hσ : σ ≫ pullback.snd (𝟙 B) T.hom = 𝟙 T.left := pullback.lift_snd _ _ _
  have hmap : x.obj.of.obj.map = x.obj.of.obj.curve.toBase ≫ σ := by
    rw [← cancel_mono (pullback.snd (𝟙 B) T.hom)]
    rw [x.obj.of.obj.w, Category.assoc, hσ, Category.comp_id]
  have hrefl : (Iso.refl x.obj.of.obj.curve).hom.hom = 𝟙 x.obj.of.obj.curve.total := by
    simp only [Iso.refl_hom, PointedPrestableFamily.id_hom]
  refine PrestableMap.IsStableMap.of_iso ?_ hx
  refine PrestableMap.isoMk (F := x.obj.of.obj)
    (G := PrestableMap.const (q := pullback.snd (𝟙 B) T.hom) x.obj.of.obj.curve
      (pullback.lift T.hom (𝟙 T.left) (by simp)) (by simp))
    (Iso.refl x.obj.of.obj.curve) ?_
  rw [hrefl]
  calc 𝟙 x.obj.of.obj.curve.total ≫
        (PrestableMap.const (q := pullback.snd (𝟙 B) T.hom) x.obj.of.obj.curve
          (pullback.lift T.hom (𝟙 T.left) (by simp)) (by simp)).map
      = 𝟙 x.obj.of.obj.curve.total ≫ (x.obj.of.obj.curve.toBase ≫ σ) := by
        rw [PrestableMap.const_map]
    _ = x.obj.of.obj.curve.toBase ≫ σ := Category.id_comp _
    _ = x.obj.of.obj.map := hmap.symm

/-- The scheme-to-space comparison: stable scheme families (stable maps to the base itself)
map to stable algebraic-space families by sending a family to the functor of points of its
curve. This is an equivalence on every fibre, and the identification of the image with the
functor of points of the curve is the identity on the total curve, hence preserves the
structure map and markings, is unique with those properties, and is compatible with
isomorphisms and pullbacks. -/
theorem exists_kappa {B : Scheme.{u}} {r : ℕ} (M : Over B)
    (U : universalStableMarkedCurve M r) :
    let A := prestableCurveStack r B
    let P : A.ObjectProperty := ⟨fun T x =>
      let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
      ((ShrinkHoms.inverse D).obj x).obj.of.IsStable⟩
    ∀ hP : P.IsClosedUnderMapObj,
      letI := hP
      let Q := stableMapObjectProperty (𝟙 B) r
      letI := stableMapObjectProperty_isClosed (𝟙 B) r
      ∃ κ : Pseudofunctor.StrongTrans (stableMapSlicePseudofunctor (𝟙 B) r) P.fullsubcategory,
        (∀ T, (κ.app T).toFunctor.IsEquivalence) ∧
        let image := fun (T : LocallyDiscrete (Over B)ᵒᵖ) (x : Q.Obj T) =>
          let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
          ((ShrinkHoms.inverse D).obj ((κ.app T).toFunctor.obj x).obj).obj.of
        ∃ e : ∀ T (x : Q.Obj T),
            yoneda.obj x.obj.of.obj.curve.total ≅ (image T x).space.left.obj,
          (∀ T (x : Q.Obj T),
            (e T x).hom ≫ (image T x).space.hom.hom =
                yoneda.map x.obj.of.obj.curve.toBase ∧
              ∀ i, yoneda.map (x.obj.of.obj.curve.marking i) ≫ (e T x).hom =
                ((image T x).marking i).hom ∧
              ∀ (e' : yoneda.obj x.obj.of.obj.curve.total ≅ (image T x).space.left.obj),
                e'.hom ≫ (image T x).space.hom.hom =
                    yoneda.map x.obj.of.obj.curve.toBase →
                  (∀ i, yoneda.map (x.obj.of.obj.curve.marking i) ≫ e'.hom =
                    ((image T x).marking i).hom) →
                  e' = e T x) ∧
          (∀ T (x y : Q.Obj T) (f : x ⟶ y),
            let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
            let g := (ShrinkHoms.inverse D).map ((κ.app T).toFunctor.map f).hom
            yoneda.map f.hom.iso.hom.hom.curve.hom ≫ (e T y).hom =
              (e T x).hom ≫ g.hom.iso.hom.1.left.hom) ∧
          ∀ (T U : LocallyDiscrete (Over B)ᵒᵖ) (a : T ⟶ U) (x : Q.Obj T),
            let D := (markedCurveFamilies r).obj ⟨op U.as.unop.left⟩
            let g := (ShrinkHoms.inverse D).map
              ((κ.naturality a).hom.toNatTrans.app x).hom
            yoneda.map (pullback.fst x.obj.of.obj.curve.toBase a.as.unop.left) ≫
                (e T x).hom =
              (e U ((Q.map a).obj x)).hom ≫ g.hom.iso.hom.1.left.hom ≫
                pullback.fst (image T x).space.hom.hom
                  (yoneda.map a.as.unop.left) := by
  dsimp only
  intro hP
  let P : (prestableCurveStack r B).ObjectProperty := ⟨fun T x =>
    let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
    ((ShrinkHoms.inverse D).obj x).obj.of.IsStable⟩
  haveI : P.IsClosedUnderMapObj := hP
  let Q := stableMapObjectProperty (𝟙 B) r
  haveI : Q.IsClosedUnderMapObj := stableMapObjectProperty_isClosed (𝟙 B) r
  let Dgen : ∀ T : LocallyDiscrete (Over B)ᵒᵖ,
      ObjectProperty (Core (MarkedCurveFamily T.as.unop.left r)) :=
    fun T X => X.of.GenusZero
  let GZ : ∀ T : LocallyDiscrete (Over B)ᵒᵖ,
      ObjectProperty (PrestableMap (pullback.snd (𝟙 B) T.as.unop.hom) r) :=
    fun T F => Stack.GenusZero F.curve.toBase
  let Γ : ∀ T : LocallyDiscrete (Over B)ᵒᵖ,
      Q.Obj T ⥤
        MarkedCurveFamily T.as.unop.left r :=
    fun T =>
      (Q.prop T).ι ⋙ Core.inclusion (GZ T).FullSubcategory ⋙ (GZ T).ι ⋙
        PrestableMap.toCurve ⋙ MarkedCurveFamily.ofPointedFunctor T.as.unop.left r
  let isoOfHom : ∀ T : LocallyDiscrete (Over B)ᵒᵖ,
      ∀ {x y : Q.Obj T}, (x ⟶ y) → (x ≅ y) :=
    fun T {x y} f => (Q.prop T).isoMk (Core.isoMk f.hom.iso)
  have isoOfHom_hom : ∀ T : LocallyDiscrete (Over B)ᵒᵖ,
      ∀ {x y : Q.Obj T} (f : x ⟶ y),
      (isoOfHom T f).hom = f := by
    intro T x y f
    apply ObjectProperty.hom_ext (Q.prop T)
    apply Core.hom_ext
    rfl
  let Γcore : ∀ T : LocallyDiscrete (Over B)ᵒᵖ,
      Q.Obj T ⥤
        Core (MarkedCurveFamily T.as.unop.left r) :=
    fun T =>
      { obj := fun x => Core.mk ((Γ T).obj x)
        map := fun {x y} f => CoreHom.mk ((Γ T).mapIso (isoOfHom T f))
        map_id := fun x => by
          apply Core.hom_ext
          change ((Γ T).mapIso (isoOfHom T (𝟙 x))).hom = 𝟙 ((Γ T).obj x)
          rw [Functor.mapIso_hom, isoOfHom_hom, (Γ T).map_id]
        map_comp := fun {x y z} f g => by
          apply Core.hom_ext
          change ((Γ T).mapIso (isoOfHom T (f ≫ g))).hom =
            ((Γ T).mapIso (isoOfHom T f) ≪≫ (Γ T).mapIso (isoOfHom T g)).hom
          rw [Iso.trans_hom]
          simp only [Functor.mapIso_hom]
          rw [isoOfHom_hom, isoOfHom_hom, isoOfHom_hom]
          exact (Γ T).map_comp f g }
  let Δ : ∀ T : LocallyDiscrete (Over B)ᵒᵖ,
      Q.Obj T ⥤
        (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩ :=
    fun T =>
      ObjectProperty.lift (Dgen T) (Γcore T)
        (fun x => MarkedCurveFamily.ofPointed_genusZero x.obj.of.property)
  have hstab : ∀ (T : LocallyDiscrete (Over B)ᵒᵖ)
      (x : Q.Obj T),
      (MarkedCurveFamily.ofPointed x.obj.of.obj.curve).IsStable := fun T x =>
    ofPointed_isStable_of_isStableMap_const (q := pullback.snd (𝟙 B) T.as.unop.hom)
      x.obj.of.obj.curve
      (pullback.lift T.as.unop.hom (𝟙 T.as.unop.left) (by simp)) (by simp)
      (isStableMap_const_curve_of_slice (T := T.as.unop) x)
  let appFun : ∀ T : LocallyDiscrete (Over B)ᵒᵖ,
      Q.Obj T ⥤ P.Obj T :=
    fun T =>
      ObjectProperty.lift (P.prop T)
        (Δ T ⋙ ShrinkHoms.functor.{u, u + 1, u + 1}
          ((markedCurveFamilies r).obj ⟨op T.as.unop.left⟩))
        (fun x => hstab T x)
  let α' : Q.fullsubcategory.StrongTrans (prestableCurveStack r B) :=
    Pseudofunctor.StrongTrans.toShrinkHoms (J := (Over.forget B).op.toPseudofunctor)
      (F := Q.fullsubcategory) (G := markedCurveFamilies r) (forgetfulMorphismOn Q)
  have hstabNew : ∀ (T : LocallyDiscrete (Over B)ᵒᵖ) (x : Q.Obj T),
      P.prop T ((α'.app T).toFunctor.obj x) := by
    intro T x
    change P.prop T ((ShrinkHoms.functor.{u, u + 1, u + 1}
      ((markedCurveFamilies r).obj ⟨op T.as.unop.left⟩)).obj ((Δ T).obj x))
    exact hstab T x
  let κ : Pseudofunctor.StrongTrans (stableMapSlicePseudofunctor (𝟙 B) r) P.fullsubcategory :=
    HodgeAtoms.Stack.strongTransLiftToFull (α := α') (R := P) hstabNew
  have image_ofPointed : ∀ (T : LocallyDiscrete (Over B)ᵒᵖ) (x : Q.Obj T),
      ((ShrinkHoms.inverse ((markedCurveFamilies r).obj ⟨op T.as.unop.left⟩)).obj
          ((κ.app T).toFunctor.obj x).obj).obj.of =
        MarkedCurveFamily.ofPointed x.obj.of.obj.curve := by
    intro T x
    rfl
  let e : ∀ (T : LocallyDiscrete (Over B)ᵒᵖ) (x : Q.Obj T),
      yoneda.obj x.obj.of.obj.curve.total ≅
        ((((ShrinkHoms.inverse ((markedCurveFamilies r).obj ⟨op T.as.unop.left⟩)).obj
          ((κ.app T).toFunctor.obj x).obj).obj.of)).space.left.obj := by
    intro T x
    change yoneda.obj x.obj.of.obj.curve.total ≅
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
        x.obj.of.obj.curve.total).obj
    exact Iso.refl _
  have hE : ∀ (T : LocallyDiscrete (Over B)ᵒᵖ) (x : Q.Obj T),
      (e T x).hom = 𝟙 (yoneda.obj x.obj.of.obj.curve.total) := by
    intro T x
    dsimp only [e]
    change (Iso.refl (yoneda.obj x.obj.of.obj.curve.total)).hom =
      𝟙 (yoneda.obj x.obj.of.obj.curve.total)
    rfl
  refine ⟨κ, ?_, e, ?_, ?_, ?_⟩
  · intro T
    change (appFun T).IsEquivalence
    haveI : (appFun T).Faithful := ⟨fun {x y} f g h => by
      let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
      have h2 : (ShrinkHoms.functor.{u, u + 1, u + 1} D).map ((Δ T).map f) =
          (ShrinkHoms.functor.{u, u + 1, u + 1} D).map ((Δ T).map g) := by
        have hh := congrArg (fun φ : (appFun T).obj x ⟶ (appFun T).obj y => φ.hom) h
        dsimp only [appFun] at hh
        change ((Δ T ⋙ ShrinkHoms.functor.{u, u + 1, u + 1} D).map f) =
          ((Δ T ⋙ ShrinkHoms.functor.{u, u + 1, u + 1} D).map g) at hh
        simpa only [Functor.comp_map] using hh
      have h3 : (Δ T).map f = (Δ T).map g :=
        (ShrinkHoms.functor.{u, u + 1, u + 1} D).map_injective h2
      have h4 : (Γcore T).map f = (Γcore T).map g := by
        have hh := congrArg (fun φ : (Δ T).obj x ⟶ (Δ T).obj y => φ.hom) h3
        dsimp only [Δ] at hh
        change ((Γcore T).map f) = ((Γcore T).map g) at hh
        exact hh
      have h5 : (Γ T).map f = (Γ T).map g := by
        have hh := congrArg (fun φ : (Γcore T).obj x ⟶ (Γcore T).obj y => φ.iso.hom) h4
        simpa [Γcore, Functor.mapIso_hom, isoOfHom_hom] using hh
      have h6 : yoneda.map (((PrestableMap.toCurve).map
            ((GZ T).ι.map ((Core.inclusion (GZ T).FullSubcategory).map
              ((Q.prop T).ι.map f)))).hom) =
          yoneda.map (((PrestableMap.toCurve).map
            ((GZ T).ι.map ((Core.inclusion (GZ T).FullSubcategory).map
              ((Q.prop T).ι.map g)))).hom) := by
        have hh := congrArg (fun ψ => ψ.1.left.hom) h5
        dsimp only [Γ] at hh
        simp only [Functor.comp_map, Core.inclusion_map, PrestableMap.toCurve_map,
          MarkedCurveFamily.ofPointedFunctor, ObjectProperty.ι_map] at hh
        exact hh
      apply ObjectProperty.hom_ext (Q.prop T)
      apply Core.hom_ext
      apply ObjectProperty.hom_ext (GZ T)
      apply PrestableMap.hom_ext
      apply PointedPrestableFamily.hom_ext
      apply Functor.map_injective yoneda
      exact h6⟩
    haveI : (appFun T).EssSurj := ⟨fun y => by
      let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
      let z := (ShrinkHoms.inverse D).obj y.obj
      obtain ⟨x, ⟨iso⟩⟩ :=
        exists_schemeModel_of_stable U (T := T.as.unop) z.obj.of z.property y.property
      let isoCore : (Core.mk (MarkedCurveFamily.ofPointed x.obj.of.obj.curve) :
          Core (MarkedCurveFamily T.as.unop.left r)) ≅ z.obj := Core.isoMk iso
      let isoD : (Δ T).obj x ≅ z := ObjectProperty.isoMk (Dgen T) isoCore
      refine ⟨x, ⟨ObjectProperty.isoMk (P.prop T) ?_⟩⟩
      exact (ShrinkHoms.functor.{u, u + 1, u + 1} D).mapIso isoD⟩
    haveI : (appFun T).Full := ⟨fun {x y} g => by
      let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
      let ψ := ((ShrinkHoms.inverse D).map g.hom).hom.iso
      let φhom : x.obj.of.obj.curve.total ⟶ y.obj.of.obj.curve.total :=
        yonedaEquiv ψ.hom.1.left.hom
      let φinv : y.obj.of.obj.curve.total ⟶ x.obj.of.obj.curve.total :=
        yonedaEquiv ψ.inv.1.left.hom
      have hφhom : yoneda.map φhom = ψ.hom.1.left.hom := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_yoneda_map]
        rfl
      have hφinv : yoneda.map φinv = ψ.inv.1.left.hom := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_yoneda_map]
        rfl
      let eC : x.obj.of.obj.curve ≅ y.obj.of.obj.curve :=
        PointedPrestableFamily.isoMk ⟨φhom, φinv, by
          apply Functor.map_injective yoneda
          rw [Functor.map_comp, CategoryTheory.Functor.map_id yoneda, hφhom, hφinv]
          have h' : ψ.hom.1.left.hom ≫ ψ.inv.1.left.hom =
              𝟙 ((ShrinkHoms.inverse D).obj ((appFun T).obj x).obj).obj.of.space.left.obj := by
            have h := congrArg (fun t => t.1.left.hom) ψ.hom_inv_id
            simpa only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using h
          exact h', by
          apply Functor.map_injective yoneda
          rw [Functor.map_comp, CategoryTheory.Functor.map_id yoneda, hφhom, hφinv]
          have h' : ψ.inv.1.left.hom ≫ ψ.hom.1.left.hom =
              𝟙 ((ShrinkHoms.inverse D).obj ((appFun T).obj y).obj).obj.of.space.left.obj := by
            have h := congrArg (fun t => t.1.left.hom) ψ.inv_hom_id
            simpa only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using h
          exact h'⟩ (by
          apply Functor.map_injective yoneda
          rw [Functor.map_comp, hφhom]
          have h := congrArg InducedCategory.Hom.hom (Over.w ψ.hom.1)
          exact h) (fun j => by
          apply Functor.map_injective yoneda
          rw [Functor.map_comp, hφhom]
          have h := congrArg InducedCategory.Hom.hom (ψ.hom.2 j)
          exact h)
      let φslice : x ≅ y :=
        ObjectProperty.isoMk (Q.prop T) (Core.isoMk (ObjectProperty.isoMk _ (prestableMap_isoMk_of_mono eC)))
      refine ⟨φslice.hom, ?_⟩
      apply ObjectProperty.hom_ext (P.prop T)
      apply (ShrinkHoms.inverse D).map_injective
      apply ObjectProperty.hom_ext (Dgen T)
      apply Core.hom_ext
      apply MarkedCurveFamily.hom_ext
      have h_app_map : ∀ {a b : Q.Obj T} (f : a ⟶ b),
          (ShrinkHoms.inverse D).map ((appFun T).map f).hom = (Δ T).map f := by
        intro a b f
        change (ShrinkHoms.inverse D).map
          ((ShrinkHoms.functor.{u, u + 1, u + 1} D).map ((Δ T).map f)) = (Δ T).map f
        exact shrinkHoms_inverse_map_functor_map _
      rw [h_app_map]
      rw [← hφhom]
      change yoneda.map (prestableMap_isoMk_of_mono eC).hom.curve.hom = yoneda.map φhom
      rw [prestableMap_isoMk_of_mono_hom_curve]
      rw [PointedPrestableFamily.isoMk_hom_hom]⟩
    exact {}
  · intro T x
    refine ⟨?_, ?_⟩
    · dsimp only [e]
      change 𝟙 (yoneda.obj x.obj.of.obj.curve.total) ≫
          yoneda.map x.obj.of.obj.curve.toBase = yoneda.map x.obj.of.obj.curve.toBase
      exact Category.id_comp _
    · intro i
      refine ⟨?_, ?_⟩
      · dsimp only [e]
        change yoneda.map (x.obj.of.obj.curve.marking i) ≫
            𝟙 (yoneda.obj x.obj.of.obj.curve.total) =
          yoneda.map (x.obj.of.obj.curve.marking i)
        exact Category.comp_id _
      · intro e' hbase hmark
        dsimp only [e]
        let φiso : x.obj.of.obj.curve.total ≅ x.obj.of.obj.curve.total :=
          yoneda.preimageIso e'
        have hφ : yoneda.map φiso.hom = e'.hom := yoneda.map_preimage _
        let eC : x.obj.of.obj.curve ≅ x.obj.of.obj.curve :=
          PointedPrestableFamily.isoMk φiso (by
            apply Functor.map_injective yoneda
            rw [Functor.map_comp, hφ]
            exact hbase) (fun i => by
            apply Functor.map_injective yoneda
            rw [Functor.map_comp, hφ]
            exact hmark i)
        have h1 := pointedIso_eq_refl_of_classified U x eC
        have h2 : eC.hom.hom = 𝟙 _ := by
          rw [h1]
          rfl
        rw [PointedPrestableFamily.isoMk_hom_hom] at h2
        apply Iso.ext
        show e'.hom = 𝟙 _
        rw [← hφ]
        calc yoneda.map φiso.hom = yoneda.map (𝟙 _) := congrArg yoneda.map h2
          _ = 𝟙 _ := yoneda.map_id _
  · intro T x y f
    let D := (markedCurveFamilies r).obj ⟨op T.as.unop.left⟩
    have hκmap : (ShrinkHoms.inverse D).map ((κ.app T).toFunctor.map f).hom =
        (Δ T).map f := by
      change (ShrinkHoms.inverse D).map
        ((ShrinkHoms.functor.{u, u + 1, u + 1} D).map ((Δ T).map f)) = (Δ T).map f
      exact shrinkHoms_inverse_map_functor_map _
    rw [hE T y, hE T x, hκmap]
    refine (Category.comp_id (yoneda.map f.hom.iso.hom.hom.curve.hom)).trans ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    change yoneda.map f.hom.iso.hom.hom.curve.hom =
      yoneda.map f.hom.iso.hom.hom.curve.hom
    rfl
  · intro T U a x
    rw [hE T x, hE U ((Q.map a).obj x)]
    refine (Category.comp_id (yoneda.map
      (pullback.fst x.obj.of.obj.curve.toBase a.as.unop.left))).trans ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    let D := (markedCurveFamilies r).obj ⟨op U.as.unop.left⟩
    have hnat : (ShrinkHoms.inverse D).map
        (((κ.naturality a).hom.toNatTrans.app x).hom) =
        ((forgetfulMorphismOn Q).naturality a).hom.toNatTrans.app
          (ULiftHom.objUp.{u + 1, u + 1} x) := by
      have hcomp : ((κ.naturality a).hom.toNatTrans.app x).hom =
          (α'.naturality a).hom.toNatTrans.app x := by
        dsimp only [κ, HodgeAtoms.Stack.strongTransLiftToFull]
        rfl
      rw [hcomp]
      exact CategoryTheory.Pseudofunctor.StrongTrans.toShrinkHoms_naturality_inverse_app (J := (Over.forget B).op.toPseudofunctor)
        (F := Q.fullsubcategory) (G := markedCurveFamilies r) (forgetfulMorphismOn Q) a x
    rw [hnat]
    dsimp only [forgetfulMorphismOn, forgetfulMorphismApp, NatIso.ofComponents]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    dsimp only [ObjectProperty.isoMk, ObjectProperty.homMk, Functor.mapIso]
    change yoneda.map (pullback.fst x.obj.of.obj.curve.toBase a.as.unop.left) =
      (PreservesPullback.iso yoneda x.obj.of.obj.curve.toBase a.as.unop.left).hom ≫
        pullback.fst (yoneda.map x.obj.of.obj.curve.toBase) (yoneda.map a.as.unop.left)
    rw [PreservesPullback.iso_hom_fst]

end HodgeAtoms.Stack
