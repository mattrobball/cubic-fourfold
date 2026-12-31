module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.actionLoop_isomPointwise
public import HodgeAtoms.Nodes.«def».stack_layer.separated_dm_isom_scheme_finite
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_rigidity_unramified
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.represented_labels
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.natural_label
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.geometric_power
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.atlas_dim_bounds
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.test_scheme_torsor
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.split_torus_connected_fibres
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.IdentitySubgroup

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open StacksBridge
universe u v w z r

/-- An arrow of a total category with groupoid fibres is invertible when its base is. -/
theorem groth_isIso_of_isIso_base {C : Type u} [Category.{v} C]
    {P : LocallyDiscrete C ⥤ᵖ Cat.{w, z}} [∀ c, IsGroupoid (P.obj c)]
    {x y : P.Grothendieck} (m : x ⟶ y) [IsIso m.base] : IsIso m := by
  let Z : P.Grothendieck := ⟨x.base, (P.map (inv m.base).toLoc).toFunctor.obj y.fiber⟩
  let g : y ⟶ Z := ⟨inv m.base, 𝟙 _⟩
  obtain ⟨v, ⟨hv, he⟩, -⟩ := groth_existsUnique_vertical (m ≫ g) (𝟙 x) rfl
    ((Category.comp_id _).trans (IsIso.hom_inv_id m.base))
  have hg : (g ≫ v).base = inv m.base := (congrArg (g.base ≫ ·) hv).trans (Category.comp_id _)
  have h₁ : m ≫ g ≫ v = 𝟙 _ := (Category.assoc _ _ _).symm.trans he
  refine ⟨g ≫ v, h₁, ?_⟩
  apply groth_cancel m
  · exact (congrArg (· ≫ m.base) hg).trans (IsIso.inv_hom_id m.base)
  · rw [← Category.assoc, h₁, Category.id_comp, Category.comp_id]

/-- Labels on the identity section commute with restriction. -/
theorem singleObjSectionLabel_natural {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r})
    {d d' : Cᵒᵖ} (f : d ⟶ d') (t : G.obj d) (t' : G.obj d') (h : G.map f t = t') :
    singleObjSectionLabel (P := G) d t ≫ G.singleObjSection.toFunctor.map f =
      G.singleObjSection.toFunctor.map f ≫ singleObjSectionLabel (P := G) d' t' := by
  have hs : G.singleObjFiber (G.singleObjSection.toFunctor.map f) = 1 :=
    (G.singleObjFiber_def _).trans (G.singleObjSection_map f)
  have hl (d : Cᵒᵖ) (t : G.obj d) :
      G.singleObjFiber (singleObjSectionLabel (P := G) d t) = t := G.singleObjFiber_def _
  refine Grothendieck.ext _ _ ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
  refine (Category.id_comp _).trans ?_
  refine (G.singleObjFiber_def _).symm.trans (Eq.trans ?_ (G.singleObjFiber_def _))
  rw [G.singleObjFiber_comp, G.singleObjFiber_comp, hs, hl, hl, map_one, mul_one, one_mul]
  exact h

/-- Labels carried to a family over the identity section commute with restriction. -/
theorem familyLabel_natural {C : Type u} [Category.{v} C] {D L : Type*} [Category* D] [Category* L]
    (G : Cᵒᵖ ⥤ GrpCat.{r}) (P : L ⥤ Grothendieck (deloopedPresheaf G))
    (J : D ⥤ Cᵒᵖ) (B : D ⥤ L) (hB : B ⋙ P = J ⋙ G.singleObjSection.toFunctor)
    {d d' : D} (f : d ⟶ d') (t : G.obj (J.obj d)) (t' : G.obj (J.obj d'))
    (h : G.map (J.map f) t = t') :
    (eqToHom (Functor.congr_obj hB d) ≫ singleObjSectionLabel (P := G) (J.obj d) t ≫
        eqToHom (Functor.congr_obj hB d).symm) ≫ P.map (B.map f) =
      P.map (B.map f) ≫ eqToHom (Functor.congr_obj hB d') ≫
        singleObjSectionLabel (P := G) (J.obj d') t' ≫ eqToHom (Functor.congr_obj hB d').symm := by
  have hf : P.map (B.map f) = eqToHom (Functor.congr_obj hB d) ≫
      G.singleObjSection.toFunctor.map (J.map f) ≫ eqToHom (Functor.congr_obj hB d').symm :=
    Functor.congr_hom hB f
  have hn := singleObjSectionLabel_natural G (J.map f) t t' h
  rw [hf]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom (Functor.congr_obj hB d) ≫ ·)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eqToHom (Functor.congr_obj hB d').symm) hn).trans (Category.assoc _ _ _)))

/-- A label carried along an equality of objects lies over the identity. -/
theorem eqToHom_label_base {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r}) {d : Cᵒᵖ}
    {a : Grothendieck (deloopedPresheaf G)} (h : a = G.singleObjSection.toFunctor.obj d)
    (t : G.obj d) :
    (eqToHom h ≫ singleObjSectionLabel (P := G) d t ≫ eqToHom h.symm).base = 𝟙 _ := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A label carried along an equality of objects is invertible. -/
theorem eqToHom_label_isIso {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r}) {d : Cᵒᵖ}
    {a : Grothendieck (deloopedPresheaf G)} (h : a = G.singleObjSection.toFunctor.obj d)
    (t : G.obj d) :
    IsIso (eqToHom h ≫ singleObjSectionLabel (P := G) d t ≫ eqToHom h.symm) := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact isIso_singleObjSectionLabel d t

/-- A label can be read off from the endomorphism it gives. -/
theorem eqToHom_label_injective {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r}) {d : Cᵒᵖ}
    {a : Grothendieck (deloopedPresheaf G)} (h : a = G.singleObjSection.toFunctor.obj d)
    {t t' : G.obj d}
    (e : eqToHom h ≫ singleObjSectionLabel (P := G) d t ≫ eqToHom h.symm =
      eqToHom h ≫ singleObjSectionLabel (P := G) d t' ≫ eqToHom h.symm) : t = t' := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id] at e
  exact (G.singleObjFiber_def _).symm.trans
    ((congrArg (fun m => G.singleObjFiber m) e).trans (G.singleObjFiber_def _))

/-- An endomorphism over the identity of an object over a value of the identity section lifts
the identity. -/
theorem isHomLift_id_of_base {C : Type u} [Category.{v} C] {L : Type*} [Category* L]
    (G : Cᵒᵖ ⥤ GrpCat.{r}) (P : L ⥤ Grothendieck (deloopedPresheaf G)) {d : Cᵒᵖ} {z : L}
    (h : P.obj z = G.singleObjSection.toFunctor.obj d) (m : z ⟶ z) (hm : (P.map m).base = 𝟙 _) :
    (P ⋙ Grothendieck.forget (deloopedPresheaf G)).IsHomLift (𝟙 d) m := by
  have conj : ∀ {a b : Cᵒᵖ} (h : a = b) (f : a ⟶ a), f = 𝟙 a →
      𝟙 b = eqToHom h.symm ≫ f ≫ eqToHom h := by
    rintro a _ rfl f rfl
    simp
  have hb : (P.obj z).base = d := congrArg (fun a => a.base) h
  exact IsHomLift.of_fac (P ⋙ Grothendieck.forget (deloopedPresheaf G)) _ _ hb hb
    (conj hb (P.map m).base hm)

/-- The automorphisms over each test object of a family of labelled objects of a separated
Deligne-Mumford stack are the points of a scheme finite and unramified over the label group. -/
theorem exists_labelled_aut_scheme {k : Type u} [Field k]
    {T : Grp (Over (Spec (.of k)))} (X : FppfSliceStack (Spec (.of k)))
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    {U : Scheme.{u}} (b : U ⟶ Spec (.of k)) (H : Grp (Over U))
    (e : ∀ W : Over U, (W ⟶ H.X) ≃* ((Over.map b).obj W ⟶ T.X))
    (he : ∀ {W V : Over U} (f : V ⟶ W) x, e V (f ≫ x) = (Over.map b).map f ≫ e W x)
    (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
    (hZ : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor) :
    ∃ (E : Over U) (p : E ⟶ H.X) (a : ∀ W : Over U, (W ⟶ E) → Aut (Z.obj (op W))),
      IsFinite p.left ∧ FormallyUnramified p.left ∧
      (∀ W, Function.Injective (a W)) ∧
      (∀ W t, (∃ x, a W x = t) ↔ t.asIso.hom.base.base = 𝟙 _) ∧
      (∀ {W V : Over U} (f : V ⟶ W) (x : W ⟶ E),
        (a W x).asIso.hom ≫ Z.map f.op = Z.map f.op ≫ (a V (f ≫ x)).asIso.hom) ∧
      ∀ W x, (a W x).asIso.hom.base = eqToHom (Functor.congr_obj hZ (op W)) ≫
        singleObjSectionLabel (P := yonedaGrp.obj T) (op ((Over.map b).obj W)) (e W (x ≫ p)) ≫
        eqToHom (Functor.congr_obj hZ (op W)).symm := by
  let P := Pseudofunctor.Grothendieck.forget A.action
  let G := yonedaGrp.obj T
  let label (D : Over U) (x : D ⟶ H.X) : (Z.obj (op D)).base ⟶ (Z.obj (op D)).base :=
    eqToHom (Functor.congr_obj hZ (op D)) ≫
      singleObjSectionLabel (P := G) (op ((Over.map b).obj D)) (e D x) ≫
      eqToHom (Functor.congr_obj hZ (op D)).symm
  obtain ⟨l, hl, -⟩ := exists_natural_label_of_action_family G P (Over.map b).op Z Z hZ hZ
  have hvert (D : Over U) (x : D ⟶ H.X) : (label D x).base = 𝟙 _ :=
    eqToHom_label_base G _ _
  have hiso (D : Over U) (x : D ⟶ H.X) : IsIso (label D x) := eqToHom_label_isIso G _ _
  have hnat {D D' : Over U} (f : D' ⟶ D) (x : D ⟶ H.X) :
      label D x ≫ (Z.map f.op).base = (Z.map f.op).base ≫ label D' (f ≫ x) :=
    familyLabel_natural G P (Over.map b).op Z hZ f.op (e D x) (e D' (f ≫ x)) (he f x).symm
  have hgr : ∀ c, IsGroupoid (A.action.obj c) :=
    fun c => action_fiber_isGroupoid A X.property.1 c.as
  obtain ⟨s, t, hst, φ, hφ⟩ := actionLoop_isomPointwise X A b H Z label hZ hvert hnat
  obtain ⟨J, q, hq, i, hi⟩ := exists_finite_isomScheme hX.1 hX.2.1 H.X.left s t
    (congrArg (fun f => ((f.app ⟨op H.X.left⟩).toFunctor.obj (mapObj (𝟙 H.X.left))).down.as) hst)
  have hu := EquivariantFixedComponentData.formallyUnramified_of_finite_isomPointwise
    (Z := StackOver.ofSlice X.val X.property.1 X.property.2) hX.1 H.X.left s t J q i hi
  let E : Over U := Over.mk (q ≫ H.X.hom)
  let p : E ⟶ H.X := Over.homMk q rfl
  let c (W : Over U) (x : W ⟶ E) (y : W ⟶ H.X) (h : x ≫ p = y) :
      {m : yoneda.obj W.left ⟶ isomPointwise s t // m ≫ isomPointwiseToBase s t = yoneda.map y.left} :=
    ⟨yoneda.map x.left ≫ i.hom, by
      subst h
      rw [Category.assoc, hi, ← yoneda.map_comp]
      rfl⟩
  let m (W : Over U) (x : W ⟶ E) (y : W ⟶ H.X) (h : x ≫ p = y) : Z.obj (op W) ⟶ Z.obj (op W) :=
    ((φ W y).symm (c W x y h)).val
  have hm (W : Over U) (x : W ⟶ E) (y : W ⟶ H.X) (h : x ≫ p = y) :
      (m W x y h).base = label W y := ((φ W y).symm (c W x y h)).property
  have hmi (W : Over U) (x : W ⟶ E) : IsIso (m W x (x ≫ p) rfl) := by
    have : IsIso (m W x (x ≫ p) rfl).base := by
      rw [hm W x (x ≫ p) rfl]
      exact hiso W _
    exact groth_isIso_of_isIso_base _
  let a (W : Over U) (x : W ⟶ E) : Aut (Z.obj (op W)) :=
    .of (@asIso _ _ _ _ (m W x (x ≫ p) rfl) (hmi W x))
  have ha (W : Over U) (x : W ⟶ E) : (a W x).asIso.hom = m W x (x ≫ p) rfl := rfl
  have hmc (W : Over U) (x : W ⟶ E) (y y' : W ⟶ H.X) (h : x ≫ p = y) (h' : x ≫ p = y') :
      m W x y h = m W x y' h' := by subst h; subst h'; rfl
  have hll (W : Over U) (y y' : W ⟶ H.X) (h : label W y = label W y') : y = y' :=
    (e W).injective (eqToHom_label_injective G (Functor.congr_obj hZ (op W)) h)
  refine ⟨E, p, a, hq, hu, ?_, ?_, ?_, fun W x => hm W x _ rfl⟩
  · intro W x y h
    have h₁ : m W x (x ≫ p) rfl = m W y (y ≫ p) rfl := congrArg (fun r => r.asIso.hom) h
    have h₂ : x ≫ p = y ≫ p := hll W _ _
      ((hm W x _ rfl).symm.trans ((congrArg (fun r => r.base) h₁).trans (hm W y _ rfl)))
    have h₃ : (φ W (y ≫ p)).symm (c W x _ h₂) = (φ W (y ≫ p)).symm (c W y _ rfl) :=
      Subtype.ext ((hmc W x _ _ h₂ rfl).trans h₁)
    have h₄ := congrArg Subtype.val ((φ W (y ≫ p)).symm.injective h₃)
    have h₅ : yoneda.map x.left = yoneda.map y.left := (cancel_mono i.hom).mp h₄
    exact Over.OverMorphism.ext (yoneda.map_injective h₅)
  · intro W r
    constructor
    · rintro ⟨x, rfl⟩
      exact (congrArg (fun s => s.base) (hm W x _ rfl)).trans (hvert W _)
    · intro h
      let t₀ := l (op W) r.asIso.hom
      have hr : r.asIso.hom.base = label W ((e W).symm t₀) := by
        refine ((hl (op W) r.asIso.hom t₀).mpr
          ⟨isHomLift_id_of_base G P (Functor.congr_obj hZ (op W)) _ h, rfl⟩).trans ?_
        exact (congrArg (fun t : G.obj (op ((Over.map b).obj W)) =>
          eqToHom (Functor.congr_obj hZ (op W)) ≫
            singleObjSectionLabel (P := G) (op ((Over.map b).obj W)) t ≫
            eqToHom (Functor.congr_obj hZ (op W)).symm) ((e W).apply_symm_apply t₀)).symm
      let y := (e W).symm t₀
      let w := φ W y ⟨r.asIso.hom, hr⟩
      let x₀ : W.left ⟶ J := yoneda.preimage (w.val ≫ i.inv)
      have hx₀ : yoneda.map x₀ ≫ i.hom = w.val := by
        rw [yoneda.map_preimage, Category.assoc, i.inv_hom_id, Category.comp_id]
      have hxq : x₀ ≫ q = y.left := by
        apply yoneda.map_injective
        rw [yoneda.map_comp, ← hi, ← Category.assoc, hx₀]
        exact w.property
      let x : W ⟶ E := Over.homMk x₀ (by
        change x₀ ≫ q ≫ H.X.hom = W.hom
        rw [← Category.assoc, hxq, Over.w])
      have hxy : x ≫ p = y := Over.OverMorphism.ext hxq
      refine ⟨x, Aut.ext (Iso.ext ?_)⟩
      refine (hmc W x _ y rfl hxy).trans ?_
      have hc : c W x y hxy = w := Subtype.ext hx₀
      change ((φ W y).symm (c W x y hxy)).val = _
      rw [hc]
      exact congrArg Subtype.val ((φ W y).symm_apply_apply _)
  · intro W V f x
    rw [ha, ha, hmc V (f ≫ x) _ (f ≫ x ≫ p) rfl (Category.assoc _ _ _)]
    refine (hφ f (x ≫ p) ((φ W _).symm (c W x _ rfl))
      ((φ V _).symm (c V (f ≫ x) _ (Category.assoc _ _ _)))).mp ?_
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ i.hom) (yoneda.map_comp f.left x.left).symm)
end HodgeAtoms.Stack
