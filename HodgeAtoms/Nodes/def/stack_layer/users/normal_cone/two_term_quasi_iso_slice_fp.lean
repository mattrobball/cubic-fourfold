module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_object
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Algebra.Category.Grp.Limits

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

/-!
# The fiber product preimage of a quotient object along a chain map

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` of sheaves of abelian groups
on a site `(D, K)` and an object `y = (P', f')` of `[B'/A']`, the preimage object of `[B/A]` is
built from the fiber product `P = {(p', b) ∈ P' × B | f'(p') = φ₁(b)}`: it is an `A`-torsor under
the action `a • (p', b) = (φ₀(a) • p', d(a) + b)`, with the map to `B` given by the second
projection. The pushforward of `(P, b)` along `φ` is isomorphic to `(P', f')` via
`[(p', b), ν] ↦ ν • p'`.

The sheaf condition of the fiber product is proved here. Its local nonemptiness and the simple
transitivity of the action are supplied as hypotheses; they are proved for the slice sites in
`two_term_quasi_iso_slice_fp_steps.lean`.
-/

variable {D : Type*} [Category D] {K : GrothendieckTopology D}
  {XA XB XA' XB' : Sheaf K AddCommGrpCat.{w}}
  {ed : XA ⟶ XB} {ed' : XA' ⟶ XB'}

/-- The action on sections of the fiber product presheaf: a pair `(p', b)` with `f'(p') = φ₁(b)`
is sent to its restriction along `f`. -/
noncomputable def twoTermEssSurjFpMap (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB')
    (y : QuotientObject K XA' XB' ed') {W V : Dᵒᵖ} (f : W ⟶ V)
    (q : { q : y.torsor.sheaf.obj.obj W × XB.obj.obj W //
           y.toB W.unop q.1 = eφ₁.hom.app W q.2 }) :
    { q : y.torsor.sheaf.obj.obj V × XB.obj.obj V //
      y.toB V.unop q.1 = eφ₁.hom.app V q.2 } :=
  ⟨(y.torsor.sheaf.obj.map f q.1.1, XB.obj.map f q.1.2), by
    show y.toB V.unop (y.torsor.sheaf.obj.map f q.1.1) =
      eφ₁.hom.app V (XB.obj.map f q.1.2)
    have hn : XB'.obj.map f (y.toB W.unop q.1.1) =
        y.toB V.unop (y.torsor.sheaf.obj.map f q.1.1) :=
      y.toB_natural f.unop q.1.1
    have hnat : eφ₁.hom.app V (XB.obj.map f q.1.2) =
        XB'.obj.map f (eφ₁.hom.app W q.1.2) :=
      ConcreteCategory.congr_hom (eφ₁.hom.naturality f) q.1.2
    rw [← hn, hnat]
    exact congrArg (XB'.obj.map f) q.2⟩

/-- The restriction map of the fiber product presheaf along `f`, as a morphism of types
between the section sets. -/
noncomputable def twoTermEssSurjFpMapHom (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB')
    (y : QuotientObject K XA' XB' ed') {W V : Dᵒᵖ} (f : W ⟶ V) :
    ({ q : y.torsor.sheaf.obj.obj W × XB.obj.obj W //
        y.toB W.unop q.1 = eφ₁.hom.app W q.2 } ⟶
      { q : y.torsor.sheaf.obj.obj V × XB.obj.obj V //
        y.toB V.unop q.1 = eφ₁.hom.app V q.2 }) :=
  TypeCat.ofHom (twoTermEssSurjFpMap eφ₀ eφ₁ y f)

theorem twoTermEssSurjFpMapHom_id (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB')
    (y : QuotientObject K XA' XB' ed') (W : Dᵒᵖ) :
    twoTermEssSurjFpMapHom eφ₀ eφ₁ y (𝟙 W) =
      𝟙 { q : y.torsor.sheaf.obj.obj W × XB.obj.obj W //
          y.toB W.unop q.1 = eφ₁.hom.app W q.2 } := by
  refine ConcreteCategory.ext_apply fun q => ?_
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact ConcreteCategory.congr_hom (y.torsor.sheaf.obj.map_id W) q.1.1
  · exact ConcreteCategory.congr_hom (XB.obj.map_id W) q.1.2

theorem twoTermEssSurjFpMapHom_comp (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB')
    (y : QuotientObject K XA' XB' ed') {W V U : Dᵒᵖ} (f : W ⟶ V) (g : V ⟶ U) :
    twoTermEssSurjFpMapHom eφ₀ eφ₁ y (f ≫ g) =
      twoTermEssSurjFpMapHom eφ₀ eφ₁ y f ≫ twoTermEssSurjFpMapHom eφ₀ eφ₁ y g := by
  refine ConcreteCategory.ext_apply fun q => ?_
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact ConcreteCategory.congr_hom (y.torsor.sheaf.obj.map_comp f g) q.1.1
  · exact ConcreteCategory.congr_hom (XB.obj.map_comp f g) q.1.2

/-- The presheaf of pairs `(p', b)` with `f'(p') = φ₁(b)`, where `(P', f') = y` is an object of
`[B'/A']`. -/
noncomputable def twoTermEssSurjFpPresheaf (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB')
    (y : QuotientObject K XA' XB' ed') : Dᵒᵖ ⥤ Type w where
  obj W := { q : y.torsor.sheaf.obj.obj W × XB.obj.obj W //
             y.toB W.unop q.1 = eφ₁.hom.app W q.2 }
  map {W V} f := twoTermEssSurjFpMapHom eφ₀ eφ₁ y f
  map_id W := twoTermEssSurjFpMapHom_id eφ₀ eφ₁ y W
  map_comp f g := twoTermEssSurjFpMapHom_comp eφ₀ eφ₁ y f g

/-- The fiber product presheaf is a sheaf: it is the equalizer of two maps of sheaves (the map
to `B'` of `y.torsor` and `φ₁`), and `B'` is separated. -/
theorem twoTermEssSurjFpPresheaf_isSheaf (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB')
    (y : QuotientObject K XA' XB' ed') :
    Presheaf.IsSheaf K (twoTermEssSurjFpPresheaf eφ₀ eφ₁ y) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro W R hR fam hcomp
  have hT : Presieve.IsSheafFor y.torsor.sheaf.obj (R : Presieve W) :=
    ((isSheaf_iff_isSheaf_of_type K _).1 y.torsor.sheaf.property) R hR
  have hB : Presieve.IsSheafFor (XB.obj ⋙ forget AddCommGrpCat.{w}) (R : Presieve W) :=
    ((isSheaf_iff_isSheaf_of_type K _).1
      ((sheafCompose K (forget AddCommGrpCat.{w})).obj XB).property) R hR
  have hB' : Presieve.IsSheafFor (XB'.obj ⋙ forget AddCommGrpCat.{w}) (R : Presieve W) :=
    ((isSheaf_iff_isSheaf_of_type K _).1
      ((sheafCompose K (forget AddCommGrpCat.{w})).obj XB').property) R hR
  let fam1 : Presieve.FamilyOfElements y.torsor.sheaf.obj (R : Presieve W) :=
    fun V g hg => (fam g hg).1.1
  let fam2 : Presieve.FamilyOfElements (XB.obj ⋙ forget AddCommGrpCat.{w}) (R : Presieve W) :=
    fun V g hg => (fam g hg).1.2
  have hcomp1 : fam1.Compatible := fun V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hsq =>
    congrArg (fun t => t.1.1) (hcomp g₁ g₂ hf₁ hf₂ hsq)
  have hcomp2 : fam2.Compatible := fun V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hsq =>
    congrArg (fun t => t.1.2) (hcomp g₁ g₂ hf₁ hf₂ hsq)
  obtain ⟨p', hp', huniq1⟩ := hT fam1 hcomp1
  obtain ⟨b, hb, huniq2⟩ := hB fam2 hcomp2
  have heq : y.toB W p' = eφ₁.hom.app (op W) b := by
    refine hB'.isSeparatedFor (fun V g _ => XB'.obj.map g.op (y.toB W p')) _ _
      (fun V g _ => rfl) (fun V g hg => ?_)
    have hnat : eφ₁.hom.app (op V) (XB.obj.map g.op b) =
        XB'.obj.map g.op (eφ₁.hom.app (op W) b) :=
      ConcreteCategory.congr_hom (eφ₁.hom.naturality g.op) b
    have h2 : XB.obj.map g.op b = (fam g hg).1.2 := hb g hg
    have h1 : y.torsor.sheaf.obj.map g.op p' = (fam g hg).1.1 := hp' g hg
    change XB'.obj.map g.op (eφ₁.hom.app (op W) b) = XB'.obj.map g.op (y.toB W p')
    rw [← hnat, h2, y.toB_natural g p', h1]
    exact (fam g hg).2.symm
  refine ⟨⟨(p', b), heq⟩, ?_, ?_⟩
  · intro V g hg
    exact Subtype.ext (Prod.ext (hp' g hg) (hb g hg))
  · intro q hq
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact huniq1 q.1.1 (fun V g hg => congrArg (fun t => t.1.1) (hq g hg))
    · exact huniq2 q.1.2 (fun V g hg => congrArg (fun t => t.1.2) (hq g hg))

/-- The fiber product sheaf: the fiber product presheaf, which is a sheaf by
`twoTermEssSurjFpPresheaf_isSheaf`. -/
noncomputable def twoTermEssSurjFpSheaf (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB')
    (y : QuotientObject K XA' XB' ed') :
    Sheaf K (Type w) :=
  ⟨twoTermEssSurjFpPresheaf eφ₀ eφ₁ y, twoTermEssSurjFpPresheaf_isSheaf eφ₀ eφ₁ y⟩

/-- On a site `(D, K)`, for arbitrary morphisms `phi0 : A -> A'` and `phi1 : B -> B'` of
sheaves of abelian groups on `(D, K)` (with `A, B, A', B'` sheaves of abelian groups on
`(D, K)`, no chain-map condition, and `phi0` entering neither the sections below nor this
projection), and an object `y = (P', f')` of `[B'/A']` for the target differential
`d' : A' -> B'` (a `QuotientObject K A' B' d'`), the first projection from the fibre-product
sheaf `P' x_B` of pairs `(p', b)` with `f'(p') = phi1(b)` (with `p'` a section of `P'` and
`b` a section of `B` over the same object of `D`) to the sheaf underlying `P'`, as a morphism
of sheaves of sets on `(D, K)`: it sends `(p', b)` to `p'` on sections. -/
noncomputable def twoTermEssSurjFpFstHom (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB')
    (y : QuotientObject K XA' XB' ed') :
    twoTermEssSurjFpSheaf eφ₀ eφ₁ y ⟶ y.torsor.sheaf :=
  ObjectProperty.homMk
    { app := fun W => TypeCat.ofHom
        (fun q : (twoTermEssSurjFpPresheaf eφ₀ eφ₁ y).obj W => q.1.1)
      naturality := by
        intro W V f
        refine ConcreteCategory.ext_apply fun q => ?_
        rfl }

/-- The first projection sends a pair `(p', b)` to `p'`. -/
theorem twoTermEssSurjFpFstHom_app (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB')
    (y : QuotientObject K XA' XB' ed') (W : Dᵒᵖ)
    (q : (twoTermEssSurjFpSheaf eφ₀ eφ₁ y).obj.obj W) :
    ConcreteCategory.hom ((twoTermEssSurjFpFstHom eφ₀ eφ₁ y).hom.app W) q = q.1.1 :=
  rfl

/-- The pair `(φ₀(α) • p', d(α) + b)` satisfies the fiber product condition whenever `(p', b)`
does: this is where the chain map condition `d ≫ φ₁ = φ₀ ≫ d'` enters. -/
theorem twoTermEssSurjFp_cond {ed : XA ⟶ XB} {ed' : XA' ⟶ XB'}
    (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB') (ecomm : ed ≫ eφ₁ = eφ₀ ≫ ed')
    (y : QuotientObject K XA' XB' ed') {W : Dᵒᵖ} (α : XA.obj.obj W)
    (p' : y.torsor.sheaf.obj.obj W) (b : XB.obj.obj W)
    (hq : y.toB W.unop p' = eφ₁.hom.app W b) :
    y.toB W.unop (abelianSheafToGrpSheafObjEquiv XA' W
        (Multiplicative.ofAdd (eφ₀.hom.app W α)) • p') =
      eφ₁.hom.app W (ed.hom.app W α + b) := by
  have hsq : ed'.hom.app W (eφ₀.hom.app W α) = eφ₁.hom.app W (ed.hom.app W α) :=
    (ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app W) ecomm) α).symm
  rw [y.equivariant W.unop (eφ₀.hom.app W α) p', hsq,
    (eφ₁.hom.app W).hom.map_add, ← hq]

/-- The action of the additive section `α` of `A` on a pair `(p', b)` of the fiber product:
`α • (p', b) = (φ₀(α) • p', d(α) + b)`. -/
noncomputable def twoTermEssSurjFpSmulAdd {ed : XA ⟶ XB} {ed' : XA' ⟶ XB'}
    (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB') (ecomm : ed ≫ eφ₁ = eφ₀ ≫ ed')
    (y : QuotientObject K XA' XB' ed')
    {W : Dᵒᵖ} (α : XA.obj.obj W)
    (q : (twoTermEssSurjFpPresheaf eφ₀ eφ₁ y).obj W) :
    (twoTermEssSurjFpPresheaf eφ₀ eφ₁ y).obj W :=
  Subtype.mk
    (abelianSheafToGrpSheafObjEquiv XA' W (Multiplicative.ofAdd (eφ₀.hom.app W α)) • q.1.1,
      ed.hom.app W α + q.1.2)
    (twoTermEssSurjFp_cond eφ₀ eφ₁ ecomm y α q.1.1 q.1.2 q.2)

/-- The fiber product, with the `A`-action `a • (p', b) = (φ₀(a) • p', d(a) + b)`, is an
`A`-torsor as soon as it is locally nonempty, the action is simply transitive, and the
action commutes with restriction. -/
noncomputable def twoTermEssSurjFpTorsor {ed : XA ⟶ XB} {ed' : XA' ⟶ XB'}
    (eφ₀ : XA ⟶ XA') (eφ₁ : XB ⟶ XB') (ecomm : ed ≫ eφ₁ = eφ₀ ≫ ed')
    (y : QuotientObject K XA' XB' ed')
    (hcov : K.CoversTop
      fun W : {W : D // Nonempty ((twoTermEssSurjFpSheaf eφ₀ eφ₁ y).obj.obj (op W))} ↦
        W.val)
    (hbij : ∀ (W : Dᵒᵖ), Function.Bijective fun x :
      ((abelianSheafToGrpSheaf K).obj XA).obj.obj W ×
        (twoTermEssSurjFpSheaf eφ₀ eφ₁ y).obj.obj W ↦
        (twoTermEssSurjFpSmulAdd eφ₀ eφ₁ ecomm y
          ((abelianSheafToGrpSheafObjEquiv XA W).symm x.1).toAdd x.2, x.2))
    (hmap : ∀ ⦃W V : Dᵒᵖ⦄ (f : W ⟶ V) (a : ((abelianSheafToGrpSheaf K).obj XA).obj.obj W)
        (q : (twoTermEssSurjFpSheaf eφ₀ eφ₁ y).obj.obj W),
        (twoTermEssSurjFpSheaf eφ₀ eφ₁ y).obj.map f
          (twoTermEssSurjFpSmulAdd eφ₀ eφ₁ ecomm y
            ((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd q) =
        twoTermEssSurjFpSmulAdd eφ₀ eφ₁ ecomm y
          ((abelianSheafToGrpSheafObjEquiv XA V).symm
            (((abelianSheafToGrpSheaf K).obj XA).obj.map f a)).toAdd
          ((twoTermEssSurjFpSheaf eφ₀ eφ₁ y).obj.map f q)) :
    Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj XA) where
  sheaf := twoTermEssSurjFpSheaf eφ₀ eφ₁ y
  mulAction W :=
    { smul a q := twoTermEssSurjFpSmulAdd eφ₀ eφ₁ ecomm y
        ((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd q
      one_smul q := by
        have h1 : ((abelianSheafToGrpSheafObjEquiv XA W).symm
            (1 : ((abelianSheafToGrpSheaf K).obj XA).obj.obj W)).toAdd = 0 := by
          have h0 : abelianSheafToGrpSheafObjEquiv XA W (Multiplicative.ofAdd 0) = 1 :=
            map_one _
          rw [← h0, (abelianSheafToGrpSheafObjEquiv XA W).symm_apply_apply, toAdd_ofAdd]
        change twoTermEssSurjFpSmulAdd eφ₀ eφ₁ ecomm y
          ((abelianSheafToGrpSheafObjEquiv XA W).symm (1 : _)).toAdd q = q
        rw [h1]
        refine Subtype.ext (Prod.ext ?_ ?_)
        · show abelianSheafToGrpSheafObjEquiv XA' W
              (Multiplicative.ofAdd (eφ₀.hom.app W 0)) • q.1.1 = q.1.1
          rw [map_zero]
          show abelianSheafToGrpSheafObjEquiv XA' W (1 : Multiplicative _) • q.1.1 = q.1.1
          rw [map_one, one_smul]
        · show ed.hom.app W 0 + q.1.2 = q.1.2
          rw [map_zero, zero_add]
      mul_smul a a' q := by
        change twoTermEssSurjFpSmulAdd eφ₀ eφ₁ ecomm y
              ((abelianSheafToGrpSheafObjEquiv XA W).symm (a * a')).toAdd q =
            twoTermEssSurjFpSmulAdd eφ₀ eφ₁ ecomm y
              ((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd
              (twoTermEssSurjFpSmulAdd eφ₀ eφ₁ ecomm y
                ((abelianSheafToGrpSheafObjEquiv XA W).symm a').toAdd q)
        have hprod : ((abelianSheafToGrpSheafObjEquiv XA W).symm (a * a')).toAdd =
            ((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd +
              ((abelianSheafToGrpSheafObjEquiv XA W).symm a').toAdd := by
          obtain ⟨α, rfl⟩ := (abelianSheafToGrpSheafObjEquiv XA W).surjective a
          obtain ⟨α', rfl⟩ := (abelianSheafToGrpSheafObjEquiv XA W).surjective a'
          rw [map_mul (abelianSheafToGrpSheafObjEquiv XA W).symm,
            (abelianSheafToGrpSheafObjEquiv XA W).symm_apply_apply,
            (abelianSheafToGrpSheafObjEquiv XA W).symm_apply_apply]
          rfl
        rw [hprod]
        refine Subtype.ext (Prod.ext ?_ ?_)
        · have hfe : abelianSheafToGrpSheafObjEquiv XA' W
                (Multiplicative.ofAdd (eφ₀.hom.app W
                  (((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd +
                    ((abelianSheafToGrpSheafObjEquiv XA W).symm a').toAdd))) =
              abelianSheafToGrpSheafObjEquiv XA' W
                  (Multiplicative.ofAdd (eφ₀.hom.app W
                    ((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd)) *
                abelianSheafToGrpSheafObjEquiv XA' W
                  (Multiplicative.ofAdd (eφ₀.hom.app W
                    ((abelianSheafToGrpSheafObjEquiv XA W).symm a').toAdd)) := by
            rw [← map_mul (abelianSheafToGrpSheafObjEquiv XA' W)
              (Multiplicative.ofAdd
                (eφ₀.hom.app W ((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd))
              (Multiplicative.ofAdd
                (eφ₀.hom.app W ((abelianSheafToGrpSheafObjEquiv XA W).symm a').toAdd))]
            refine congrArg (abelianSheafToGrpSheafObjEquiv XA' W) ?_
            rw [(eφ₀.hom.app W).hom.map_add]
            rfl
          show abelianSheafToGrpSheafObjEquiv XA' W
              (Multiplicative.ofAdd (eφ₀.hom.app W
                (((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd +
                  ((abelianSheafToGrpSheafObjEquiv XA W).symm a').toAdd))) • q.1.1 =
            abelianSheafToGrpSheafObjEquiv XA' W
                (Multiplicative.ofAdd (eφ₀.hom.app W
                  ((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd)) •
              (abelianSheafToGrpSheafObjEquiv XA' W
                  (Multiplicative.ofAdd (eφ₀.hom.app W
                    ((abelianSheafToGrpSheafObjEquiv XA W).symm a').toAdd)) • q.1.1)
          rw [← mul_smul, hfe]
        · show ed.hom.app W
              (((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd +
                ((abelianSheafToGrpSheafObjEquiv XA W).symm a').toAdd) + q.1.2 =
            ed.hom.app W ((abelianSheafToGrpSheafObjEquiv XA W).symm a).toAdd +
              (ed.hom.app W ((abelianSheafToGrpSheafObjEquiv XA W).symm a').toAdd + q.1.2)
          rw [(ed.hom.app W).hom.map_add]
          abel }
  map_smul W V f a q := hmap f a q
  coversTop := hcov
  bijective W := hbij W

section Slice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {d : A ⟶ B} {d' : A' ⟶ B'}
  [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']

/-- On the slice site `J.over U`, for a chain map `(φ₀, φ₁)` from `d : A ⟶ B` to
`d' : A' ⟶ B'` (that is, `d ≫ φ₁ = φ₀ ≫ d'`), an object `y = (P', f')` of `[B'/A'](U)`,
and `W ⟶ V` in `(Over U)ᵒᵖ`, restriction along `W ⟶ V` commutes with the fiber product
action `HodgeAtoms.Stack.twoTermEssSurjFpSmulAdd`, `a • (p', b) = (φ₀(a) • p', d(a) + b)`
on pairs `(p', b)` with `f'(p') = φ₁(b)`: restricting `a • (p', b)` at `W` gives
`(restrict a) • (restrict (p', b))` at `V`. This is naturality of the torsor action of
`y` and of the sheaf morphisms `φ₀` and `d` on slice sections. -/
theorem twoTermEssSurjFpTorsor_map_smul_slice
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d')) :
    ∀ ⦃W V : (Over U)ᵒᵖ⦄ (f : W ⟶ V) (a : ((abelianSheafToGrpSheaf (J.over U)).obj
          (A.over U)).obj.obj W)
        (q : (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y
          ).obj.obj W),
      (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁) y
        ).obj.map f
        (twoTermEssSurjFpSmulAdd ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁)
          ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
          
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd q) =
      twoTermEssSurjFpSmulAdd ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
        
        ((abelianSheafToGrpSheafObjEquiv (A.over U) V).symm
          (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f a)).toAdd
        ((twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y
          ).obj.map f q) := by
  intro W V f a q
  have hα : (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f a) =
      abelianSheafToGrpSheafObjEquiv (A.over U) V
        (Multiplicative.ofAdd ((A.over U).obj.map f
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd)) := by
    conv_lhs => rw [← (abelianSheafToGrpSheafObjEquiv (A.over U) W).apply_symm_apply a]
    exact abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A.over U) f _
  have hαV : ((abelianSheafToGrpSheafObjEquiv (A.over U) V).symm
        (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f a)).toAdd =
      (A.over U).obj.map f ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd := by
    rw [hα, MulEquiv.symm_apply_apply, toAdd_ofAdd]
  have hnatφ : (A'.over U).obj.map f
        (((J.overPullback AddCommGrpCat U).map φ₀).hom.app W
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd) =
      ((J.overPullback AddCommGrpCat U).map φ₀).hom.app V
        ((A.over U).obj.map f ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd) :=
    (ConcreteCategory.congr_hom
      (((J.overPullback AddCommGrpCat U).map φ₀).hom.naturality f) _).symm
  have hnatd : (B.over U).obj.map f
        (((J.overPullback AddCommGrpCat U).map d).hom.app W
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd) =
      ((J.overPullback AddCommGrpCat U).map d).hom.app V
        ((A.over U).obj.map f ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd) :=
    (ConcreteCategory.congr_hom
      (((J.overPullback AddCommGrpCat U).map d).hom.naturality f) _).symm
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show y.torsor.sheaf.obj.map f
        (abelianSheafToGrpSheafObjEquiv (A'.over U) W (Multiplicative.ofAdd
          (((J.overPullback AddCommGrpCat U).map φ₀).hom.app W
            ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd)) • q.1.1) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) V (Multiplicative.ofAdd
          (((J.overPullback AddCommGrpCat U).map φ₀).hom.app V
            (((abelianSheafToGrpSheafObjEquiv (A.over U) V).symm
              (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f a)).toAdd))) •
        (y.torsor.sheaf.obj.map f q.1.1)
    rw [y.torsor.map_smul, hαV,
      abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, toAdd_ofAdd, hnatφ]
  · show (B.over U).obj.map f
        (((J.overPullback AddCommGrpCat U).map d).hom.app W
            ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd + q.1.2) =
      ((J.overPullback AddCommGrpCat U).map d).hom.app V
          (((abelianSheafToGrpSheafObjEquiv (A.over U) V).symm
            (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f a)).toAdd) +
        (B.over U).obj.map f q.1.2
    rw [hαV, map_add, hnatd]

end Slice

end HodgeAtoms.Stack
