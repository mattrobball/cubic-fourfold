module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor

variable {X Y Z : StackInGroupoids.{u}}

/-- For a chart `V` of `X` and a chart `(A, p)` of `Y` given by a scheme, there are a chart
`U` of `Y` (the fibre product `V ×_X A`) and a section pair `s` for `f` at `V` over `U`
such that every section pair for the composite at `V` over a chart `W'` of `Z` that also
carries a section pair for `g` at `(A, p)` is the pasting of `s` with a section pair for `g`
at `U` over `W'`. -/
@[blueprint "etale_section_pair_fibre_chart"]
theorem etaleSectionPair_fibreChart
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) (A : AlgebraicGeometry.Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack A) Y)
    (hp : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) p) :
    ∃ (U : Site(Y)) (s : (sectionPairPresheaf f V hX hY).obj (op U)),
      ∀ (W' : Site(Z)) (τ : (sectionPairPresheaf (g.vcomp f) V hX hZ).obj (op W')),
        Nonempty ((sectionPairPresheaf g ⟨AlgSpace.ofScheme.obj A, p, hp⟩ hY hZ).obj (op W')) →
        ∃ t : (sectionPairPresheaf g U hY hZ).obj (op W'),
          etaleCompositeSectionPair f g hX hY hZ V U W' s t = τ := by
  -- 1. Form the 2-fibre product U = V ×_X A using representability of V.v
  have udisc_eq : ∀ {α : Type u} {x y : ULift.{u + 1} (Discrete α)},
      x.down.as = y.down.as → x = y := by
    rintro _ ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ rfl
    rfl
  have htfp_iso : ∀ {H : SchPseudofunctor.{u}} (h : H.StrongTrans X.toSchPseudofunctor)
      {b b' : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (c : Limits.CategoricalPullback (V.v.app ⟨b⟩).toFunctor (h.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v h v).obj c).iso.hom =
        (V.v.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
          (X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
          (h.naturality v.toLoc).inv.toNatTrans.app c.snd := by
    intro H h b b' v c
    rfl
  have hvcomp_nat_hom : ∀ {F G H : SchPseudofunctor.{u}} (a : F.StrongTrans G)
      (b : G.StrongTrans H) {T T' : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ}
      (v : T ⟶ T') (x : F.obj T),
      ((a.vcomp b).naturality v).hom.toNatTrans.app x =
        (b.app T').toFunctor.map ((a.naturality v).hom.toNatTrans.app x) ≫
          (b.naturality v).hom.toNatTrans.app ((a.app T).toFunctor.obj x) := by
    intro F G H a b T T' v x
    have h : ((a.vcomp b).naturality v).hom.toNatTrans.app x =
        𝟙 _ ≫ (b.app T').toFunctor.map ((a.naturality v).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ (b.naturality v).hom.toNatTrans.app ((a.app T).toFunctor.obj x) ≫ 𝟙 _ := rfl
    rw [h, Category.id_comp, Category.id_comp, Category.comp_id]
  have hvcomp_nat_inv : ∀ {F G H : SchPseudofunctor.{u}} (a : F.StrongTrans G)
      (b : G.StrongTrans H) {T T' : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ}
      (v : T ⟶ T') (x : F.obj T),
      ((a.vcomp b).naturality v).inv.toNatTrans.app x =
        (b.naturality v).inv.toNatTrans.app ((a.app T).toFunctor.obj x) ≫
          (b.app T').toFunctor.map ((a.naturality v).inv.toNatTrans.app x) := by
    intro F G H a b T T' v x
    have h : ((a.vcomp b).naturality v).inv.toNatTrans.app x =
        (((𝟙 _ ≫ (b.naturality v).inv.toNatTrans.app ((a.app T).toFunctor.obj x)) ≫ 𝟙 _) ≫
        (b.app T').toFunctor.map ((a.naturality v).inv.toNatTrans.app x)) ≫ 𝟙 _ := rfl
    rw [h, Category.id_comp, Category.comp_id, Category.comp_id]
  obtain ⟨R, _hR⟩ := V.isEtale.2.2 A (p.vcomp f)
  let Uspace : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let q : (ofAlgSpace Uspace).toSchPseudofunctor.StrongTrans (schemeStack A).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom R.toBase
  let u : (ofAlgSpace Uspace).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor :=
    q.vcomp p
  have hq : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) q := by
    refine ⟨(ofAlgSpace Uspace).isGroupoid, (schemeStack A).isGroupoid, ?_⟩
    intro T t
    obtain ⟨Q₀, hQ₀⟩ := V.isEtale.2.2 T (t.vcomp (p.vcomp f))
    let toC₁ (b : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (c₀ : Limits.CategoricalPullback (V.v.app ⟨b⟩).toFunctor
          ((t.vcomp (p.vcomp f)).app ⟨b⟩).toFunctor) :
        Limits.CategoricalPullback (V.v.app ⟨b⟩).toFunctor ((p.vcomp f).app ⟨b⟩).toFunctor :=
      { fst := c₀.fst
        snd := (t.app ⟨b⟩).toFunctor.obj c₀.snd
        iso := c₀.iso }
    have htoBase_pt (b : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (c : Limits.CategoricalPullback (V.v.app ⟨b⟩).toFunctor ((p.vcomp f).app ⟨b⟩).toFunctor) :
        (q.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (R.pointOf c))) = c.snd := by
      obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf c)) (d := c)).1 (R.pointOf_objOf _)
      exact udisc_eq (hom_eq (yoneda.obj A) (T := b.unop) e.hom.snd)
    have hthin_qt (b : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (c d : Limits.CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
        (m₁ m₂ : c ⟶ d) : m₁ = m₂ := by
      apply Limits.CategoricalPullback.hom_ext
      · exact Discrete.hom_eq
      · exact Discrete.hom_eq
    let E (b : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q₀.space).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun z =>
          let c₀ := (Q₀.equiv b).obj z
          { fst := ULift.up (Discrete.mk (R.pointOf (toC₁ b c₀)))
            snd := c₀.snd
            iso := eqToIso (htoBase_pt b (toC₁ b c₀)) }
        map := fun {z₁ z₂} k => by
          have hz : z₁ = z₂ := udisc_eq (hom_eq Q₀.space (T := b.unop) k)
          subst hz
          exact 𝟙 _
        map_id := fun z => hthin_qt b _ _ _ _
        map_comp := fun k l => hthin_qt b _ _ _ _ }
    have hE : ∀ b, (E b).IsEquivalence := fun b => by
      have := Q₀.isEquivalence b
      have := R.isEquivalence b
      have : (E b).Faithful := ⟨fun {_ _} _ _ _ => Discrete.hom_eq⟩
      have : (E b).Full := ⟨fun {z₁ z₂} m => by
        have hfst : R.pointOf (toC₁ b ((Q₀.equiv b).obj z₁)) =
            R.pointOf (toC₁ b ((Q₀.equiv b).obj z₂)) :=
          hom_eq R.space (T := b.unop) m.fst
        have hsnd : ((Q₀.equiv b).obj z₁).snd = ((Q₀.equiv b).obj z₂).snd :=
          udisc_eq (hom_eq (yoneda.obj T) (T := b.unop) m.snd)
        obtain ⟨e⟩ := (R.pointOf_eq_iff).1 hfst
        have he_snd : e.hom.snd = (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd) :=
          Discrete.hom_eq
        let m₀ : (Q₀.equiv b).obj z₁ ⟶ (Q₀.equiv b).obj z₂ :=
          { fst := e.hom.fst
            snd := eqToHom hsnd
            w := by
              have hw := e.hom.w
              rw [he_snd] at hw
              exact hw }
        have hz : z₁ = z₂ := by
          have hpt := hom_eq Q₀.space (T := b.unop) ((Q₀.equiv b).inv.map m₀)
          have h1 := hom_eq Q₀.space (T := b.unop) ((Q₀.equiv b).asEquivalence.unitIso.hom.app z₁)
          have h2 := hom_eq Q₀.space (T := b.unop) ((Q₀.equiv b).asEquivalence.unitIso.hom.app z₂)
          exact udisc_eq (h1.trans (hpt.trans h2.symm))
        subst hz
        exact ⟨𝟙 _, hthin_qt b _ _ _ _⟩⟩
      have : (E b).EssSurj := ⟨fun d => by
        let rx := R.objOf (pt R.space (T := b.unop) d.fst)
        have hrx_snd : rx.snd = (q.app ⟨b⟩).toFunctor.obj d.fst := udisc_eq rfl
        let c₀ : Limits.CategoricalPullback (V.v.app ⟨b⟩).toFunctor
            ((t.vcomp (p.vcomp f)).app ⟨b⟩).toFunctor :=
          { fst := rx.fst
            snd := d.snd
            iso := rx.iso ≪≫ ((p.vcomp f).app ⟨b⟩).toFunctor.mapIso (eqToIso hrx_snd ≪≫ d.iso) }
        let z : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q₀.space).obj ⟨b⟩ :=
          ULift.up (Discrete.mk (Q₀.pointOf c₀))
        obtain ⟨e₀⟩ := (Q₀.pointOf_eq_iff (c := Q₀.objOf (Q₀.pointOf c₀)) (d := c₀)).1
          (Q₀.pointOf_objOf _)
        have hsnd : ((Q₀.equiv b).obj z).snd = d.snd :=
          udisc_eq (hom_eq (yoneda.obj T) (T := b.unop) e₀.hom.snd)
        have hc₁_snd : (toC₁ b ((Q₀.equiv b).obj z)).snd = rx.snd := by
          have h1 : (toC₁ b ((Q₀.equiv b).obj z)).snd = (t.app ⟨b⟩).toFunctor.obj d.snd :=
            congrArg (t.app ⟨b⟩).toFunctor.obj hsnd
          have h2 : (t.app ⟨b⟩).toFunctor.obj d.snd = (q.app ⟨b⟩).toFunctor.obj d.fst :=
            udisc_eq (hom_eq (yoneda.obj A) (T := b.unop) d.iso.inv)
          exact h1.trans (h2.trans hrx_snd.symm)
        have hc₁ : toC₁ b ((Q₀.equiv b).obj z) ≅ rx :=
          Limits.CategoricalPullback.mkIso
            { hom := e₀.hom.fst
              inv := e₀.inv.fst
              hom_inv_id := congrArg (fun m => m.fst) e₀.hom_inv_id
              inv_hom_id := congrArg (fun m => m.fst) e₀.inv_hom_id }
            (eqToIso hc₁_snd)
            (by
              have hw := e₀.hom.w
              have hdeq : ((p.vcomp f).app ⟨b⟩).toFunctor.map (eqToIso hc₁_snd).hom =
                  ((p.vcomp f).app ⟨b⟩).toFunctor.map
                    ((t.app ⟨b⟩).toFunctor.map e₀.hom.snd ≫ (eqToIso hrx_snd ≪≫ d.iso).inv) :=
                congrArg ((p.vcomp f).app ⟨b⟩).toFunctor.map Discrete.hom_eq
              change ((V.v.app ⟨b⟩).toFunctor.map e₀.hom.fst) ≫ rx.iso.hom =
                ((Q₀.equiv b).obj z).iso.hom ≫ ((p.vcomp f).app ⟨b⟩).toFunctor.map (eqToIso hc₁_snd).hom
              erw [hdeq, Functor.map_comp, ← Category.assoc]
              have hw' : ((V.v.app ⟨b⟩).toFunctor.map e₀.hom.fst) ≫
                  (rx.iso.hom ≫ ((p.vcomp f).app ⟨b⟩).toFunctor.map (eqToIso hrx_snd ≪≫ d.iso).hom) =
                  ((Q₀.equiv b).obj z).iso.hom ≫
                    ((p.vcomp f).app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map e₀.hom.snd) := hw
              erw [← hw', Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
                Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
              rfl)
        have hfst : ULift.up (Discrete.mk (R.pointOf (toC₁ b ((Q₀.equiv b).obj z)))) = d.fst := by
          have hp1 : R.pointOf (toC₁ b ((Q₀.equiv b).obj z)) = R.pointOf rx :=
            (R.pointOf_eq_iff).2 ⟨hc₁⟩
          rw [hp1, R.pointOf_objOf]
          exact udisc_eq rfl
        exact ⟨z, ⟨Limits.CategoricalPullback.mkIso (eqToIso hfst) (eqToIso hsnd)
          Discrete.hom_eq⟩⟩⟩
      exact {}
    have hnatE : ∀ {b b' : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q₀.space).map v.toLoc).toFunctor ⋙ E b' ≅
          E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q t v := by
      intro b b' v
      refine NatIso.ofComponents (fun z => ?_) (fun _ => hthin_qt b' _ _ _ _)
      have hnat₀ := (Q₀.naturality v).app z
      have hsnd : ((Q₀.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q₀.space).map v.toLoc).toFunctor.obj z)).snd =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q t v).obj ((E b).obj z)).snd :=
        udisc_eq (hom_eq (yoneda.obj T) (T := b'.unop) hnat₀.hom.snd)
      have hfst : R.pointOf (toC₁ b' ((Q₀.equiv b').obj
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q₀.space).map v.toLoc).toFunctor.obj z))) =
          R.space.map v (R.pointOf (toC₁ b ((Q₀.equiv b).obj z))) := by
        rw [← R.pointOf_restrict v]
        have hsnd₁ : (toC₁ b' ((Q₀.equiv b').obj
              (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q₀.space).map v.toLoc).toFunctor.obj z))).snd =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v (p.vcomp f) v).obj (toC₁ b ((Q₀.equiv b).obj z))).snd := by
          have h1 := hom_eq (yoneda.obj A) (T := b'.unop)
            ((t.app ⟨b'⟩).toFunctor.map hnat₀.hom.snd ≫
              (Cat.Hom.toNatIso (t.naturality v.toLoc)).hom.app ((Q₀.equiv b).obj z).snd)
          exact udisc_eq h1
        refine (R.pointOf_eq_iff).2 ⟨Limits.CategoricalPullback.mkIso
          { hom := hnat₀.hom.fst
            inv := hnat₀.inv.fst
            hom_inv_id := congrArg (fun m => m.fst) hnat₀.hom_inv_id
            inv_hom_id := congrArg (fun m => m.fst) hnat₀.inv_hom_id }
          (eqToIso hsnd₁) ?_⟩
        have hw := hnat₀.hom.w
        have hnat_vcomp :
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v (t.vcomp (p.vcomp f)) v).obj ((Q₀.equiv b).obj z)).iso.hom =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v (p.vcomp f) v).obj (toC₁ b ((Q₀.equiv b).obj z))).iso.hom ≫
                ((p.vcomp f).app ⟨b'⟩).toFunctor.map
                  ((Cat.Hom.toNatIso (t.naturality v.toLoc)).inv.app ((Q₀.equiv b).obj z).snd) := by
          rw [htfp_iso (t.vcomp (p.vcomp f)) v ((Q₀.equiv b).obj z),
            htfp_iso (p.vcomp f) v (toC₁ b ((Q₀.equiv b).obj z))]
          simp only [toC₁]
          rw [hvcomp_nat_inv t (p.vcomp f) v.toLoc ((Q₀.equiv b).obj z).snd]
          exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
        erw [hnat_vcomp] at hw
        have hcancel := congrArg (· ≫ ((p.vcomp f).app ⟨b'⟩).toFunctor.map
          ((Cat.Hom.toNatIso (t.naturality v.toLoc)).hom.app ((Q₀.equiv b).obj z).snd)) hw
        have hinv_t :
            (Cat.Hom.toNatIso (t.naturality v.toLoc)).inv.app ((Q₀.equiv b).obj z).snd ≫
              (Cat.Hom.toNatIso (t.naturality v.toLoc)).hom.app ((Q₀.equiv b).obj z).snd = 𝟙 _ :=
          congrArg (fun m => m.toNatTrans.app ((Q₀.equiv b).obj z).snd)
            (t.naturality v.toLoc).inv_hom_id
        erw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
          hinv_t, CategoryTheory.Functor.map_id, Category.comp_id] at hcancel
        exact hcancel.trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
            (congrArg ((p.vcomp f).app ⟨b'⟩).toFunctor.map Discrete.hom_eq))))
      exact Limits.CategoricalPullback.mkIso
        (eqToIso (congrArg (fun a => ULift.up (Discrete.mk a)) hfst))
        (eqToIso hsnd)
        Discrete.hom_eq
    let Q : SpaceRep q t :=
      { space := Q₀.space
        isAlgebraicSpace := Q₀.isAlgebraicSpace
        equiv := E
        isEquivalence := hE
        naturality := hnatE }
    have hQ_toBase : Q.toBase = Q₀.toBase := rfl
    exact ⟨Q, hQ_toBase.symm ▸ hQ₀⟩
  have hu : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) u :=
    compositionRepresentableEtale q p hq hp
  let U : Site(Y) := ⟨Uspace, u, hu⟩
  -- 2. Construct the first-projection section pair s for f at V over U
  let sφ_nat : R.space ⟶ V.V.obj :=
    { app := fun b => TypeCat.ofHom fun x => pt V.V.obj (T := b.unop) (R.objOf x).fst
      naturality := fun {b b'} v => by
        ext x
        exact hom_eq V.V.obj (T := b'.unop) ((R.naturality v).hom.app
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst }
  let sφ : U.V ⟶ V.V := ObjectProperty.homMk sφ_nat
  let s_app (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace U.V).toSchPseudofunctor.obj T) :
      (((HodgeAtoms.Stack.ofPresheafHom sφ.hom).vcomp V.v).app T).toFunctor.obj x ≅
        ((U.v.vcomp f).app T).toFunctor.obj x :=
    (V.v.app T).toFunctor.mapIso (eqToIso (udisc_eq rfl)) ≪≫
      (R.objOf x.down.as).iso ≪≫
      ((p.vcomp f).app T).toFunctor.mapIso (eqToIso (udisc_eq rfl))
  have hs_app_eq (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace U.V).toSchPseudofunctor.obj T) :
      (s_app T x).hom = (R.objOf x.down.as).iso.hom := by
    have h1 : (eqToIso (udisc_eq rfl) :
        ULift.up (Discrete.mk (pt V.V.obj (T := T.as.unop) (R.objOf x.down.as).fst)) ≅
          (R.objOf x.down.as).fst).hom = 𝟙 _ := Discrete.hom_eq
    have h2 : (eqToIso (udisc_eq rfl) :
        (R.objOf x.down.as).snd ≅
          ULift.up (Discrete.mk (R.toBase.app T.as x.down.as))).hom = 𝟙 _ := Discrete.hom_eq
    change (V.v.app T).toFunctor.map _ ≫ (R.objOf x.down.as).iso.hom ≫
        ((p.vcomp f).app T).toFunctor.map _ = (R.objOf x.down.as).iso.hom
    erw [h1, h2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _)
  let s_iso : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace U.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      ((HodgeAtoms.Stack.ofPresheafHom sφ.hom).vcomp V.v)
      (U.v.vcomp f) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun T => Cat.Hom.isoMk (NatIso.ofComponents (s_app T) (by
        intro x₁ x₂ k
        have hx : x₁ = x₂ := udisc_eq (hom_eq R.space (T := T.as.unop) k)
        subst hx
        have hk : k = 𝟙 _ := Discrete.hom_eq
        erw [hk, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)))
      (by
        intro T T' v
        ext x
        have hnatR := ((R.naturality v.as).hom.app x).w
        erw [htfp_iso (p.vcomp f) v.as (R.objOf x.down.as)] at hnatR
        have hnatR' :
            ((V.v.app T').toFunctor.map ((R.naturality v.as).hom.app x).fst ≫
              (V.v.naturality v).hom.toNatTrans.app (R.objOf x.down.as).fst ≫
              (X.toSchPseudofunctor.map v).toFunctor.map (R.objOf x.down.as).iso.hom ≫
              ((p.vcomp f).naturality v).inv.toNatTrans.app (R.objOf x.down.as).snd) ≫
              ((p.vcomp f).naturality v).hom.toNatTrans.app (R.objOf x.down.as).snd =
            ((R.objOf (R.space.map v.as x.down.as)).iso.hom ≫
              ((p.vcomp f).app T').toFunctor.map ((R.naturality v.as).hom.app x).snd) ≫
              ((p.vcomp f).naturality v).hom.toNatTrans.app (R.objOf x.down.as).snd :=
          congrArg (· ≫ ((p.vcomp f).naturality v).hom.toNatTrans.app (R.objOf x.down.as).snd) hnatR
        have hcancel :
            ((p.vcomp f).naturality v).inv.toNatTrans.app (R.objOf x.down.as).snd ≫
              ((p.vcomp f).naturality v).hom.toNatTrans.app (R.objOf x.down.as).snd = 𝟙 _ :=
          congrArg (fun m => m.toNatTrans.app (R.objOf x.down.as).snd)
            ((p.vcomp f).naturality v).inv_hom_id
        have hnatR'' :
            (V.v.app T').toFunctor.map ((R.naturality v.as).hom.app x).fst ≫
              (V.v.naturality v).hom.toNatTrans.app (R.objOf x.down.as).fst ≫
              (X.toSchPseudofunctor.map v).toFunctor.map (R.objOf x.down.as).iso.hom =
            (R.objOf (R.space.map v.as x.down.as)).iso.hom ≫
              ((p.vcomp f).app T').toFunctor.map ((R.naturality v.as).hom.app x).snd ≫
              ((p.vcomp f).naturality v).hom.toNatTrans.app (R.objOf x.down.as).snd := by
          have hL :
              ((V.v.app T').toFunctor.map ((R.naturality v.as).hom.app x).fst ≫
                (V.v.naturality v).hom.toNatTrans.app (R.objOf x.down.as).fst ≫
                (X.toSchPseudofunctor.map v).toFunctor.map (R.objOf x.down.as).iso.hom ≫
                ((p.vcomp f).naturality v).inv.toNatTrans.app (R.objOf x.down.as).snd) ≫
                ((p.vcomp f).naturality v).hom.toNatTrans.app (R.objOf x.down.as).snd =
              (V.v.app T').toFunctor.map ((R.naturality v.as).hom.app x).fst ≫
                (V.v.naturality v).hom.toNatTrans.app (R.objOf x.down.as).fst ≫
                (X.toSchPseudofunctor.map v).toFunctor.map (R.objOf x.down.as).iso.hom := by
            refine (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
              (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
              (Category.assoc _ _ _).trans <|
              (congrArg (_ ≫ ·) hcancel).trans (Category.comp_id _)
          exact hL.symm.trans (hnatR'.trans (Category.assoc _ _ _))
        have hLHS :
            ((((HodgeAtoms.Stack.ofPresheafHom sφ.hom).vcomp V.v).naturality v).hom.toNatTrans.app x) =
              (V.v.app T').toFunctor.map ((R.naturality v.as).hom.app x).fst ≫
                (V.v.naturality v).hom.toNatTrans.app (R.objOf x.down.as).fst := by
          rw [hvcomp_nat_hom (HodgeAtoms.Stack.ofPresheafHom sφ.hom) V.v v x]
          exact congrArg (· ≫ _) (congrArg (V.v.app T').toFunctor.map Discrete.hom_eq)
        have hRHS :
            ((U.v.vcomp f).naturality v).hom.toNatTrans.app x =
              ((p.vcomp f).app T').toFunctor.map ((R.naturality v.as).hom.app x).snd ≫
                ((p.vcomp f).naturality v).hom.toNatTrans.app (R.objOf x.down.as).snd := by
          rw [hvcomp_nat_hom U.v f v x, hvcomp_nat_hom q p v x, hvcomp_nat_hom p f v _]
          erw [CategoryTheory.Functor.map_comp]
          exact (Category.assoc _ _ _).trans
            (congrArg (· ≫ _) (congrArg ((p.vcomp f).app T').toFunctor.map Discrete.hom_eq))
        change (s_app T' (((ofAlgSpace U.V).toSchPseudofunctor.map v).toFunctor.obj x)).hom ≫
            ((U.v.vcomp f).naturality v).hom.toNatTrans.app x =
          ((((HodgeAtoms.Stack.ofPresheafHom sφ.hom).vcomp V.v).naturality v).hom.toNatTrans.app x) ≫
            (X.toSchPseudofunctor.map v).toFunctor.map (s_app T x).hom
        erw [hs_app_eq, hs_app_eq, hLHS, hRHS]
        exact hnatR''.symm.trans (Category.assoc _ _ _).symm)
  let s : (sectionPairPresheaf f V hX hY).obj (op U) := ⟨sφ, s_iso⟩
  refine ⟨U, s, ?_⟩
  -- 3. Given τ and a section pair t₀ for g at (A, p) over W', build t over U
  intro W' τ ⟨t₀⟩
  let c (b : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W'.V.obj.obj b) :
      Limits.CategoricalPullback (V.v.app ⟨b⟩).toFunctor ((p.vcomp f).app ⟨b⟩).toFunctor :=
    { fst := ULift.up (Discrete.mk (τ.1.hom.app b x))
      snd := ULift.up (Discrete.mk (t₀.1.hom.app b x))
      iso :=
        { hom := (τ.2.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))
          inv := (τ.2.inv.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))
          hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))) τ.2.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))) τ.2.inv_hom_id } ≪≫
        (f.app ⟨b⟩).toFunctor.mapIso
          { hom := (t₀.2.inv.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))
            inv := (t₀.2.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))
            hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))) t₀.2.inv_hom_id
            inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))) t₀.2.hom_inv_id } }
  let χ_nat : W'.V.obj ⟶ R.space :=
    { app := fun b => TypeCat.ofHom fun x => R.pointOf (c b x)
      naturality := fun {b b'} v => by
        ext x
        change R.pointOf (c b' (W'.V.obj.map v x)) = R.space.map v (R.pointOf (c b x))
        rw [← R.pointOf_restrict v (c b x)]
        refine (R.pointOf_eq_iff).2 ⟨?_⟩
        refine Limits.CategoricalPullback.mkIso
          (eqToIso (udisc_eq (NatTrans.naturality_apply τ.1.hom v x)))
          (eqToIso (udisc_eq (NatTrans.naturality_apply t₀.1.hom v x)))
          ?_
        rw [htfp_iso (p.vcomp f) v (c b x)]
        have hτ_nat := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
          (τ.2.hom.as.naturality v.toLoc)
        have ht₀_nat := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
          (t₀.2.hom.as.naturality v.toLoc)
        have hf_nat := ((f.naturality v.toLoc).hom.toNatTrans.naturality
          ((t₀.2.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))))
        have hτ_LHS :
            ((((HodgeAtoms.Stack.ofPresheafHom τ.1.hom).vcomp V.v).naturality v.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk x))) =
              (V.v.app ⟨b'⟩).toFunctor.map
                (eqToIso (udisc_eq (NatTrans.naturality_apply τ.1.hom v x))).hom ≫
                (V.v.naturality v.toLoc).hom.toNatTrans.app (c b x).fst := by
          erw [hvcomp_nat_hom (HodgeAtoms.Stack.ofPresheafHom τ.1.hom) V.v v.toLoc _]
          exact congrArg (· ≫ _) (congrArg (V.v.app ⟨b'⟩).toFunctor.map Discrete.hom_eq)
        have ht₀_LHS :
            ((((HodgeAtoms.Stack.ofPresheafHom t₀.1.hom).vcomp p).naturality v.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk x))) =
              (p.app ⟨b'⟩).toFunctor.map
                (eqToIso (udisc_eq (NatTrans.naturality_apply t₀.1.hom v x))).hom ≫
                (p.naturality v.toLoc).hom.toNatTrans.app (c b x).snd := by
          erw [hvcomp_nat_hom (HodgeAtoms.Stack.ofPresheafHom t₀.1.hom) p v.toLoc _]
          exact congrArg (· ≫ _) (congrArg (p.app ⟨b'⟩).toFunctor.map Discrete.hom_eq)
        have hpf_nat :
            (((p.vcomp f).naturality v.toLoc).hom.toNatTrans.app (c b x).snd) =
              (f.app ⟨b'⟩).toFunctor.map ((p.naturality v.toLoc).hom.toNatTrans.app (c b x).snd) ≫
                (f.naturality v.toLoc).hom.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj (c b x).snd) :=
          hvcomp_nat_hom p f v.toLoc (c b x).snd
        have hWgf_nat :
            ((W'.v.vcomp (g.vcomp f)).naturality v.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
              (f.app ⟨b'⟩).toFunctor.map (((W'.v.vcomp g).naturality v.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫
                (f.naturality v.toLoc).hom.toNatTrans.app ((g.app ⟨b⟩).toFunctor.obj ((W'.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) := by
          erw [hvcomp_nat_hom W'.v (g.vcomp f) v.toLoc _, hvcomp_nat_hom g f v.toLoc _,
            hvcomp_nat_hom W'.v g v.toLoc _, CategoryTheory.Functor.map_comp]
          exact (Category.assoc _ _ _).symm
        -- Cancel the isomorphisms on the right to reduce to τ.2 and t₀.2 naturality
        let R_iso : ((p.vcomp f).app ⟨b'⟩).toFunctor.obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V.v (p.vcomp f) v).obj (c b x)).snd ≅
            (X.toSchPseudofunctor.map v.toLoc).toFunctor.obj
              ((f.app ⟨b⟩).toFunctor.obj ((g.app ⟨b⟩).toFunctor.obj ((W'.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x))))) :=
          (Cat.Hom.toNatIso ((p.vcomp f).naturality v.toLoc)).app (c b x).snd ≪≫
            (X.toSchPseudofunctor.map v.toLoc).toFunctor.mapIso
              ((f.app ⟨b⟩).toFunctor.mapIso
                { hom := (t₀.2.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))
                  inv := (t₀.2.inv.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))
                  hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))) t₀.2.hom_inv_id
                  inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))) t₀.2.inv_hom_id })
        have hc_iso : ∀ (b₀ : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (y : W'.V.obj.obj b₀),
            (c b₀ y).iso.hom =
              (τ.2.hom.as.app ⟨b₀⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
                (f.app ⟨b₀⟩).toFunctor.map ((t₀.2.inv.as.app ⟨b₀⟩).toNatTrans.app (ULift.up (Discrete.mk y))) :=
          fun _ _ => rfl
        have hR_iso_hom : R_iso.hom =
            ((p.vcomp f).naturality v.toLoc).hom.toNatTrans.app (c b x).snd ≫
              (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                ((f.app ⟨b⟩).toFunctor.map ((t₀.2.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) := rfl
        apply (cancel_mono R_iso.hom).1
        have hLHS_simp :
            ((V.v.app ⟨b'⟩).toFunctor.map (eqToIso (udisc_eq (NatTrans.naturality_apply τ.1.hom v x))).hom ≫
              (V.v.naturality v.toLoc).hom.toNatTrans.app (c b x).fst ≫
              (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (c b x).iso.hom ≫
              ((p.vcomp f).naturality v.toLoc).inv.toNatTrans.app (c b x).snd) ≫ R_iso.hom =
            ((τ.2.hom.as.app ⟨b'⟩).toNatTrans.app (ULift.up (Discrete.mk (W'.V.obj.map v x)))) ≫
              ((W'.v.vcomp (g.vcomp f)).naturality v.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) := by
          have hinv_pf : ((p.vcomp f).naturality v.toLoc).inv.toNatTrans.app (c b x).snd ≫
              ((p.vcomp f).naturality v.toLoc).hom.toNatTrans.app (c b x).snd = 𝟙 _ :=
            congrArg (fun m => m.toNatTrans.app (c b x).snd) ((p.vcomp f).naturality v.toLoc).inv_hom_id
          have hinv_t₀ : (t₀.2.inv.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
              (t₀.2.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ :=
            congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))) t₀.2.inv_hom_id
          rw [hc_iso b x, hR_iso_hom]
          erw [Category.assoc, Category.assoc, Category.assoc,
            ← Category.assoc (((p.vcomp f).naturality v.toLoc).inv.toNatTrans.app (c b x).snd),
            hinv_pf, Category.id_comp, ← CategoryTheory.Functor.map_comp, Category.assoc,
            ← CategoryTheory.Functor.map_comp, hinv_t₀, CategoryTheory.Functor.map_id,
            Category.comp_id, ← Category.assoc, ← hτ_LHS]
          exact hτ_nat.symm
        have hRHS_simp :
            ((c b' (W'.V.obj.map v x)).iso.hom ≫
              ((p.vcomp f).app ⟨b'⟩).toFunctor.map
                (eqToIso (udisc_eq (NatTrans.naturality_apply t₀.1.hom v x))).hom) ≫ R_iso.hom =
            ((τ.2.hom.as.app ⟨b'⟩).toNatTrans.app (ULift.up (Discrete.mk (W'.V.obj.map v x)))) ≫
              ((W'.v.vcomp (g.vcomp f)).naturality v.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) := by
          have hinv_t₀' : (t₀.2.inv.as.app ⟨b'⟩).toNatTrans.app (ULift.up (Discrete.mk (W'.V.obj.map v x))) ≫
              (t₀.2.hom.as.app ⟨b'⟩).toNatTrans.app (ULift.up (Discrete.mk (W'.V.obj.map v x))) = 𝟙 _ :=
            congrArg (fun m => (m.as.app ⟨b'⟩).toNatTrans.app (ULift.up (Discrete.mk (W'.V.obj.map v x)))) t₀.2.inv_hom_id
          have hf_t₀ :
              ((f.app ⟨b'⟩).toFunctor.map ((t₀.2.hom.as.app ⟨b'⟩).toNatTrans.app (ULift.up (Discrete.mk (W'.V.obj.map v x))))) ≫
                ((W'.v.vcomp (g.vcomp f)).naturality v.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
              ((p.vcomp f).app ⟨b'⟩).toFunctor.map
                  (eqToIso (udisc_eq (NatTrans.naturality_apply t₀.1.hom v x))).hom ≫
                R_iso.hom := by
            rw [hWgf_nat, hR_iso_hom]
            erw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
            have ht₀_nat' :
                ((t₀.2.hom.as.app ⟨b'⟩).toNatTrans.app (ULift.up (Discrete.mk (W'.V.obj.map v x)))) ≫
                  ((W'.v.vcomp g).naturality v.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
                (((HodgeAtoms.Stack.ofPresheafHom t₀.1.hom).vcomp p).naturality v.toLoc).hom.toNatTrans.app
                    (ULift.up (Discrete.mk x)) ≫
                  (Y.toSchPseudofunctor.map v.toLoc).toFunctor.map
                    ((t₀.2.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))) := ht₀_nat
            erw [ht₀_nat', ht₀_LHS, CategoryTheory.Functor.map_comp,
              CategoryTheory.Functor.map_comp]
            have hf_nat' :
                (f.app ⟨b'⟩).toFunctor.map
                    ((Y.toSchPseudofunctor.map v.toLoc).toFunctor.map
                      ((t₀.2.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) ≫
                  (f.naturality v.toLoc).hom.toNatTrans.app
                    ((g.app ⟨b⟩).toFunctor.obj ((W'.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) =
                (f.naturality v.toLoc).hom.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj (c b x).snd) ≫
                  (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                    ((f.app ⟨b⟩).toFunctor.map
                      ((t₀.2.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) := hf_nat
            refine (Category.assoc _ _ _).trans <|
              (congrArg (_ ≫ ·) hf_nat').trans <|
              (Category.assoc _ _ _).trans <|
              congrArg (_ ≫ ·) <|
              (Category.assoc _ _ _).symm.trans <|
              congrArg (· ≫ _) hpf_nat.symm
          rw [hc_iso b' (W'.V.obj.map v x)]
          erw [Category.assoc, Category.assoc, ← hf_t₀, ← Category.assoc ((f.app ⟨b'⟩).toFunctor.map _),
            ← CategoryTheory.Functor.map_comp, hinv_t₀', CategoryTheory.Functor.map_id, Category.id_comp]
          rfl
        exact hLHS_simp.trans hRHS_simp.symm }
  let χ : W'.V ⟶ U.V := ObjectProperty.homMk χ_nat
  have hχ_s : χ ≫ s.1 = τ.1 := by
    apply ObjectProperty.hom_ext
    ext b x
    obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (χ.hom.app b x)) (d := c b x)).1
      (R.pointOf_objOf _)
    exact hom_eq V.V.obj (T := b.unop) e.hom.fst
  have hχ_base : χ.hom ≫ R.toBase = t₀.1.hom := by
    ext b x
    obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (χ.hom.app b x)) (d := c b x)).1
      (R.pointOf_objOf _)
    exact hom_eq (yoneda.obj A) (T := b.unop) e.hom.snd
  let t_iso : @Iso ((ofAlgSpace W'.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace W'.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      ((HodgeAtoms.Stack.ofPresheafHom χ.hom).vcomp U.v)
      (W'.v.vcomp g) :=
    (Pseudofunctor.StrongTrans.associator
      (HodgeAtoms.Stack.ofPresheafHom χ.hom) q p).symm ≪≫
    Bicategory.whiskerRightIso
      (show HodgeAtoms.Stack.ofPresheafHom (χ.hom ≫ R.toBase) ≅
              HodgeAtoms.Stack.ofPresheafHom χ.hom ≫ HodgeAtoms.Stack.ofPresheafHom R.toBase from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} χ.hom R.toBase).symm p ≪≫
    eqToIso (congrArg (fun m => (HodgeAtoms.Stack.ofPresheafHom m).vcomp p)
      hχ_base) ≪≫
    t₀.2
  let t : (sectionPairPresheaf g U hY hZ).obj (op W') := ⟨χ, t_iso⟩
  refine ⟨t, ?_⟩
  have hpair_eq : ∀ {a b : (sectionPairPresheaf (g.vcomp f) V hX hZ).obj (op W')}
      (hφ : a.1 = b.1),
      (∀ (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
         (x : (ofAlgSpace W'.V).toSchPseudofunctor.obj T),
        (V.v.app T).toFunctor.map
            (eqToHom (congrArg (fun m : W'.V ⟶ V.V =>
              (ULift.up (Discrete.mk (m.hom.app T.as x.down.as)) :
                (ofAlgSpace V.V).toSchPseudofunctor.obj T)) hφ.symm)) ≫
          (a.2.hom.as.app T).toNatTrans.app x =
        (b.2.hom.as.app T).toNatTrans.app x) →
      a = b := by
    rintro ⟨φ₁, e₁⟩ ⟨φ₂, e₂⟩ hφ h
    dsimp only at hφ h
    subst hφ
    congr 1
    ext T x
    have hx := h T x
    erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at hx
    exact hx
  refine hpair_eq (a := etaleCompositeSectionPair f g hX hY hZ V U W' s t) (b := τ) hχ_s ?_
  intro T x
  rw [etaleCompositeSectionPair_snd_app]
  obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (χ.hom.app T.as x.down.as))
    (d := c T.as x.down.as)).1 (R.pointOf_objOf _)
  have ht_app :
      ((t.2.hom.as.app T).toNatTrans.app x) =
        (p.app T).toFunctor.map e.hom.snd ≫ (t₀.2.hom.as.app T).toNatTrans.app x := by
    have heq_t : ∀ {m₁ m₂ : W'.V.obj ⟶ yoneda.obj A} (hm : m₁ = m₂)
        (x : (ofAlgSpace W'.V).toSchPseudofunctor.obj T),
        ((@eqToIso ((ofAlgSpace W'.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.homCategory
              (F := (ofAlgSpace W'.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
            ((HodgeAtoms.Stack.ofPresheafHom m₁).vcomp p)
            ((HodgeAtoms.Stack.ofPresheafHom m₂).vcomp p)
            (congrArg (fun m : W'.V.obj ⟶ yoneda.obj A =>
              ((HodgeAtoms.Stack.ofPresheafHom m).vcomp p :
                (ofAlgSpace W'.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor))
              hm)).hom.as.app T).toNatTrans.app x =
          (p.app T).toFunctor.map (eqToHom (congrArg (fun m : W'.V.obj ⟶ yoneda.obj A =>
            (ULift.up (Discrete.mk (m.app T.as x.down.as)) :
              (schemeStack A).toSchPseudofunctor.obj T)) hm)) := by
      rintro m₁ _ rfl x
      erw [eqToIso_refl, eqToHom_refl, CategoryTheory.Functor.map_id]
      rfl
    have hcomp_t :
        ((t.2.hom.as.app T).toNatTrans.app x) =
          𝟙 _ ≫
          (p.app T).toFunctor.map
            (((CategoryTheory.Pseudofunctor.ofPresheafMapComp χ.hom R.toBase).inv.as.app T).toNatTrans.app x) ≫
          ((@eqToIso ((ofAlgSpace W'.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.homCategory
              (F := (ofAlgSpace W'.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
            ((HodgeAtoms.Stack.ofPresheafHom (χ.hom ≫ R.toBase)).vcomp p)
            ((HodgeAtoms.Stack.ofPresheafHom t₀.1.hom).vcomp p)
            (congrArg (fun m : W'.V.obj ⟶ yoneda.obj A =>
              ((HodgeAtoms.Stack.ofPresheafHom m).vcomp p :
                (ofAlgSpace W'.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor))
              hχ_base)).hom.as.app T).toNatTrans.app x ≫
          (t₀.2.hom.as.app T).toNatTrans.app x := rfl
    erw [hcomp_t, Category.id_comp, heq_t hχ_base x, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp]
    exact congrArg (· ≫ _) (congrArg (p.app T).toFunctor.map Discrete.hom_eq)
  rw [ht_app]
  erw [CategoryTheory.Functor.map_comp]
  have hs_at : (s.2.hom.as.app T).toNatTrans.app (ULift.up (Discrete.mk (t.1.hom.app T.as x.down.as))) =
      (R.objOf (χ.hom.app T.as x.down.as)).iso.hom :=
    hs_app_eq T (ULift.up (Discrete.mk (χ.hom.app T.as x.down.as)))
  erw [hs_at]
  have he_fst : eqToHom (congrArg (fun m : W'.V ⟶ V.V =>
      (ULift.up (Discrete.mk (m.hom.app T.as x.down.as)) :
        (ofAlgSpace V.V).toSchPseudofunctor.obj T)) hχ_s.symm) = e.inv.fst := Discrete.hom_eq
  erw [he_fst, ← Category.assoc]
  have hw := e.hom.w
  have hw' : (V.v.app T).toFunctor.map e.inv.fst ≫ (R.objOf (χ.hom.app T.as x.down.as)).iso.hom ≫
      ((p.vcomp f).app T).toFunctor.map e.hom.snd = (c T.as x.down.as).iso.hom := by
    rw [← hw, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      show e.inv.fst ≫ e.hom.fst = 𝟙 _ from congrArg (fun m => m.fst) e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← Category.assoc, Category.assoc ((V.v.app T).toFunctor.map e.inv.fst), hw']
  change ((τ.2.hom.as.app T).toNatTrans.app x ≫
      (f.app T).toFunctor.map ((t₀.2.inv.as.app T).toNatTrans.app x)) ≫
      (f.app T).toFunctor.map ((t₀.2.hom.as.app T).toNatTrans.app x) =
    (τ.2.hom.as.app T).toNatTrans.app x
  erw [Category.assoc, ← CategoryTheory.Functor.map_comp]
  have hinv : (t₀.2.inv.as.app T).toNatTrans.app x ≫ (t₀.2.hom.as.app T).toNatTrans.app x = 𝟙 _ := by
    have h := congrArg (fun m => (m.as.app T).toNatTrans.app x) t₀.2.inv_hom_id
    exact h
  erw [hinv, CategoryTheory.Functor.map_id, Category.comp_id]

end HodgeAtoms.Stack
