module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import StacksFrontier.CategoryTheory.DependentProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem fibreAut_square_aux {𝒞 : Type*} [CategoryTheory.Category 𝒞]
    {o0 o1 o2 o3 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o10' o11' o16 : 𝒞}
    {rnatH : o0 ⟶ o5} {Yμinv : o5 ⟶ o6} {anatI : o6 ⟶ o7} {anatH : o12 ⟶ o13}
    {YRx : o13 ⟶ o14} {rnatI' : o14 ⟶ o15} {rnatI : o10' ⟶ o11'}
    (h_e1 : o0 = o1) (h_e2 : o1 = o2) (h_eqRmap : o2 = o3) (h_eqT : o3 = o0)
    (h_eq5 : o5 = o5)
    (h_eqAass : o7 = o8) (h_eqAmap : o8 = o9) (h_eq3a : o9 = o10)
    (h_eq3b : o10 = o11) (h_eqF : o11 = o12)
    (h_eqAobj : o6 = o13) (h_eqAobj2 : o6 = o13)
    (h_eqhsnd : o14 = o10') (h_eq8 : o11' = o16) (h_eqBr : o15 = o16)
    (hAnat : anatI ≫ (eqToHom h_eqAass ≫ eqToHom h_eqAmap ≫ eqToHom h_eq3a ≫
        eqToHom h_eq3b ≫ eqToHom h_eqF) ≫ anatH = eqToHom h_eqAobj2)
    (hSuff : rnatI' ≫ eqToHom h_eqBr =
      eqToHom h_eqhsnd ≫ rnatI ≫ eqToHom h_eq8) :
    eqToHom h_e1 ≫ eqToHom h_e2 ≫ ((eqToHom h_eqRmap ≫ eqToHom h_eqT ≫ rnatH ≫
        Yμinv ≫ anatI ≫ eqToHom h_eqAass ≫ eqToHom h_eqAmap) ≫ eqToHom h_eq3a ≫
        eqToHom h_eq3b ≫ eqToHom h_eqF ≫ anatH ≫ YRx ≫ rnatI' ≫ eqToHom h_eqBr) =
      (rnatH ≫ eqToHom h_eq5 ≫ Yμinv ≫ eqToHom h_eqAobj ≫ YRx ≫
        eqToHom h_eqhsnd ≫ rnatI) ≫ eqToHom h_eq8 := by
  subst h_e1
  subst h_e2
  subst h_eqRmap
  subst h_eqAass
  subst h_eqAmap
  subst h_eq3a
  subst h_eq3b
  subst h_eqF
  subst h_eqAobj
  subst h_eqhsnd
  subst h_eq8
  subst h_eqBr
  simp only [eqToHom_refl, CategoryTheory.Category.id_comp,
    CategoryTheory.Category.comp_id] at hAnat hSuff ⊢
  simp only [← CategoryTheory.Category.assoc] at ⊢
  rw [CategoryTheory.Category.assoc (rnatH ≫ Yμinv) anatI anatH, hAnat, hSuff]
  simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]

private theorem fibreAut_mid_conj {Y : StackInGroupoids.{u}} {U A T V : Scheme.{u}}
    {s : U ⟶ A} {φ : T ⟶ A} {v : V ⟶ Limits.pullback s φ}
    {a : (schemeStack U).Hom Y} {r : (schemeStack T).Hom Y} {R : SpaceRep a r}
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : R.space.obj b) (w : b.unop ⟶ V)
    (hassocA : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b').symm
        ((u.unop ≫ w) ≫ v ≫ Limits.pullback.fst s φ) =
      ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
          (w ≫ v ≫ Limits.pullback.fst s φ)))
    (hmapObj : ((schemeStack V).toSchPseudofunctor.map u.toLoc).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b').symm (u.unop ≫ w))
    (hAobj : (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
        ⟨b'⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b').symm (u.unop ≫ w)) =
      (a.app ⟨b'⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b').symm
          ((u.unop ≫ w) ≫ v ≫ Limits.pullback.fst s φ)))
    (hfstmapx : (R.objOf (R.space.map u x)).fst =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b').symm
        ((u.unop ≫ w) ≫ v ≫ Limits.pullback.fst s φ))
    (hFstEq : (R.objOf (R.space.map u x)).fst =
      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a r u).obj (R.objOf x)).fst))
    (hfstx : (R.objOf x).fst =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
        (w ≫ v ≫ Limits.pullback.fst s φ)) :
    (a.naturality u.toLoc).inv.toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
          (w ≫ v ≫ Limits.pullback.fst s φ)) ≫
      (eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hassocA).symm ≫
        eqToHom (congrArg
          (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
            ⟨b'⟩).toFunctor.obj hmapObj) ≫
        eqToHom hAobj ≫
        eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hfstmapx).symm ≫
        eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hFstEq)) ≫
      (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst =
    eqToHom (congrArg
        ((a.app ⟨b⟩ ≫ Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj) hfstx.symm) := by
  have hB : (eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hassocA).symm ≫
        eqToHom (congrArg
          (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
            ⟨b'⟩).toFunctor.obj hmapObj) ≫
        eqToHom hAobj ≫
        eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hfstmapx).symm ≫
        eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hFstEq)) =
      eqToHom (congrArg
        ((schemeStack U).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨b'⟩).toFunctor.obj
        hfstx.symm) := by
    erw [CategoryTheory.eqToHom_trans_assoc,
      CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_trans_assoc,
      CategoryTheory.eqToHom_trans]
    rfl
  calc (a.naturality u.toLoc).inv.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)) ≫
        (eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hassocA).symm ≫
          eqToHom (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
              ⟨b'⟩).toFunctor.obj hmapObj) ≫
          eqToHom hAobj ≫
          eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hfstmapx).symm ≫
          eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hFstEq)) ≫
        (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst
      = (a.naturality u.toLoc).inv.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)) ≫
        eqToHom (congrArg
          ((schemeStack U).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨b'⟩).toFunctor.obj
          hfstx.symm) ≫
        (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst :=
      congrArg (fun g => (a.naturality u.toLoc).inv.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)) ≫ g ≫
        (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst) hB
    _ = ((a.naturality u.toLoc).inv.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)) ≫
        eqToHom (congrArg
          ((schemeStack U).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨b'⟩).toFunctor.obj
          hfstx.symm)) ≫
        (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst :=
      (CategoryTheory.Category.assoc _ _ _).symm
    _ = ((a.app ⟨b⟩ ≫ Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
          (eqToHom hfstx.symm) ≫
        (a.naturality u.toLoc).inv.toNatTrans.app (R.objOf x).fst) ≫
        (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst :=
      congrArg (· ≫ (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst)
        (((congrArg ((a.naturality u.toLoc).inv.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
              (w ≫ v ≫ Limits.pullback.fst s φ)) ≫ ·)
            (eqToHom_map
              ((schemeStack U).toSchPseudofunctor.map u.toLoc ≫ a.app ⟨b'⟩).toFunctor
              hfstx.symm).symm).trans
          ((a.naturality u.toLoc).inv.toNatTrans.naturality
            (eqToHom hfstx.symm)).symm))
    _ = eqToHom (congrArg
          ((a.app ⟨b⟩ ≫ Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
          hfstx.symm) := by
        rw [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
        erw [eqToHom_map]
        rw [CategoryTheory.Category.comp_id]


private theorem fibreAut_suffix_conj {Y : StackInGroupoids.{u}} {U A T V : Scheme.{u}}
    {s : U ⟶ A} {φ : T ⟶ A} {v : V ⟶ Limits.pullback s φ}
    {a : (schemeStack U).Hom Y} {r : (schemeStack T).Hom Y} {R : SpaceRep a r}
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : R.space.obj b) (w : b.unop ⟶ V)
    (hbridgeS : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a r u).obj (R.objOf x)).snd) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').symm
        ((u.unop ≫ w) ≫ v ≫ Limits.pullback.snd s φ))
    (hsndx : (R.objOf x).snd =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
        (w ≫ v ≫ Limits.pullback.snd s φ))
    (hassocT : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').symm
        ((u.unop ≫ w) ≫ v ≫ Limits.pullback.snd s φ) =
      ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
          (w ≫ v ≫ Limits.pullback.snd s φ))) :
    (r.naturality u.toLoc).inv.toNatTrans.app (R.objOf x).snd ≫
        eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hbridgeS) =
      eqToHom (congrArg ((r.app ⟨b⟩ ≫ Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj) hsndx) ≫
        (r.naturality u.toLoc).inv.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (w ≫ v ≫ Limits.pullback.snd s φ)) ≫
        eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hassocT.symm) := by
  have hBr : eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hbridgeS) =
      ((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ r.app ⟨b'⟩).toFunctor.map
          (eqToHom hsndx) ≫
        eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hassocT.symm) := by
    erw [eqToHom_map, CategoryTheory.eqToHom_trans]
    rfl
  calc (r.naturality u.toLoc).inv.toNatTrans.app (R.objOf x).snd ≫
        eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hbridgeS)
      = ((r.naturality u.toLoc).inv.toNatTrans.app (R.objOf x).snd ≫
        ((schemeStack T).toSchPseudofunctor.map u.toLoc ≫ r.app ⟨b'⟩).toFunctor.map
          (eqToHom hsndx)) ≫
        eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hassocT.symm) :=
      (congrArg ((r.naturality u.toLoc).inv.toNatTrans.app (R.objOf x).snd ≫ ·) hBr).trans
        (Category.assoc _ _ _).symm
    _ = ((r.app ⟨b⟩ ≫ Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
          (eqToHom hsndx) ≫
        (r.naturality u.toLoc).inv.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (w ≫ v ≫ Limits.pullback.snd s φ))) ≫
        eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hassocT.symm) :=
      congrArg (· ≫ eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hassocT.symm))
        ((r.naturality u.toLoc).inv.toNatTrans.naturality (eqToHom hsndx)).symm
    _ = _ := by
        erw [eqToHom_map]
        exact CategoryTheory.Category.assoc _ _ _


/-- Given an isomorphism between the two maps from `V` to `Y`, the pullback of
the representing space `R.space` along `ρ` and `v` is the pullback of the
automorphism scheme of `r` along `v ≫ snd`; the automorphism scheme map is
surjective, since the identity automorphism gives a section. -/
@[blueprint "generic_chart_fibre_aut_pullback_iso"]
theorem genericChartFibre_autPullbackIso (Y : StackInGroupoids.{u})
    (U A T : Scheme.{u}) (s : U ⟶ A) (φ : T ⟶ A)
    (a : StackInGroupoids.Hom (schemeStack U) Y)
    (r : StackInGroupoids.Hom (schemeStack T) Y)
    (R : SpaceRep a r)
    (ρ : R.space ⟶ yoneda.obj (Limits.pullback s φ : Scheme.{u}))
    (hρfst : ρ ≫ yoneda.map (Limits.pullback.fst s φ) = R.toSource)
    (hρsnd : ρ ≫ yoneda.map (Limits.pullback.snd s φ) = R.toBase)
    (V : Scheme.{u}) (v : V ⟶ (Limits.pullback s φ : Scheme.{u}))
    (μ : Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a)
      ((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r))
    (Rr : SpaceRep r r) (AutF : Scheme.{u}) (e : yoneda.obj AutF ≅ Rr.isomSpace) :
    Surjective (yoneda.preimage (e.hom ≫ Rr.isomToBase)) ∧
    ∃ iso : Limits.pullback ρ (yoneda.map v) ≅
        Limits.pullback (yoneda.map (yoneda.preimage (e.hom ≫ Rr.isomToBase)))
          (yoneda.map (v ≫ Limits.pullback.snd s φ)),
      iso.hom ≫ Limits.pullback.snd
          (yoneda.map (yoneda.preimage (e.hom ≫ Rr.isomToBase)))
          (yoneda.map (v ≫ Limits.pullback.snd s φ)) =
        Limits.pullback.snd ρ (yoneda.map v) := by
  classical
  -- The source projection of a represented point, in `objEquiv` form.
  have hsrc_gen : ∀ {G₂ : SchPseudofunctor.{u}} {U₂ T₂ : Scheme.{u}}
      {a₂ : (schemeStack U₂).toSchPseudofunctor.StrongTrans G₂}
      {t₂ : (schemeStack T₂).toSchPseudofunctor.StrongTrans G₂}
      (R₂ : SpaceRep a₂ t₂) {b : Scheme.{u}ᵒᵖ} (x : R₂.space.obj b),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U₂) b (R₂.objOf x).fst =
        R₂.toSource.app b x := by
    intro G₂ U₂ T₂ a₂ t₂ R₂ b x
    rw [R₂.toSource_app, R₂.objOf_eq]
  -- The base projection of a represented point, in `objEquiv` form.
  have hbase_gen : ∀ {F₂ G₂ : SchPseudofunctor.{u}} {f₂ : F₂.StrongTrans G₂}
      {T₂ : Scheme.{u}} {t₂ : (schemeStack T₂).toSchPseudofunctor.StrongTrans G₂}
      (R₂ : SpaceRep f₂ t₂) {b : Scheme.{u}ᵒᵖ} (x : R₂.space.obj b),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T₂) b (R₂.objOf x).snd =
        R₂.toBase.app b x := by
    intro F₂ G₂ f₂ T₂ t₂ R₂ b x
    exact (R₂.toBase_app b x).symm
  -- The source projection of the point attached to a categorical-pullback object.
  have hsrcPt_gen : ∀ {G₂ : SchPseudofunctor.{u}} {U₂ T₂ : Scheme.{u}}
      {a₂ : (schemeStack U₂).toSchPseudofunctor.StrongTrans G₂}
      {t₂ : (schemeStack T₂).toSchPseudofunctor.StrongTrans G₂}
      (R₂ : SpaceRep a₂ t₂) {b : Scheme.{u}ᵒᵖ}
      (c : Limits.CategoricalPullback (a₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor),
      R₂.toSource.app b (R₂.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U₂) b c.fst := by
    intro G₂ U₂ T₂ a₂ t₂ R₂ b c
    obtain ⟨δ⟩ := R₂.pointOf_eq_iff.1 (R₂.pointOf_objOf (R₂.pointOf c))
    rw [← hsrc_gen R₂ (R₂.pointOf c)]
    exact Pseudofunctor.ofPresheaf.eq_of_hom δ.hom.fst
  -- The base projection of the point attached to a categorical-pullback object.
  have hbasePt_gen : ∀ {F₂ G₂ : SchPseudofunctor.{u}} {f₂ : F₂.StrongTrans G₂}
      {T₂ : Scheme.{u}} {t₂ : (schemeStack T₂).toSchPseudofunctor.StrongTrans G₂}
      (R₂ : SpaceRep f₂ t₂) {b : Scheme.{u}ᵒᵖ}
      (c : Limits.CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor),
      R₂.toBase.app b (R₂.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T₂) b c.snd := by
    intro F₂ G₂ f₂ T₂ t₂ R₂ b c
    obtain ⟨δ⟩ := R₂.pointOf_eq_iff.1 (R₂.pointOf_objOf (R₂.pointOf c))
    rw [← hbase_gen R₂ (R₂.pointOf c)]
    exact Pseudofunctor.ofPresheaf.eq_of_hom δ.hom.snd
  -- The element of the relative isomorphism space attached to a point of `Rr.space`
  -- whose two projections agree.
  let eqElt : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b),
      Rr.toSource.app b y = Rr.toBase.app b y → Rr.isomSpace.obj b :=
    fun {b} y hy => yonedaEquiv (Limits.equalizer.lift (yonedaEquiv.symm y) (by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hy))
  have eqElt_ι : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b)
      (hy : Rr.toSource.app b y = Rr.toBase.app b y),
      (Limits.equalizer.ι Rr.toSource Rr.toBase).app b (eqElt y hy) = y := by
    intro b y hy
    show (Limits.equalizer.ι Rr.toSource Rr.toBase).app b
        (yonedaEquiv (Limits.equalizer.lift (yonedaEquiv.symm y) _)) = y
    rw [← yonedaEquiv_comp, Limits.equalizer.lift_ι]
    exact Equiv.apply_symm_apply _ _
  have eqElt_eq : ∀ {b : Scheme.{u}ᵒᵖ} (i : Rr.isomSpace.obj b)
      (hi : Rr.toSource.app b ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b i) =
        Rr.toBase.app b ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b i)),
      eqElt ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b i) hi = i := by
    intro b i hi
    have hιinj : Function.Injective
        ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b) :=
      injective_of_mono _
    apply hιinj
    exact eqElt_ι _ hi
  have eqElt_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (y : Rr.space.obj b)
      (hy : Rr.toSource.app b y = Rr.toBase.app b y),
      Rr.isomSpace.map u (eqElt y hy) =
        eqElt (Rr.space.map u y) (by
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy]) := by
    intro b b' u y hy
    have hιinj : Function.Injective
        ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b') :=
      injective_of_mono _
    apply hιinj
    show (Limits.equalizer.ι Rr.toSource Rr.toBase).app b'
        (Rr.isomSpace.map u (eqElt y hy)) =
      (Limits.equalizer.ι Rr.toSource Rr.toBase).app b'
        (eqElt (Rr.space.map u y) (by
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy]))
    rw [show (Limits.equalizer.ι Rr.toSource Rr.toBase).app b'
          (Rr.isomSpace.map u (eqElt y hy)) =
        Rr.space.map u ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (eqElt y hy))
      from NatTrans.naturality_apply _ u _]
    rw [eqElt_ι y hy,
      eqElt_ι (Rr.space.map u y) (by
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy])]
  have isomToBase_eqElt : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b)
      (hy : Rr.toSource.app b y = Rr.toBase.app b y),
      Rr.isomToBase.app b (eqElt y hy) = Rr.toBase.app b y := by
    intro b y hy
    rw [Rr.isomToBase_eq]
    show Rr.toBase.app b
        ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (eqElt y hy)) =
      Rr.toBase.app b y
    rw [eqElt_ι y hy]
  have isomToBase_app : ∀ {b : Scheme.{u}ᵒᵖ} (i : Rr.isomSpace.obj b),
      Rr.isomToBase.app b i =
        Rr.toBase.app b ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b i) := by
    intro b i
    rw [Rr.isomToBase_eq]
    show Rr.toBase.app b ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b i) =
      Rr.toBase.app b ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b i)
    exact Eq.refl _
  -- The isomorphism of stacks `Y` attached to `μ` at a `V`-point.
  let μiso : ∀ {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ V),
      (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) ≅
        (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) :=
    fun {b} w => by
      have := Y.isGroupoid_obj ⟨b⟩
      exact asIso ((μ.app ⟨b⟩).toNatTrans.app _)
  have μiso_hom : ∀ {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ V), (μiso w).hom =
      (μ.app ⟨b⟩).toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) := by
    intro b w
    exact asIso_hom _
  have hAobj : ∀ {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ V),
      (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) =
        (a.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)) := by
    intro b w
    show (a.app ⟨b⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) = _
    simp only [HodgeAtoms.Stack.schemeStackMap_app_obj_point]
  have hRobj : ∀ {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ V),
      (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) =
        (r.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (w ≫ v ≫ Limits.pullback.snd s φ)) := by
    intro b w
    show (r.app ⟨b⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) = _
    simp only [HodgeAtoms.Stack.schemeStackMap_app_obj_point]
  -- Restriction of a scheme-stack point along a morphism of test schemes.
  have hmapObj : ∀ {S : Scheme.{u}} {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (ψ : b.unop ⟶ S),
      ((schemeStack S).toSchPseudofunctor.map u.toLoc).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm ψ) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b').symm (u.unop ≫ ψ) := by
    intro S b b' u ψ
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b').injective
    rw [Equiv.apply_symm_apply]
    exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj u.toLoc _
  set fAutSch : AutF ⟶ T := yoneda.preimage (e.hom ≫ Rr.isomToBase) with hfAutSch
  -- The two components of a point of the pullback along `ρ` and `v`.
  have hρ_point : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V),
      ρ.app b x = (yoneda.map v).app b w →
        R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ ∧
          R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ := by
    intro b x w hx
    have hfst : (ρ.app b x) ≫ Limits.pullback.fst s φ =
        R.toSource.app b x := by
      have h := types_congr_hom (NatTrans.congr_app hρfst b) x
      simpa using h
    have hsnd : (ρ.app b x) ≫ Limits.pullback.snd s φ =
        R.toBase.app b x := by
      have h := types_congr_hom (NatTrans.congr_app hρsnd b) x
      simpa using h
    constructor
    · rw [← hfst, hx]
      simp [Category.assoc]
    · rw [← hsnd, hx]
      simp [Category.assoc]
  -- Surjectivity of `fAutSch`: the identity automorphism gives a section.
  have hsurj : Surjective fAutSch := by
    let cId : Limits.CategoricalPullback (r.app ⟨Opposite.op T⟩).toFunctor
        (r.app ⟨Opposite.op T⟩).toFunctor :=
      ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (Opposite.op T)).symm (𝟙 T),
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (Opposite.op T)).symm (𝟙 T),
        Iso.refl _⟩
    have hIdEq : Rr.toSource.app (Opposite.op T) (Rr.pointOf cId) =
        Rr.toBase.app (Opposite.op T) (Rr.pointOf cId) := by
      rw [hsrcPt_gen Rr cId, hbasePt_gen Rr cId]
    let iId : Rr.isomSpace.obj (Opposite.op T) := eqElt (Rr.pointOf cId) hIdEq
    let gSch : T ⟶ AutF :=
      yoneda.preimage (yonedaEquiv.symm iId ≫ e.inv)
    have hgsec : gSch ≫ fAutSch = 𝟙 T := by
      apply Functor.Faithful.map_injective (F := yoneda)
      rw [yoneda.map_id, yoneda.map_comp, hfAutSch]
      simp only [Functor.map_preimage]
      rw [show yoneda.map gSch = yonedaEquiv.symm iId ≫ e.inv from
        Functor.map_preimage yoneda _]
      rw [Category.assoc (yonedaEquiv.symm iId) e.inv (e.hom ≫ Rr.isomToBase),
        ← Category.assoc e.inv e.hom Rr.isomToBase, Iso.inv_hom_id, Category.id_comp]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yoneda.map_id,
        yonedaEquiv_yoneda_map]
      show Rr.isomToBase.app (Opposite.op T) iId = 𝟙 T
      rw [isomToBase_eqElt (Rr.pointOf cId) hIdEq]
      rw [hbasePt_gen Rr cId]
      exact Equiv.apply_symm_apply _ _
    refine ⟨fun tpt => ⟨gSch tpt, ?_⟩⟩
    have h := congrFun (congrArg (fun φ : T ⟶ T => (φ : T → T)) hgsec) tpt
    simpa using h
  -- A represented point whose source projection is `ψ` has first component the
  -- scheme-stack point of `ψ`.
  have hfstObj_gen : ∀ {G₂ : SchPseudofunctor.{u}} {U₂ T₂ : Scheme.{u}}
      {a₂ : (schemeStack U₂).toSchPseudofunctor.StrongTrans G₂}
      {t₂ : (schemeStack T₂).toSchPseudofunctor.StrongTrans G₂}
      (R₂ : SpaceRep a₂ t₂) {b : Scheme.{u}ᵒᵖ} (x : R₂.space.obj b)
      (ψ : b.unop ⟶ U₂), R₂.toSource.app b x = ψ →
      (R₂.objOf x).fst =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U₂) b).symm ψ := by
    intro G₂ U₂ T₂ a₂ t₂ R₂ b x ψ hx
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U₂) b).injective
    rw [hsrc_gen R₂ x, hx, Equiv.apply_symm_apply]
  have hsndObj_gen : ∀ {F₂ G₂ : SchPseudofunctor.{u}} {f₂ : F₂.StrongTrans G₂}
      {T₂ : Scheme.{u}} {t₂ : (schemeStack T₂).toSchPseudofunctor.StrongTrans G₂}
      (R₂ : SpaceRep f₂ t₂) {b : Scheme.{u}ᵒᵖ} (x : R₂.space.obj b)
      (ψ : b.unop ⟶ T₂), R₂.toBase.app b x = ψ →
      (R₂.objOf x).snd =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T₂) b).symm ψ := by
    intro F₂ G₂ f₂ T₂ t₂ R₂ b x ψ hx
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T₂) b).injective
    rw [hbase_gen R₂ x, hx, Equiv.apply_symm_apply]
  -- The comparison isomorphism of a represented point, transported to the points
  -- determined by `w`.
  let αisoOf : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      (a.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)) ≅
        (r.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (w ≫ v ≫ Limits.pullback.snd s φ)) :=
    fun {b} x w hf hg =>
      (eqToIso (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstObj_gen R x _ hf))).symm ≪≫
        (R.objOf x).iso ≪≫
          eqToIso (congrArg (r.app ⟨b⟩).toFunctor.obj (hsndObj_gen R x _ hg))
  have αisoOf_hom : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      (αisoOf x w hf hg).hom =
        eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstObj_gen R x _ hf)).symm ≫
          (R.objOf x).iso.hom ≫
            eqToHom (congrArg (r.app ⟨b⟩).toFunctor.obj (hsndObj_gen R x _ hg)) := by
    intro b x w hf hg
    show ((eqToIso (congrArg (a.app ⟨b⟩).toFunctor.obj (hfstObj_gen R x _ hf))).symm ≪≫
        (R.objOf x).iso ≪≫
          eqToIso (congrArg (r.app ⟨b⟩).toFunctor.obj (hsndObj_gen R x _ hg))).hom = _
    simp [Iso.trans_hom, eqToIso]
  -- The automorphism attached to a represented point, via `μ` inverted.
  let βisoOf : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      (r.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (w ≫ v ≫ Limits.pullback.snd s φ)) ≅
        (r.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (w ≫ v ≫ Limits.pullback.snd s φ)) :=
    fun {b} x w hf hg =>
      (eqToIso (hRobj w)).symm ≪≫ (μiso w).symm ≪≫ eqToIso (hAobj w) ≪≫
        αisoOf x w hf hg
  have βisoOf_hom : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      (βisoOf x w hf hg).hom =
        eqToHom (hRobj w).symm ≫ (μiso w).inv ≫ eqToHom (hAobj w) ≫
          (αisoOf x w hf hg).hom := by
    intro b x w hf hg
    show (((eqToIso (hRobj w)).symm ≪≫ (μiso w).symm ≪≫ eqToIso (hAobj w) ≪≫
        αisoOf x w hf hg)).hom = _
    simp [Iso.trans_hom, Iso.symm_hom, eqToIso]
  -- The automorphism of a point of `Rr.space` over `T`, transported to `w`.
  let βisoOf' : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      (r.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (w ≫ v ≫ Limits.pullback.snd s φ)) ≅
        (r.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (w ≫ v ≫ Limits.pullback.snd s φ)) :=
    fun {b} y w hs hb =>
      (eqToIso (congrArg (r.app ⟨b⟩).toFunctor.obj (hfstObj_gen Rr y _ hs))).symm ≪≫
        (Rr.objOf y).iso ≪≫
          eqToIso (congrArg (r.app ⟨b⟩).toFunctor.obj (hsndObj_gen Rr y _ hb))
  have βisoOf'_hom : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      (βisoOf' y w hs hb).hom =
        eqToHom (congrArg (r.app ⟨b⟩).toFunctor.obj (hfstObj_gen Rr y _ hs)).symm ≫
          (Rr.objOf y).iso.hom ≫
            eqToHom (congrArg (r.app ⟨b⟩).toFunctor.obj (hsndObj_gen Rr y _ hb)) := by
    intro b y w hs hb
    show ((eqToIso (congrArg (r.app ⟨b⟩).toFunctor.obj (hfstObj_gen Rr y _ hs))).symm ≪≫
        (Rr.objOf y).iso ≪≫
          eqToIso (congrArg (r.app ⟨b⟩).toFunctor.obj (hsndObj_gen Rr y _ hb))).hom = _
    simp [Iso.trans_hom, eqToIso]
  -- The comparison isomorphism reconstructed from an automorphism, via `μ`.
  let αisoOf' : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      (a.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)) ≅
        (r.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (w ≫ v ≫ Limits.pullback.snd s φ)) :=
    fun {b} y w hs hb =>
      (eqToIso (hAobj w)).symm ≪≫ μiso w ≪≫ eqToIso (hRobj w) ≪≫ βisoOf' y w hs hb
  have αisoOf'_hom : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      (αisoOf' y w hs hb).hom =
        eqToHom (hAobj w).symm ≫ (μiso w).hom ≫ eqToHom (hRobj w) ≫
          (βisoOf' y w hs hb).hom := by
    intro b y w hs hb
    show (((eqToIso (hAobj w)).symm ≪≫ μiso w ≪≫ eqToIso (hRobj w) ≪≫
        βisoOf' y w hs hb)).hom = _
    simp [Iso.trans_hom, eqToIso]
  -- The automorphism object of a represented point and its point of `Rr.space`.
  let cAutoOf : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      Limits.CategoricalPullback (r.app ⟨b⟩).toFunctor (r.app ⟨b⟩).toFunctor :=
    fun {b} x w hf hg =>
      ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
          (w ≫ v ≫ Limits.pullback.snd s φ),
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
          (w ≫ v ≫ Limits.pullback.snd s φ),
        βisoOf x w hf hg⟩
  let yAutoOf : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      Rr.space.obj b :=
    fun {b} x w hf hg => Rr.pointOf (cAutoOf x w hf hg)
  have hyAuto_src : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      Rr.toSource.app b (yAutoOf x w hf hg) =
        w ≫ v ≫ Limits.pullback.snd s φ := by
    intro b x w hf hg
    show Rr.toSource.app b (Rr.pointOf (cAutoOf x w hf hg)) = _
    rw [hsrcPt_gen Rr (cAutoOf x w hf hg)]
    exact Equiv.apply_symm_apply _ _
  have hyAuto_base : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      Rr.toBase.app b (yAutoOf x w hf hg) =
        w ≫ v ≫ Limits.pullback.snd s φ := by
    intro b x w hf hg
    show Rr.toBase.app b (Rr.pointOf (cAutoOf x w hf hg)) = _
    rw [hbasePt_gen Rr (cAutoOf x w hf hg)]
    exact Equiv.apply_symm_apply _ _
  let iAutoOf : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      Rr.isomSpace.obj b :=
    fun {b} x w hf hg => eqElt (yAutoOf x w hf hg) (by
      rw [hyAuto_src x w hf hg, hyAuto_base x w hf hg])
  let zAutoOf : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      b.unop ⟶ AutF :=
    fun {b} x w hf hg => e.inv.app b (iAutoOf x w hf hg)
  have hzAuto_cond : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      (yoneda.map fAutSch).app b (zAutoOf x w hf hg) =
        (yoneda.map (v ≫ Limits.pullback.snd s φ)).app b w := by
    intro b x w hf hg
    calc (yoneda.map fAutSch).app b (zAutoOf x w hf hg)
        = Rr.isomToBase.app b (iAutoOf x w hf hg) := by
          show (yoneda.map fAutSch).app b (e.inv.app b (iAutoOf x w hf hg)) = _
          rw [hfAutSch, Functor.map_preimage]
          show Rr.isomToBase.app b (e.hom.app b (e.inv.app b (iAutoOf x w hf hg))) = _
          have hi : e.hom.app b (e.inv.app b (iAutoOf x w hf hg)) =
              iAutoOf x w hf hg := by simp
          rw [hi]
      _ = Rr.toBase.app b (yAutoOf x w hf hg) :=
          isomToBase_eqElt (yAutoOf x w hf hg) (by
            rw [hyAuto_src x w hf hg, hyAuto_base x w hf hg])
      _ = w ≫ v ≫ Limits.pullback.snd s φ := hyAuto_base x w hf hg
      _ = (yoneda.map (v ≫ Limits.pullback.snd s φ)).app b w := by simp
  -- The base projection of an automorphism point lying over `w`.
  have hbase_of_cond : ∀ {b : Scheme.{u}ᵒᵖ} (z : b.unop ⟶ AutF) (w : b.unop ⟶ V),
      (yoneda.map fAutSch).app b z =
          (yoneda.map (v ≫ Limits.pullback.snd s φ)).app b w →
        Rr.toBase.app b
            ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b z)) =
          w ≫ v ≫ Limits.pullback.snd s φ := by
    intro b z w hz
    calc Rr.toBase.app b
            ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b z))
        = Rr.isomToBase.app b (e.hom.app b z) := (isomToBase_app _).symm
      _ = (yoneda.map fAutSch).app b z := by
          rw [hfAutSch, Functor.map_preimage]
          exact Eq.refl _
      _ = (yoneda.map (v ≫ Limits.pullback.snd s φ)).app b w := hz
      _ = w ≫ v ≫ Limits.pullback.snd s φ := by simp
  -- The represented point of `R.space` reconstructed from an automorphism point.
  let cBackOf : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      Limits.CategoricalPullback (a.app ⟨b⟩).toFunctor (r.app ⟨b⟩).toFunctor :=
    fun {b} y w hs hb =>
      ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
          (w ≫ v ≫ Limits.pullback.fst s φ),
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
          (w ≫ v ≫ Limits.pullback.snd s φ),
        αisoOf' y w hs hb⟩
  let xBackOf : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      R.space.obj b :=
    fun {b} y w hs hb => R.pointOf (cBackOf y w hs hb)
  have hxBack_src : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      R.toSource.app b (xBackOf y w hs hb) =
        w ≫ v ≫ Limits.pullback.fst s φ := by
    intro b y w hs hb
    show R.toSource.app b (R.pointOf (cBackOf y w hs hb)) = _
    rw [hsrcPt_gen R (cBackOf y w hs hb)]
    exact Equiv.apply_symm_apply _ _
  have hxBack_base : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      R.toBase.app b (xBackOf y w hs hb) =
        w ≫ v ≫ Limits.pullback.snd s φ := by
    intro b y w hs hb
    show R.toBase.app b (R.pointOf (cBackOf y w hs hb)) = _
    rw [hbasePt_gen R (cBackOf y w hs hb)]
    exact Equiv.apply_symm_apply _ _
  have hxBack_cond : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      ρ.app b (xBackOf y w hs hb) = (yoneda.map v).app b w := by
    intro b y w hs hb
    apply Limits.pullback.hom_ext
    · have h1 : (ρ.app b (xBackOf y w hs hb)) ≫ Limits.pullback.fst s φ =
          R.toSource.app b (xBackOf y w hs hb) := by
        have h := types_congr_hom (NatTrans.congr_app hρfst b) (xBackOf y w hs hb)
        simpa using h
      rw [h1, hxBack_src y w hs hb]
      simp [Category.assoc]
    · have h1 : (ρ.app b (xBackOf y w hs hb)) ≫ Limits.pullback.snd s φ =
          R.toBase.app b (xBackOf y w hs hb) := by
        have h := types_congr_hom (NatTrans.congr_app hρsnd b) (xBackOf y w hs hb)
        simpa using h
      rw [h1, hxBack_base y w hs hb]
      simp [Category.assoc]
  -- Any morphism in a scheme-stack fibre is the `eqToHom` of any equality of
  -- its endpoints.
  have hom_eq_eqToHom : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {s₁ s₂ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (h : s₁ = s₂)
      (φ : s₁ ⟶ s₂), φ = eqToHom h := by
    intro S b s₁ s₂ h φ
    have hsub : ∀ {α : Type u} {a b' : ULift.{u + 1} (Discrete α)}
        (h₁ h₂ : a ⟶ b'), h₁ = h₂ := by
      intro α a b' h₁ h₂
      rcases h₁ with ⟨h₁⟩
      rcases h₂ with ⟨h₂⟩
      rfl
    exact hsub φ (eqToHom h)
  -- The forward point map of the pullback isomorphism.
  let fwd : ∀ {b : Scheme.{u}ᵒᵖ},
      (Limits.pullback ρ (yoneda.map v)).obj b →
        (Limits.pullback (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))).obj b :=
    fun {b} p => Stacks.CategoryTheory.Presheaf.pullbackElt _ _
      (zAutoOf ((Limits.pullback.fst ρ (yoneda.map v)).app b p)
        ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
        (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
        (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2)
      ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
      (hzAuto_cond _ _
        (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
        (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2)
  -- The backward point map of the pullback isomorphism.
  let bwd : ∀ {b : Scheme.{u}ᵒᵖ},
      (Limits.pullback (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))).obj b →
        (Limits.pullback ρ (yoneda.map v)).obj b :=
    fun {b} q =>
      let z := (Limits.pullback.fst (yoneda.map fAutSch)
        (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q
      let w := (Limits.pullback.snd (yoneda.map fAutSch)
        (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q
      let y := (Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b z)
      let hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ :=
        hbase_of_cond z w (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q)
      let hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ :=
        (Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b z)).trans hb
      Stacks.CategoryTheory.Presheaf.pullbackElt _ _ (xBackOf y w hs hb) w (hxBack_cond y w hs hb)
  have fwd_fst : ∀ {b : Scheme.{u}ᵒᵖ} (p : (Limits.pullback ρ (yoneda.map v)).obj b),
      (Limits.pullback.fst (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b (fwd p) =
        zAutoOf ((Limits.pullback.fst ρ (yoneda.map v)).app b p)
          ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
          (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
          (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2 := by
    intro b p
    exact Stacks.CategoryTheory.Presheaf.pullbackElt_fst _ _ _ _ _
  have fwd_snd : ∀ {b : Scheme.{u}ᵒᵖ} (p : (Limits.pullback ρ (yoneda.map v)).obj b),
      (Limits.pullback.snd (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b (fwd p) =
        (Limits.pullback.snd ρ (yoneda.map v)).app b p := by
    intro b p
    exact Stacks.CategoryTheory.Presheaf.pullbackElt_snd _ _ _ _ _
  have bwd_snd : ∀ {b : Scheme.{u}ᵒᵖ}
      (q : (Limits.pullback (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))).obj b),
      (Limits.pullback.snd ρ (yoneda.map v)).app b (bwd q) =
        (Limits.pullback.snd (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q := by
    intro b q
    exact Stacks.CategoryTheory.Presheaf.pullbackElt_snd _ _ _ _ _
  have bwd_fst : ∀ {b : Scheme.{u}ᵒᵖ}
      (q : (Limits.pullback (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))).obj b),
      (Limits.pullback.fst ρ (yoneda.map v)).app b (bwd q) =
        xBackOf ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b
            (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch)
              (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q)))
          ((Limits.pullback.snd (yoneda.map fAutSch)
              (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q)
          ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b
              (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch)
                (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans
            (hbase_of_cond _ _
              (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q)))
          (hbase_of_cond _ _
            (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q)) := by
    intro b q
    exact Stacks.CategoryTheory.Presheaf.pullbackElt_fst _ _ _ _ _
  -- The automorphism reconstructed from the forward automorphism is the
  -- forward automorphism.
  have hβRT : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      βisoOf' (yAutoOf x w hf hg) w (hyAuto_src x w hf hg)
          (hyAuto_base x w hf hg) =
        βisoOf x w hf hg := by
    intro b x w hf hg
    apply Iso.ext
    rw [βisoOf'_hom (yAutoOf x w hf hg) w (hyAuto_src x w hf hg)
      (hyAuto_base x w hf hg)]
    obtain ⟨δ⟩ := Rr.pointOf_eq_iff.1 (Rr.pointOf_objOf (yAutoOf x w hf hg))
    have hδfst : δ.hom.fst =
        eqToHom (hfstObj_gen Rr (yAutoOf x w hf hg) _ (hyAuto_src x w hf hg)) :=
      hom_eq_eqToHom _ _
    have hδsnd : δ.hom.snd =
        eqToHom (hsndObj_gen Rr (yAutoOf x w hf hg) _ (hyAuto_base x w hf hg)) :=
      hom_eq_eqToHom _ _
    have hδw := δ.hom.w
    rw [hδfst, hδsnd, eqToHom_map, eqToHom_map] at hδw
    rw [← hδw]
    simp [Category.assoc, eqToHom_trans]
    exact Eq.refl _
  -- The automorphism extracted from the reconstructed point is the original.
  have hβ : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      βisoOf (xBackOf y w hs hb) w (hxBack_src y w hs hb)
          (hxBack_base y w hs hb) =
        βisoOf' y w hs hb := by
    intro b y w hs hb
    apply Iso.ext
    rw [βisoOf_hom (xBackOf y w hs hb) w (hxBack_src y w hs hb)
        (hxBack_base y w hs hb),
      αisoOf_hom (xBackOf y w hs hb) w (hxBack_src y w hs hb)
        (hxBack_base y w hs hb)]
    obtain ⟨δ⟩ := R.pointOf_eq_iff.1 (R.pointOf_objOf (xBackOf y w hs hb))
    have hδfst : δ.hom.fst =
        eqToHom (hfstObj_gen R (xBackOf y w hs hb) _ (hxBack_src y w hs hb)) :=
      hom_eq_eqToHom _ _
    have hδsnd : δ.hom.snd =
        eqToHom (hsndObj_gen R (xBackOf y w hs hb) _ (hxBack_base y w hs hb)) :=
      hom_eq_eqToHom _ _
    have hδw := δ.hom.w
    rw [hδfst, hδsnd, eqToHom_map, eqToHom_map] at hδw
    rw [← hδw, αisoOf'_hom y w hs hb]
    simp [Category.assoc, eqToHom_trans]
  -- Round trip on `R.space` points.
  have hxBackRT : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      xBackOf (yAutoOf x w hf hg) w (hyAuto_src x w hf hg)
          (hyAuto_base x w hf hg) =
        x := by
    intro b x w hf hg
    calc xBackOf (yAutoOf x w hf hg) w (hyAuto_src x w hf hg)
            (hyAuto_base x w hf hg)
        = R.pointOf (R.objOf x) :=
          R.pointOf_eq_iff.2 ⟨Limits.CategoricalPullback.mkIso
            (eqToIso (hfstObj_gen R x _ hf).symm)
            (eqToIso (hsndObj_gen R x _ hg).symm) (by
              show (a.app ⟨b⟩).toFunctor.map
                    (eqToIso (hfstObj_gen R x _ hf).symm).hom ≫ (R.objOf x).iso.hom =
                  (αisoOf' (yAutoOf x w hf hg) w (hyAuto_src x w hf hg)
                    (hyAuto_base x w hf hg)).hom ≫
                    (r.app ⟨b⟩).toFunctor.map
                      (eqToIso (hsndObj_gen R x _ hg).symm).hom
              have hmapL : (a.app ⟨b⟩).toFunctor.map
                    (eqToIso (hfstObj_gen R x _ hf).symm).hom =
                  eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
                    (hfstObj_gen R x _ hf).symm) :=
                eqToHom_map (a.app ⟨b⟩).toFunctor (hfstObj_gen R x _ hf).symm
              have hmapR : (r.app ⟨b⟩).toFunctor.map
                    (eqToIso (hsndObj_gen R x _ hg).symm).hom =
                  eqToHom (congrArg (r.app ⟨b⟩).toFunctor.obj
                    (hsndObj_gen R x _ hg).symm) :=
                eqToHom_map (r.app ⟨b⟩).toFunctor (hsndObj_gen R x _ hg).symm
              rw [hmapL, hmapR, αisoOf'_hom (yAutoOf x w hf hg) w
                  (hyAuto_src x w hf hg) (hyAuto_base x w hf hg), hβRT x w hf hg,
                βisoOf_hom x w hf hg, αisoOf_hom x w hf hg]
              simp [Category.assoc, eqToHom_trans])⟩
      _ = x := R.pointOf_objOf x
  -- Round trip on `Rr.space` points.
  have hyAutoRT : ∀ {b : Scheme.{u}ᵒᵖ} (y : Rr.space.obj b) (w : b.unop ⟶ V)
      (hs : Rr.toSource.app b y = w ≫ v ≫ Limits.pullback.snd s φ)
      (hb : Rr.toBase.app b y = w ≫ v ≫ Limits.pullback.snd s φ),
      yAutoOf (xBackOf y w hs hb) w (hxBack_src y w hs hb)
          (hxBack_base y w hs hb) =
        y := by
    intro b y w hs hb
    calc yAutoOf (xBackOf y w hs hb) w (hxBack_src y w hs hb)
            (hxBack_base y w hs hb)
        = Rr.pointOf (Rr.objOf y) :=
          Rr.pointOf_eq_iff.2 ⟨Limits.CategoricalPullback.mkIso
            (eqToIso (hfstObj_gen Rr y _ hs).symm)
            (eqToIso (hsndObj_gen Rr y _ hb).symm) (by
              show (r.app ⟨b⟩).toFunctor.map
                    (eqToIso (hfstObj_gen Rr y _ hs).symm).hom ≫ (Rr.objOf y).iso.hom =
                  (βisoOf (xBackOf y w hs hb) w (hxBack_src y w hs hb)
                    (hxBack_base y w hs hb)).hom ≫
                    (r.app ⟨b⟩).toFunctor.map
                      (eqToIso (hsndObj_gen Rr y _ hb).symm).hom
              have hmapL : (r.app ⟨b⟩).toFunctor.map
                    (eqToIso (hfstObj_gen Rr y _ hs).symm).hom =
                  eqToHom (congrArg (r.app ⟨b⟩).toFunctor.obj
                    (hfstObj_gen Rr y _ hs).symm) :=
                eqToHom_map (r.app ⟨b⟩).toFunctor (hfstObj_gen Rr y _ hs).symm
              have hmapR : (r.app ⟨b⟩).toFunctor.map
                    (eqToIso (hsndObj_gen Rr y _ hb).symm).hom =
                  eqToHom (congrArg (r.app ⟨b⟩).toFunctor.obj
                    (hsndObj_gen Rr y _ hb).symm) :=
                eqToHom_map (r.app ⟨b⟩).toFunctor (hsndObj_gen Rr y _ hb).symm
              rw [hmapL, hmapR, hβ y w hs hb, βisoOf'_hom y w hs hb]
              simp [Category.assoc, eqToHom_trans])⟩
      _ = y := Rr.pointOf_objOf y
  -- Round trip from the left pullback.
  have hRT1 : ∀ {b : Scheme.{u}ᵒᵖ} (p : (Limits.pullback ρ (yoneda.map v)).obj b),
      bwd (fwd p) = p := by
    intro b p
    apply Stacks.CategoryTheory.Presheaf.pullbackElt_ext
    · calc (Limits.pullback.fst ρ (yoneda.map v)).app b (bwd (fwd p))
          = xBackOf (yAutoOf ((Limits.pullback.fst ρ (yoneda.map v)).app b p)
              ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
              (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
              (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2)
            ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
            (hyAuto_src ((Limits.pullback.fst ρ (yoneda.map v)).app b p) ((Limits.pullback.snd ρ (yoneda.map v)).app b p) (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1 (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2) (hyAuto_base ((Limits.pullback.fst ρ (yoneda.map v)).app b p) ((Limits.pullback.snd ρ (yoneda.map v)).app b p) (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1 (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2) := by
            have hA : (Limits.equalizer.ι Rr.toSource Rr.toBase).app b
                  (e.hom.app b (zAutoOf ((Limits.pullback.fst ρ (yoneda.map v)).app b p)
                    ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
                    (hρ_point _ _
                      (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
                    (hρ_point _ _
                      (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2)) =
                yAutoOf ((Limits.pullback.fst ρ (yoneda.map v)).app b p)
                  ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
                  (hρ_point _ _
                    (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
                  (hρ_point _ _
                    (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2 := by
              show (Limits.equalizer.ι Rr.toSource Rr.toBase).app b
                  (e.hom.app b (e.inv.app b (iAutoOf
                    ((Limits.pullback.fst ρ (yoneda.map v)).app b p)
                    ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
                    (hρ_point _ _
                      (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
                    (hρ_point _ _
                      (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2))) = _
              have hi : e.hom.app b (e.inv.app b (iAutoOf
                    ((Limits.pullback.fst ρ (yoneda.map v)).app b p)
                    ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
                    (hρ_point _ _
                      (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
                    (hρ_point _ _
                      (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2)) =
                  iAutoOf ((Limits.pullback.fst ρ (yoneda.map v)).app b p)
                    ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
                    (hρ_point _ _
                      (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
                    (hρ_point _ _
                      (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2 := by
                simp
              rw [hi]
              have hEqAuto : Rr.toSource.app b
                    (yAutoOf ((Limits.pullback.fst ρ (yoneda.map v)).app b p)
                      ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
                      (hρ_point _ _
                        (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
                      (hρ_point _ _
                        (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2) =
                  Rr.toBase.app b
                    (yAutoOf ((Limits.pullback.fst ρ (yoneda.map v)).app b p)
                      ((Limits.pullback.snd ρ (yoneda.map v)).app b p)
                      (hρ_point _ _
                        (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1
                      (hρ_point _ _
                        (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2) :=
                (hyAuto_src ((Limits.pullback.fst ρ (yoneda.map v)).app b p) ((Limits.pullback.snd ρ (yoneda.map v)).app b p) (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1 (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2).trans (hyAuto_base ((Limits.pullback.fst ρ (yoneda.map v)).app b p) ((Limits.pullback.snd ρ (yoneda.map v)).app b p) (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1 (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2).symm
              exact eqElt_ι _ hEqAuto
            simp only [bwd_fst, fwd_fst, fwd_snd, hA]
        _ = (Limits.pullback.fst ρ (yoneda.map v)).app b p :=
            hxBackRT ((Limits.pullback.fst ρ (yoneda.map v)).app b p) ((Limits.pullback.snd ρ (yoneda.map v)).app b p) (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).1 (hρ_point _ _ (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p)).2
    · rw [bwd_snd, fwd_snd]
  -- Round trip from the right pullback.
  have hRT2 : ∀ {b : Scheme.{u}ᵒᵖ}
      (q : (Limits.pullback (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))).obj b),
      fwd (bwd q) = q := by
    intro b q
    apply Stacks.CategoryTheory.Presheaf.pullbackElt_ext
    · calc (Limits.pullback.fst (yoneda.map fAutSch)
            (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b (fwd (bwd q))
          = zAutoOf (xBackOf ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q)
              (hxBack_src ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hxBack_base ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) := by
            simp only [fwd_fst, bwd_fst, bwd_snd]
        _ = e.inv.app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q)) := by
            have hI : iAutoOf (xBackOf ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q)
                  (hxBack_src ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hxBack_base ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) =
                e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) := by
              show eqElt (yAutoOf (xBackOf ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q)
                  (hxBack_src ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hxBack_base ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q)))) ((hyAuto_src (xBackOf ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (hxBack_src ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hxBack_base ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q)))).trans (hyAuto_base (xBackOf ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (hxBack_src ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hxBack_base ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q)))).symm) = _
              simp only [hyAutoRT ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))]
              exact eqElt_eq (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q)) (Stacks.CategoryTheory.Presheaf.hom_congr_apply
                (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q)))
            show e.inv.app b (iAutoOf (xBackOf ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q)
                (hxBack_src ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hxBack_base ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Stacks.CategoryTheory.Presheaf.hom_congr_apply (Limits.equalizer.condition Rr.toSource Rr.toBase) b (e.hom.app b ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q))).trans (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q))) (hbase_of_cond ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) ((Limits.pullback.snd (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b q)))) = _
            rw [hI]
        _ = ((Limits.pullback.fst (yoneda.map fAutSch) (yoneda.map (v ≫ Limits.pullback.snd s φ))).app b q) := by simp
    · rw [fwd_snd, bwd_snd]
  -- Associativity of scheme-stack points, for the first projection.
  have hassocA : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : b.unop ⟶ V),
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b').symm
          ((u.unop ≫ w) ≫ v ≫ Limits.pullback.fst s φ) =
        ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)) := by
    intro b b' u w
    rw [hmapObj]
    exact congrArg _ (Category.assoc u.unop w (v ≫ Limits.pullback.fst s φ))
  have hassocT : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : b.unop ⟶ V),
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').symm
          ((u.unop ≫ w) ≫ v ≫ Limits.pullback.snd s φ) =
        ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (w ≫ v ≫ Limits.pullback.snd s φ)) := by
    intro b b' u w
    rw [hmapObj]
    exact congrArg _ (Category.assoc u.unop w (v ≫ Limits.pullback.snd s φ))
  -- Naturality of the composite transformations at a `V`-point.
  have hcompNatA : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : b.unop ⟶ V),
      (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).naturality
          u.toLoc).hom.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) =
        eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj (hassocA u w)) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
              (w ≫ v ≫ Limits.pullback.fst s φ)) := by
    intro b b' u w
    have hfirst : ((HodgeAtoms.schemeStackMap
          (v ≫ Limits.pullback.fst s φ)).naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) =
        eqToHom (hassocA u w) :=
      hom_eq_eqToHom _ _
    have step1 : (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).naturality
            u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) =
        (a.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).app ⟨b⟩).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _
    have step2 : (a.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).app ⟨b⟩).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) =
        (a.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm (w ≫ v ≫ Limits.pullback.fst s φ)) :=
      by
        congr 2
    have step3 : (a.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm (w ≫ v ≫ Limits.pullback.fst s φ)) =
        eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj (hassocA u w)) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm (w ≫ v ≫ Limits.pullback.fst s φ)) := by
      have hmap := eqToHom_map (a.app ⟨b'⟩).toFunctor (hassocA u w)
      rw [hfirst]
      congr 1
    exact step1.trans (step2.trans step3)
  have hcompNatR : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : b.unop ⟶ V),
      (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).naturality
          u.toLoc).hom.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) =
        eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w)) ≫
          (r.naturality u.toLoc).hom.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
              (w ≫ v ≫ Limits.pullback.snd s φ)) := by
    intro b b' u w
    have hfirst : ((HodgeAtoms.schemeStackMap
          (v ≫ Limits.pullback.snd s φ)).naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) =
        eqToHom (hassocT u w) :=
      hom_eq_eqToHom _ _
    have step1 : (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).naturality
            u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) =
        (r.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) ≫
          (r.naturality u.toLoc).hom.toNatTrans.app (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).app ⟨b⟩).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _
    have step2 : (r.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) ≫
          (r.naturality u.toLoc).hom.toNatTrans.app (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).app ⟨b⟩).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) =
        (r.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) ≫
          (r.naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm (w ≫ v ≫ Limits.pullback.snd s φ)) :=
      by
        congr 2
    have step3 : (r.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) ≫
          (r.naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm (w ≫ v ≫ Limits.pullback.snd s φ)) =
        eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w)) ≫
          (r.naturality u.toLoc).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm (w ≫ v ≫ Limits.pullback.snd s φ)) := by
      have hmap := eqToHom_map (r.app ⟨b'⟩).toFunctor (hassocT u w)
      rw [hfirst]
      congr 1
    exact step1.trans (step2.trans step3)
  -- Transport of `μ` at a restricted point.
  have hμtransport : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : b.unop ⟶ V),
      (μ.app ⟨b'⟩).toNatTrans.app
          (((schemeStack V).toSchPseudofunctor.map u.toLoc).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) =
        eqToHom (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w)) ≫
          (μiso (u.unop ≫ w)).hom ≫
            eqToHom (congrArg
              (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
                ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm := by
    intro b b' u w
    have hnat := ((μ.app ⟨b'⟩).toNatTrans).naturality (eqToHom (hmapObj u w))
    have hmapA := eqToHom_map
      ((((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
        ⟨b'⟩).toFunctor) (hmapObj u w)
    have hmapR := eqToHom_map
      ((((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
        ⟨b'⟩).toFunctor) (hmapObj u w)
    rw [hmapA, hmapR, ← μiso_hom (u.unop ≫ w)] at hnat
    -- `hnat` is `eqToHom hA ≫ (μiso (u ≫ w)).hom = μ.app ≫ eqToHom hR`.
    have hcancel : eqToHom (congrArg
          (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
            ⟨b'⟩).toFunctor.obj (hmapObj u w)) ≫
        eqToHom (congrArg
          (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
            ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm = 𝟙 _ := by
      rw [eqToHom_trans]
      exact eqToHom_refl _
        ((congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w)).trans
          (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm)
    calc (μ.app ⟨b'⟩).toNatTrans.app
            (((schemeStack V).toSchPseudofunctor.map u.toLoc).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w))
        = ((μ.app ⟨b'⟩).toNatTrans.app
              (((schemeStack V).toSchPseudofunctor.map u.toLoc).toFunctor.obj
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) ≫
            eqToHom (congrArg
              (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
                ⟨b'⟩).toFunctor.obj (hmapObj u w))) ≫
          eqToHom (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm := by
          rw [Category.assoc, hcancel, Category.comp_id]
      _ = (eqToHom (congrArg
              (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
                ⟨b'⟩).toFunctor.obj (hmapObj u w)) ≫
            (μiso (u.unop ≫ w)).hom) ≫
          eqToHom (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm := by
          rw [← hnat]
      _ = eqToHom (congrArg
              (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
                ⟨b'⟩).toFunctor.obj (hmapObj u w)) ≫
            (μiso (u.unop ≫ w)).hom ≫
          eqToHom (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm := by
          rw [Category.assoc]
  -- Naturality of `μ` at a `V`-point.
  have hμnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : b.unop ⟶ V),
      (μ.app ⟨b'⟩).toNatTrans.app
          (((schemeStack V).toSchPseudofunctor.map u.toLoc).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) ≫
          (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).naturality
            u.toLoc).hom.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) =
        (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).naturality
            u.toLoc).hom.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w) ≫
          (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
            ((μ.app ⟨b⟩).toNatTrans.app
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w)) := by
    intro b b' u w
    have h := congrArg (fun η => η.toNatTrans.app
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b).symm w))
      (μ.naturality u.toLoc)
    conv_lhs at h => erw [Cat.Hom₂.comp_app, Cat.whiskerLeft_app]
    conv_rhs at h => erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app]
    exact h
  -- Naturality of `μ` after the composite-naturality transports.
  have hμclean : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (w : b.unop ⟶ V),
      (eqToHom (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w)) ≫
          (μiso (u.unop ≫ w)).hom ≫
          eqToHom (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm) ≫
        eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w)) ≫
          (r.naturality u.toLoc).hom.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
              (w ≫ v ≫ Limits.pullback.snd s φ)) =
      (eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj (hassocA u w)) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
              (w ≫ v ≫ Limits.pullback.fst s φ))) ≫
        (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (μiso w).hom := by
    intro b b' u w
    have hμ := hμnat u w
    rw [hμtransport u w, hcompNatA u w, hcompNatR u w, ← μiso_hom w] at hμ
    exact hμ
  -- Restriction of the source and base projections of a represented point.
  have htoSource_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : R.space.obj b),
      R.toSource.app b' (R.space.map u x) = u.unop ≫ R.toSource.app b x := by
    intro b b' u x
    rw [NatTrans.naturality_apply]
    rfl
  have htoBase_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : R.space.obj b),
      R.toBase.app b' (R.space.map u x) = u.unop ≫ R.toBase.app b x := by
    intro b b' u x
    rw [NatTrans.naturality_apply]
    rfl
  have hsrcRestrict : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : R.space.obj b)
      (w : b.unop ⟶ V) (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ),
      R.toSource.app b' (R.space.map u x) =
        (u.unop ≫ w) ≫ v ≫ Limits.pullback.fst s φ := by
    intro b b' u x w hf
    rw [htoSource_map u x, hf, ← Category.assoc]
  have hbaseRestrict : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : R.space.obj b)
      (w : b.unop ⟶ V) (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      R.toBase.app b' (R.space.map u x) =
        (u.unop ≫ w) ≫ v ≫ Limits.pullback.snd s φ := by
    intro b b' u x w hg
    rw [htoBase_map u x, hg, ← Category.assoc]
  -- `zAutoOf` does not depend on the choice of the projection proofs.
  have zAuto_irrel : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (w : b.unop ⟶ V)
      (hf₁ hf₂ : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg₁ hg₂ : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      zAutoOf x w hf₁ hg₁ = zAutoOf x w hf₂ hg₂ := by
    intro b x w hf₁ hf₂ hg₁ hg₂
    obtain rfl := Subsingleton.elim hf₁ hf₂
    obtain rfl := Subsingleton.elim hg₁ hg₂
    rfl
  -- `zAutoOf` along identified represented points and test maps.
  have zAuto_transport : ∀ {b : Scheme.{u}ᵒᵖ} {x x' : R.space.obj b} {w w' : b.unop ⟶ V}
      (hx : x = x') (hw : w = w')
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ)
      (hf' : R.toSource.app b x' = w' ≫ v ≫ Limits.pullback.fst s φ)
      (hg' : R.toBase.app b x' = w' ≫ v ≫ Limits.pullback.snd s φ),
      zAutoOf x w hf hg = zAutoOf x' w' hf' hg' := by
    intro b x x' w w' hx hw hf hg hf' hg'
    subst hx
    subst hw
    exact zAuto_irrel x w hf hf' hg hg'
  -- Restriction of the automorphism point of a represented point.
  have hyAuto_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : R.space.obj b)
      (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      Rr.space.map u (yAutoOf x w hf hg) =
        yAutoOf (R.space.map u x) (u.unop ≫ w)
          (hsrcRestrict u x w hf) (hbaseRestrict u x w hg) := by
    intro b b' u x w hf hg
    rw [show yAutoOf x w hf hg = Rr.pointOf (cAutoOf x w hf hg) from rfl,
      ← Rr.pointOf_restrict u (cAutoOf x w hf hg),
      show yAutoOf (R.space.map u x) (u.unop ≫ w)
          (hsrcRestrict u x w hf) (hbaseRestrict u x w hg) =
        Rr.pointOf (cAutoOf (R.space.map u x) (u.unop ≫ w)
          (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)) from rfl]
    apply Rr.pointOf_eq_iff.2
    have hFstEq : (R.objOf (R.space.map u x)).fst =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a r u).obj (R.objOf x)).fst := by
      rw [hfstObj_gen R (R.space.map u x) ((u.unop ≫ w) ≫ v ≫ Limits.pullback.fst s φ)
          (hsrcRestrict u x w hf),
        hassocA u w, ← hfstObj_gen R x (w ≫ v ≫ Limits.pullback.fst s φ) hf,
        TauCeti.Stack.twoFiberProduct.map_obj_fst]
    have hSndEq : (R.objOf (R.space.map u x)).snd =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a r u).obj (R.objOf x)).snd := by
      rw [hsndObj_gen R (R.space.map u x) ((u.unop ≫ w) ≫ v ≫ Limits.pullback.snd s φ)
          (hbaseRestrict u x w hg),
        hassocT u w, ← hsndObj_gen R x (w ≫ v ≫ Limits.pullback.snd s φ) hg,
        TauCeti.Stack.twoFiberProduct.map_obj_snd]
    have νw := ((R.naturality u).app (ULift.up (Discrete.mk x))).hom.w
    rw [hom_eq_eqToHom hFstEq
        ((R.naturality u).app (ULift.up (Discrete.mk x))).hom.fst,
      hom_eq_eqToHom hSndEq
        ((R.naturality u).app (ULift.up (Discrete.mk x))).hom.snd] at νw
    erw [TauCeti.Stack.twoFiberProduct.map_obj_iso] at νw
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom] at νw
    refine ⟨Limits.CategoricalPullback.mkIso
      (eqToIso (hassocT u w).symm) (eqToIso (hassocT u w).symm) ?_⟩
    -- The structure isomorphism of the restricted automorphism, against its pullback.
    dsimp only [cAutoOf]
    conv_rhs =>
      erw [TauCeti.Stack.twoFiberProduct.map_obj_iso]
      rw [TauCeti.Stack.twoFiberProduct.mapIso_hom]
    rw [βisoOf_hom (R.space.map u x) (u.unop ≫ w)
      (hsrcRestrict u x w hf) (hbaseRestrict u x w hg),
      βisoOf_hom x w hf hg]
    rw [αisoOf_hom (R.space.map u x) (u.unop ≫ w)
      (hsrcRestrict u x w hf) (hbaseRestrict u x w hg),
      αisoOf_hom x w hf hg]
    -- Inversion of `hμclean`: naturality of `μ⁻¹` after the same transports.
    have hμinv :
        CategoryTheory.inv
            (eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w)) ≫
              (r.naturality u.toLoc).hom.toNatTrans.app
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
                  (w ≫ v ≫ Limits.pullback.snd s φ))) ≫
          CategoryTheory.inv
            (eqToHom (congrArg
                (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
                  ⟨b'⟩).toFunctor.obj (hmapObj u w)) ≫
              (μiso (u.unop ≫ w)).hom ≫
              eqToHom (congrArg
                (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
                  ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm) =
        CategoryTheory.inv
            ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (μiso w).hom) ≫
          CategoryTheory.inv
            (eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj (hassocA u w)) ≫
              (a.naturality u.toLoc).hom.toNatTrans.app
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
                  (w ≫ v ≫ Limits.pullback.fst s φ))) := by
      rw [← CategoryTheory.IsIso.inv_comp, ← CategoryTheory.IsIso.inv_comp]
      congr 1
      exact hμclean u w
    have hmapOuter :
        (r.app ⟨b'⟩).toFunctor.map (eqToIso (hassocT u w).symm).hom =
          eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w).symm) :=
      eqToHom_map (r.app ⟨b'⟩).toFunctor (hassocT u w).symm
    conv_lhs => erw [hmapOuter]
    conv_rhs => erw [hmapOuter]
    simp only [eqToIso.hom, eqToIso.inv, CategoryTheory.Functor.map_comp, eqToHom_map,
      Category.assoc]
    -- `νw` is naturality of `(R.objOf x).iso`. `hμinv` is naturality of `μ⁻¹`.
    have hν2 : (a.app ⟨b'⟩).toFunctor.map (eqToHom hFstEq) ≫
        (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst ≫
          (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (R.objOf x).iso.hom ≫
            (r.naturality u.toLoc).inv.toNatTrans.app (R.objOf x).snd =
      (R.objOf (R.space.map u x)).iso.hom ≫
        (r.app ⟨b'⟩).toFunctor.map (eqToHom hSndEq) := νw
    have hbridgeS : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a r u).obj (R.objOf x)).snd =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').symm
          ((u.unop ≫ w) ≫ v ≫ Limits.pullback.snd s φ) := by
      rw [TauCeti.Stack.twoFiberProduct.map_obj_snd, hsndObj_gen R x _ hg]
      exact (hassocT u w).symm
    have hν3 : (R.objOf (R.space.map u x)).iso.hom ≫
          eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj
            (hsndObj_gen R (R.space.map u x) _ (hbaseRestrict u x w hg))) =
        (a.app ⟨b'⟩).toFunctor.map (eqToHom hFstEq) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst ≫
          (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (R.objOf x).iso.hom ≫
          (r.naturality u.toLoc).inv.toNatTrans.app (R.objOf x).snd ≫
          eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hbridgeS) := by
      calc (R.objOf (R.space.map u x)).iso.hom ≫
              eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj
                (hsndObj_gen R (R.space.map u x) _ (hbaseRestrict u x w hg)))
          = ((R.objOf (R.space.map u x)).iso.hom ≫
              (r.app ⟨b'⟩).toFunctor.map (eqToHom hSndEq)) ≫
            eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hbridgeS) :=
          (congrArg ((R.objOf (R.space.map u x)).iso.hom ≫ ·)
            ((eqToHom_trans _ _).symm.trans
              (congrArg (· ≫ eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hbridgeS))
                (eqToHom_map (r.app ⟨b'⟩).toFunctor hSndEq).symm))).trans
            (Category.assoc _ _ _).symm
        _ = ((a.app ⟨b'⟩).toFunctor.map (eqToHom hFstEq) ≫
              (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst ≫
              (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (R.objOf x).iso.hom ≫
              (r.naturality u.toLoc).inv.toNatTrans.app (R.objOf x).snd) ≫
            eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hbridgeS) :=
          congrArg (· ≫ eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj hbridgeS)) hν2.symm
        _ = _ := (Category.assoc _ _ _).trans
          ((congrArg ((a.app ⟨b'⟩).toFunctor.map (eqToHom hFstEq) ≫ ·)
            (Category.assoc _ _ _)).trans
            (congrArg ((a.app ⟨b'⟩).toFunctor.map (eqToHom hFstEq) ≫
              (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst ≫ ·)
              (Category.assoc _ _ _)))
    have hiso_anat : IsIso ((a.naturality u.toLoc).hom.toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
          (w ≫ v ≫ Limits.pullback.fst s φ))) :=
      ⟨⟨(a.naturality u.toLoc).inv.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)),
        Cat.Hom.hom_inv_id_toNatTrans_app (a.naturality u.toLoc)
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)),
        Cat.Hom.inv_hom_id_toNatTrans_app (a.naturality u.toLoc)
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ))⟩⟩
    letI := hiso_anat
    have hinv_anat_app : @CategoryTheory.inv _ _ _ _ _ hiso_anat =
        (a.naturality u.toLoc).inv.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
            (w ≫ v ≫ Limits.pullback.fst s φ)) :=
      NatIso.inv_hom_app (Cat.Hom.toNatIso (a.naturality u.toLoc))
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
          (w ≫ v ≫ Limits.pullback.fst s φ))
    have hμinv2 : eqToHom (congrArg
          (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
            ⟨b'⟩).toFunctor.obj (hmapObj u w)) ≫ (μiso (u.unop ≫ w)).inv =
        eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w)) ≫
          (r.naturality u.toLoc).hom.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
              (w ≫ v ≫ Limits.pullback.snd s φ)) ≫
          (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (μiso w).inv ≫
          @CategoryTheory.inv _ _ _ _ _ hiso_anat ≫
          eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj (hassocA u w)).symm ≫
          eqToHom (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w)) := by
      have h1 := congrArg (fun f => (eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj
              (hassocT u w)) ≫
            (r.naturality u.toLoc).hom.toNatTrans.app
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
                (w ≫ v ≫ Limits.pullback.snd s φ))) ≫ f ≫
          eqToHom (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w))) hμinv
      simp only [Category.assoc, CategoryTheory.IsIso.inv_comp, CategoryTheory.inv_eqToHom,
        CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc,
        CategoryTheory.eqToHom_refl, Category.comp_id,
        Category.id_comp, CategoryTheory.IsIso.hom_inv_id,
        CategoryTheory.IsIso.hom_inv_id_assoc,
        ← CategoryTheory.Functor.map_inv, CategoryTheory.IsIso.Iso.inv_hom] at h1
      have hinvR : CategoryTheory.inv
            (eqToHom (congrArg
              (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
                ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm) =
          eqToHom (congrArg
            (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
              ⟨b'⟩).toFunctor.obj (hmapObj u w)) :=
        CategoryTheory.inv_eqToHom _
      have hinvC : CategoryTheory.inv
            (eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj (hassocA u w)) ≫
              (a.naturality u.toLoc).hom.toNatTrans.app
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
                  (w ≫ v ≫ Limits.pullback.fst s φ))) =
          CategoryTheory.inv
              ((a.naturality u.toLoc).hom.toNatTrans.app
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
                  (w ≫ v ≫ Limits.pullback.fst s φ))) ≫
            eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj (hassocA u w)).symm := by
        exact CategoryTheory.IsIso.inv_comp.trans
          (congrArg _ (CategoryTheory.inv_eqToHom _))
      rw [congrArg (· ≫ (μiso (u.unop ≫ w)).inv) hinvR.symm]
      exact h1.trans ((congrArg (fun f => eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w)) ≫
              (r.naturality u.toLoc).hom.toNatTrans.app
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
                  (w ≫ v ≫ Limits.pullback.snd s φ)) ≫
              (((Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (μiso w).inv ≫ f) ≫
                eqToHom (congrArg
                  (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
                    ⟨b'⟩).toFunctor.obj (hmapObj u w)))) hinvC).trans
            (congrArg (fun f => eqToHom (congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w)) ≫
              (r.naturality u.toLoc).hom.toNatTrans.app
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
                  (w ≫ v ≫ Limits.pullback.snd s φ)) ≫ f)
              ((Category.assoc _ _ _).trans
                (congrArg ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (μiso w).inv ≫ ·)
                  (Category.assoc _ _ _)))))
    rw [hν3]
    conv_lhs =>
      rw [show (μiso (u.unop ≫ w)).inv =
          eqToHom (congrArg
              (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
                ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm ≫
            (eqToHom (congrArg
              (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
                ⟨b'⟩).toFunctor.obj (hmapObj u w)) ≫ (μiso (u.unop ≫ w)).inv) from by
        simp only [← Category.assoc, CategoryTheory.eqToHom_trans,
          CategoryTheory.eqToHom_refl, Category.id_comp]]
    conv_lhs => rw [hμinv2]
    erw [hinv_anat_app]
    erw [CategoryTheory.eqToHom_map]
    simp only [Category.assoc]
    convert fibreAut_square_aux
      (rnatH := (r.naturality u.toLoc).hom.toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
          (w ≫ v ≫ Limits.pullback.snd s φ)))
      (Yμinv := (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (μiso w).inv)
      (anatI := (a.naturality u.toLoc).inv.toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm
          (w ≫ v ≫ Limits.pullback.fst s φ)))
      (anatH := (a.naturality u.toLoc).hom.toNatTrans.app (R.objOf x).fst)
      (YRx := (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (R.objOf x).iso.hom)
      (rnatI' := (r.naturality u.toLoc).inv.toNatTrans.app (R.objOf x).snd)
      (rnatI := (r.naturality u.toLoc).inv.toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
          (w ≫ v ≫ Limits.pullback.snd s φ)))
      (h_e1 := congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w).symm)
      (h_e2 := (hRobj (u.unop ≫ w)).symm)
      (h_eqRmap := (congrArg
        (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r).app
          ⟨b'⟩).toFunctor.obj (hmapObj u w)).symm)
      (h_eqT := congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w))
      (h_eq5 := Eq.refl _)
      (h_eqAass := (congrArg (a.app ⟨b'⟩).toFunctor.obj (hassocA u w)).symm)
      (h_eqAmap := congrArg
        (((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a).app
          ⟨b'⟩).toFunctor.obj (hmapObj u w))
      (h_eq3a := hAobj (u.unop ≫ w))
      (h_eq3b := (congrArg (a.app ⟨b'⟩).toFunctor.obj
        (hfstObj_gen R (R.space.map u x) _ (hsrcRestrict u x w hf))).symm)
      (h_eqF := congrArg (a.app ⟨b'⟩).toFunctor.obj hFstEq)
      (h_eqAobj := congrArg ((a.app ⟨b⟩ ≫ Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj) (hfstObj_gen R x _ hf).symm)
      (h_eqAobj2 := congrArg ((a.app ⟨b⟩ ≫ Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
        (hfstObj_gen R x _ hf).symm)
      (h_eqhsnd := congrArg ((r.app ⟨b⟩ ≫ Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj) (hsndObj_gen R x _ hg))
      (h_eq8 := congrArg (r.app ⟨b'⟩).toFunctor.obj (hassocT u w).symm)
      (h_eqBr := congrArg (r.app ⟨b'⟩).toFunctor.obj hbridgeS)
      (fibreAut_mid_conj u x w (hassocA u w) (hmapObj u w) (hAobj (u.unop ≫ w))
        (hfstObj_gen R (R.space.map u x) _ (hsrcRestrict u x w hf)) hFstEq
        (hfstObj_gen R x _ hf))
      (fibreAut_suffix_conj u x w hbridgeS (hsndObj_gen R x _ hg) (hassocT u w)) using 1
    · rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
      rfl
    · have ht : ((r.app ⟨b'⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r r u).obj
            (cAutoOf x w hf hg)).fst) ⟶
        (r.app ⟨b'⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').symm
            ((u.unop ≫ w) ≫ v ≫ Limits.pullback.snd s φ))) =
      ((r.app ⟨b'⟩).toFunctor.obj
          (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
              (w ≫ v ≫ Limits.pullback.snd s φ))) ⟶
        (r.app ⟨b'⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').symm
            ((u.unop ≫ w) ≫ v ≫ Limits.pullback.snd s φ))) := by
        rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
      cases ht
      apply heq_of_eq
      rfl
    · have ht : ((r.app ⟨b'⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r r u).obj
            (cAutoOf x w hf hg)).fst) ⟶
        (r.app ⟨b'⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').symm
            ((u.unop ≫ w) ≫ v ≫ Limits.pullback.snd s φ))) =
      ((r.app ⟨b'⟩).toFunctor.obj
          (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
              (w ≫ v ≫ Limits.pullback.snd s φ))) ⟶
        (r.app ⟨b'⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').symm
            ((u.unop ≫ w) ≫ v ≫ Limits.pullback.snd s φ))) := by
        rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
      cases ht
      apply heq_of_eq
      rw [CategoryTheory.eqToHom_trans_assoc]
      congr
  -- Restriction of the automorphism scheme point.
  have hzAuto_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : R.space.obj b)
      (w : b.unop ⟶ V)
      (hf : R.toSource.app b x = w ≫ v ≫ Limits.pullback.fst s φ)
      (hg : R.toBase.app b x = w ≫ v ≫ Limits.pullback.snd s φ),
      (yoneda.obj AutF).map u (zAutoOf x w hf hg) =
        zAutoOf (R.space.map u x) (u.unop ≫ w)
          (hsrcRestrict u x w hf) (hbaseRestrict u x w hg) := by
    intro b b' u x w hf hg
    have hyEq : Rr.toSource.app b (yAutoOf x w hf hg) =
        Rr.toBase.app b (yAutoOf x w hf hg) :=
      (hyAuto_src x w hf hg).trans (hyAuto_base x w hf hg).symm
    have hyEq' : Rr.toSource.app b'
          (yAutoOf (R.space.map u x) (u.unop ≫ w)
            (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)) =
        Rr.toBase.app b'
          (yAutoOf (R.space.map u x) (u.unop ≫ w)
            (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)) :=
      (hyAuto_src (R.space.map u x) (u.unop ≫ w)
          (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)).trans
        (hyAuto_base (R.space.map u x) (u.unop ≫ w)
          (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)).symm
    have hI : iAutoOf x w hf hg = eqElt (yAutoOf x w hf hg) hyEq := by
      dsimp [iAutoOf]
    have hI' : iAutoOf (R.space.map u x) (u.unop ≫ w)
          (hsrcRestrict u x w hf) (hbaseRestrict u x w hg) =
        eqElt (yAutoOf (R.space.map u x) (u.unop ≫ w)
          (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)) hyEq' := by
      dsimp [iAutoOf]
    have hιinj : Function.Injective
        ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b') :=
      injective_of_mono _
    have hpts : Rr.isomSpace.map u (iAutoOf x w hf hg) =
        iAutoOf (R.space.map u x) (u.unop ≫ w)
          (hsrcRestrict u x w hf) (hbaseRestrict u x w hg) := by
      apply hιinj
      calc (Limits.equalizer.ι Rr.toSource Rr.toBase).app b'
            (Rr.isomSpace.map u (iAutoOf x w hf hg))
          = Rr.space.map u ((Limits.equalizer.ι Rr.toSource Rr.toBase).app b
              (iAutoOf x w hf hg)) := NatTrans.naturality_apply _ u _
        _ = Rr.space.map u (yAutoOf x w hf hg) := by
            rw [hI, eqElt_ι (yAutoOf x w hf hg) hyEq]
        _ = yAutoOf (R.space.map u x) (u.unop ≫ w)
              (hsrcRestrict u x w hf) (hbaseRestrict u x w hg) :=
            hyAuto_map u x w hf hg
        _ = (Limits.equalizer.ι Rr.toSource Rr.toBase).app b'
              (eqElt (yAutoOf (R.space.map u x) (u.unop ≫ w)
                (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)) hyEq') := by
            rw [eqElt_ι (yAutoOf (R.space.map u x) (u.unop ≫ w)
              (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)) hyEq']
        _ = (Limits.equalizer.ι Rr.toSource Rr.toBase).app b'
              (iAutoOf (R.space.map u x) (u.unop ≫ w)
                (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)) := by rw [hI']
    calc (yoneda.obj AutF).map u (zAutoOf x w hf hg)
        = (yoneda.obj AutF).map u (e.inv.app b (iAutoOf x w hf hg)) := rfl
      _ = e.inv.app b' (Rr.isomSpace.map u (iAutoOf x w hf hg)) :=
          (NatTrans.naturality_apply e.inv u _).symm
      _ = e.inv.app b' (iAutoOf (R.space.map u x) (u.unop ≫ w)
            (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)) := by rw [hpts]
      _ = zAutoOf (R.space.map u x) (u.unop ≫ w)
            (hsrcRestrict u x w hf) (hbaseRestrict u x w hg) := rfl
  -- Naturality of the forward point map.
  have hfwdNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (p : (Limits.pullback ρ (yoneda.map v)).obj b),
      fwd ((Limits.pullback ρ (yoneda.map v)).map u p) =
        (Limits.pullback (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))).map u (fwd p) := by
    intro b b' u p
    let x := (Limits.pullback.fst ρ (yoneda.map v)).app b p
    let w := (Limits.pullback.snd ρ (yoneda.map v)).app b p
    let hcond := Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b p
    let hf := (hρ_point x w hcond).1
    let hg := (hρ_point x w hcond).2
    let q := (Limits.pullback ρ (yoneda.map v)).map u p
    let x' := (Limits.pullback.fst ρ (yoneda.map v)).app b' q
    let w' := (Limits.pullback.snd ρ (yoneda.map v)).app b' q
    let pf := (hρ_point x' w' (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b' q)).1
    let pg := (hρ_point x' w' (Stacks.CategoryTheory.Presheaf.hom_congr_apply Limits.pullback.condition b' q)).2
    have hx' : x' = R.space.map u x :=
      NatTrans.naturality_apply (Limits.pullback.fst ρ (yoneda.map v)) u p
    have hw' : w' = u.unop ≫ w := by
      change (Limits.pullback.snd ρ (yoneda.map v)).app b' q = u.unop ≫ w
      rw [NatTrans.naturality_apply (Limits.pullback.snd ρ (yoneda.map v)) u p]
      rfl
    apply Stacks.CategoryTheory.Presheaf.pullbackElt_ext
    · rw [fwd_fst]
      have hfstRHS := NatTrans.naturality_apply
        (Limits.pullback.fst (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))) u (fwd p)
      rw [hfstRHS, fwd_fst]
      exact (zAuto_transport hx' hw' pf pg
        (hsrcRestrict u x w hf) (hbaseRestrict u x w hg)).trans
        (hzAuto_map u x w hf hg).symm
    · rw [fwd_snd]
      have hsndRHS := NatTrans.naturality_apply
        (Limits.pullback.snd (yoneda.map fAutSch)
          (yoneda.map (v ≫ Limits.pullback.snd s φ))) u (fwd p)
      rw [hsndRHS, fwd_snd]
      exact NatTrans.naturality_apply (Limits.pullback.snd ρ (yoneda.map v)) u p
  refine ⟨hsurj, ?_⟩
  refine ⟨NatIso.ofComponents
    (fun b => {
      hom := ConcreteCategory.ofHom ⟨fwd (b := b)⟩
      inv := ConcreteCategory.ofHom ⟨bwd (b := b)⟩
      hom_inv_id := by
        apply ConcreteCategory.ext_apply
        intro p
        simpa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hRT1 p
      inv_hom_id := by
        apply ConcreteCategory.ext_apply
        intro q
        simpa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hRT2 q })
    (fun {b b'} u => by
      apply ConcreteCategory.ext_apply
      intro p
      simpa [ConcreteCategory.comp_apply] using hfwdNat u p), ?_⟩
  ext b p
  simp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, ConcreteCategory.comp_apply,
    ConcreteCategory.hom_ofHom]
  exact fwd_snd p

end HodgeAtoms.Stack
