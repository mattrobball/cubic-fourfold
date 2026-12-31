module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.Stack.Pi
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.of_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.postcomp_space_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseMorphism
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFlat
import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry
open _root_.Stacks.AlgebraicGeometry hiding Unramified
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S V : StackInGroupoids.{u}}
variable (f : StackInGroupoids.Hom X S)
variable (augS : StackInGroupoids.Hom V S)

/-- Scheme criterion (consequence of Stacks Tags 02FV, 02V5, 00R4, 039E, and 02GV):
an unramified morphism `g : U ⟶ Y` between schemes that are smooth of the same
relative dimension `d` over a common base scheme `B` is étale. -/
theorem scheme_etale_of_unramified_of_smooth_equal_relDim
    {U Y B : Scheme.{u}} (d : ℕ)
    (g : U ⟶ Y) (p : U ⟶ B) (q : Y ⟶ B)
    (hg : g ≫ q = p)
    [SmoothOfRelativeDimension d p]
    [SmoothOfRelativeDimension d q]
    [Unramified g] :
    Etale g := by
  haveI : SmoothOfRelativeDimension d (g ≫ q) := by
    rw [hg]
    infer_instance
  haveI : Smooth (g ≫ q) := SmoothOfRelativeDimension.smooth d (g ≫ q)
  haveI : Smooth q := SmoothOfRelativeDimension.smooth d q
  haveI : LocallyOfFinitePresentation (g ≫ q) := by
    rw [hg]
    haveI : Smooth p := SmoothOfRelativeDimension.smooth d p
    infer_instance
  haveI : FormallyUnramified g := formallyUnramified_of_unramified g
  haveI : LocallyOfFinitePresentation g :=
    locallyOfFinitePresentation_of_comp g q
  haveI : LocallyQuasiFinite g :=
    AlgebraicGeometry.LocallyQuasiFinite.of_formallyUnramified g
  haveI : Flat g := Stacks.Flatness.flat_of_flat_fiberHom g q
    (fun s => Stacks.Discriminant.flat_fiberHom q g d s)
  exact Etale.of_formallyUnramified_of_flat (f := g)

/-- Pullback characterization along the induced smooth-fibre endomorphism `LQ` for any
test morphism `tA : h_A ⟶ X ×_S V` over `t` along `qA : A ⟶ T`. -/
private theorem smoothFibreEndo_pullback
    {X S V : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (augS : StackInGroupoids.Hom V S)
    (L : TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS)
    (hOverFst : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS)
    (Q : SpaceRep augS (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≫ f))
    (LQ : Q.space ⟶ Q.space)
    (hLQ_app : ∀ (b : Scheme.{u}ᵒᵖ) (z : Q.space.obj b),
      let w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS).obj ⟨b⟩ :=
        ⟨((t.app ⟨b⟩).toFunctor.obj (Q.objOf z).snd).fst, (Q.objOf z).fst, (Q.objOf z).iso.symm⟩
      LQ.app b z = Q.pointOf
        ⟨((L.app ⟨b⟩).toFunctor.obj w).snd, (Q.objOf z).snd,
          ((L.app ⟨b⟩).toFunctor.obj w).iso.symm ≪≫
            (f.app ⟨b⟩).toFunctor.mapIso
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverFst ⟨b⟩)).app w)⟩)
    (heFst_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS).obj ⟨b⟩),
      ((L.naturality v.toLoc).hom.toNatTrans.app w).fst ≫
        (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverFst ⟨b⟩)).app w).hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverFst ⟨b'⟩)).app
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS).map v.toLoc).toFunctor.obj w)).hom)
    (hcancel_tS : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
      (f.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).hom.toNatTrans.app x).fst ≫
        (f.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x).fst ≫
        ((t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≫ f).naturality v.toLoc).inv.toNatTrans.app x = 𝟙 _)
    {A : Scheme.{u}} (qA : A ⟶ T)
    (tA : (schemeStack A).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS)
    (hα : tA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≅
      Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map qA) ≫
        t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS)
    (R : SpaceRep L tA) :
    let tS := t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≫ f
    let αA : ∀ {b : Scheme.{u}ᵒᵖ} (u : b.unop ⟶ A),
        ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).fst ≅ ((t.app ⟨b⟩).toFunctor.obj ⟨⟨u ≫ qA⟩⟩).fst :=
      fun u => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hα ⟨_⟩)).app ⟨⟨u⟩⟩
    let aA_obj : ∀ {b : Scheme.{u}ᵒᵖ} (u : b.unop ⟶ A),
        CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor :=
      fun u => ⟨((tA.app _).toFunctor.obj ⟨⟨u⟩⟩).snd, ⟨⟨u ≫ qA⟩⟩,
        ((tA.app _).toFunctor.obj ⟨⟨u⟩⟩).iso.symm ≪≫ (f.app _).toFunctor.mapIso (αA u)⟩
    ∃ (aA : yoneda.obj A ⟶ Q.space) (toSrc : R.space ⟶ Q.space),
      (∀ b u, aA.app b u = Q.pointOf (aA_obj u)) ∧
      IsPullback toSrc R.toBase LQ aA := by
  classical
  let W : SchPseudofunctor.{u} := TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS
  let fstW : W ⟶ X.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS
  let tS : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor := t ≫ fstW ≫ f
  let mkCP {F₁ F₂ H : SchPseudofunctor.{u}} {α : F₁ ⟶ H} {β : F₂ ⟶ H} {b : Scheme.{u}ᵒᵖ}
      {c₁ c₂ : CategoricalPullback (α.app ⟨b⟩).toFunctor (β.app ⟨b⟩).toFunctor}
      (e : c₁ ≅ c₂) : (c₁.fst ≅ c₂.fst) × (c₁.snd ≅ c₂.snd) :=
    (⟨e.hom.fst, e.inv.fst, congrArg CategoricalPullback.Hom.fst e.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst e.inv_hom_id⟩,
     ⟨e.hom.snd, e.inv.snd, congrArg CategoricalPullback.Hom.snd e.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd e.inv_hom_id⟩)
  let eFst {b : Scheme.{u}ᵒᵖ} (w : W.obj ⟨b⟩) :
      ((L.app ⟨b⟩).toFunctor.obj w).fst ≅ w.fst :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverFst ⟨b⟩)).app w
  let toW {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor) : W.obj ⟨b⟩ :=
    ⟨((t.app ⟨b⟩).toFunctor.obj c.snd).fst, c.fst, c.iso.symm⟩
  let toWMap {b : Scheme.{u}ᵒᵖ}
      {c₁ c₂ : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor}
      (k : c₁ ⟶ c₂) : toW c₁ ⟶ toW c₂ :=
    { fst := ((t.app ⟨b⟩).toFunctor.map k.snd).fst
      snd := k.fst
      w := by
        have hw := k.w
        change (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd).fst ≫ c₂.iso.inv =
          c₁.iso.inv ≫ (augS.app ⟨b⟩).toFunctor.map k.fst
        erw [Iso.comp_inv_eq, Category.assoc, hw, ← Category.assoc, c₁.iso.inv_hom_id,
          Category.id_comp]
        rfl }
  let toWIso {b : Scheme.{u}ᵒᵖ}
      {c₁ c₂ : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor}
      (e : c₁ ≅ c₂) : toW c₁ ≅ toW c₂ :=
    { hom := toWMap e.hom
      inv := toWMap e.inv
      hom_inv_id := CategoricalPullback.Hom.ext (by
        change ((t.app ⟨b⟩).toFunctor.map e.hom.snd ≫ (t.app ⟨b⟩).toFunctor.map e.inv.snd).fst = _
        rw [← CategoryTheory.Functor.map_comp, show e.hom.snd ≫ e.inv.snd = 𝟙 _ from
          congrArg CategoricalPullback.Hom.snd e.hom_inv_id, CategoryTheory.Functor.map_id]; rfl)
        (congrArg CategoricalPullback.Hom.fst e.hom_inv_id)
      inv_hom_id := CategoricalPullback.Hom.ext (by
        change ((t.app ⟨b⟩).toFunctor.map e.inv.snd ≫ (t.app ⟨b⟩).toFunctor.map e.hom.snd).fst = _
        rw [← CategoryTheory.Functor.map_comp, show e.inv.snd ≫ e.hom.snd = 𝟙 _ from
          congrArg CategoricalPullback.Hom.snd e.inv_hom_id, CategoryTheory.Functor.map_id]; rfl)
        (congrArg CategoricalPullback.Hom.fst e.inv_hom_id) }
  let lqObj {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor) :
      CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor :=
    ⟨((L.app ⟨b⟩).toFunctor.obj (toW c)).snd, c.snd,
      ((L.app ⟨b⟩).toFunctor.obj (toW c)).iso.symm ≪≫
        (f.app ⟨b⟩).toFunctor.mapIso (eFst (toW c))⟩
  have hgoal : ∀ {A : Scheme.{u}} (qA : A ⟶ T)
      (tA : (schemeStack A).toSchPseudofunctor ⟶ W)
      (hα : tA ≫ fstW ≅ Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map qA) ≫ t ≫ fstW)
      (R : SpaceRep L tA),
      let αA : ∀ {b : Scheme.{u}ᵒᵖ} (u : b.unop ⟶ A),
          ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).fst ≅ ((t.app ⟨b⟩).toFunctor.obj ⟨⟨u ≫ qA⟩⟩).fst :=
        fun u => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hα ⟨_⟩)).app ⟨⟨u⟩⟩
      let aA_obj : ∀ {b : Scheme.{u}ᵒᵖ} (u : b.unop ⟶ A),
          CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor :=
        fun u => ⟨((tA.app _).toFunctor.obj ⟨⟨u⟩⟩).snd, ⟨⟨u ≫ qA⟩⟩,
          ((tA.app _).toFunctor.obj ⟨⟨u⟩⟩).iso.symm ≪≫ (f.app _).toFunctor.mapIso (αA u)⟩
      ∃ (aA : yoneda.obj A ⟶ Q.space) (toSrc : R.space ⟶ Q.space),
        (∀ b u, aA.app b u = Q.pointOf (aA_obj u)) ∧
        IsPullback toSrc R.toBase LQ aA := by
    intro A qA tA hα R
    let iA := Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map qA)
    let αA : ∀ {b : Scheme.{u}ᵒᵖ} (u : b.unop ⟶ A),
        ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).fst ≅ ((t.app ⟨b⟩).toFunctor.obj ⟨⟨u ≫ qA⟩⟩).fst :=
      fun {b} u => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hα ⟨b⟩)).app ⟨⟨u⟩⟩
    have hα_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (u : b.unop ⟶ A),
        ((tA.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u⟩⟩).fst ≫
          (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (αA u).hom =
        (αA (v.unop ≫ u)).hom ≫
          ((t.app ⟨b'⟩).toFunctor.map
            (eqToHom (show (⟨⟨(v.unop ≫ u) ≫ qA⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩) =
              ⟨⟨v.unop ≫ u ≫ qA⟩⟩ from ULift.ext (Discrete.ext (Category.assoc _ _ _))))).fst ≫
          ((t.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u ≫ qA⟩⟩).fst := by
      intro b b' v u
      let u0 : (schemeStack A).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨u⟩⟩
      have h1 := Pseudofunctor.StrongTrans.comp_naturality_hom_app tA fstW v.toLoc u0
      have h2 := Pseudofunctor.StrongTrans.comp_naturality_hom_app iA (t ≫ fstW) v.toLoc u0
      have h3 := Pseudofunctor.StrongTrans.comp_naturality_hom_app t fstW v.toLoc
        (show (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨u ≫ qA⟩⟩)
      have hn : (αA (v.unop ≫ u)).hom ≫
          ((iA ≫ t ≫ fstW).naturality v.toLoc).hom.toNatTrans.app u0 =
          ((tA ≫ fstW).naturality v.toLoc).hom.toNatTrans.app u0 ≫
            (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (αA u).hom := by
        have h0 := NatTrans.congr_app
          (congrArg Cat.Hom₂.toNatTrans (hα.hom.as.naturality v.toLoc)) u0
        simp only [αA, Cat.Hom.toNatIso, Pseudofunctor.StrongTrans.isoApp_hom]
        exact h0
      erw [h1, h2] at hn
      have h3' : ((t ≫ fstW).naturality v.toLoc).hom.toNatTrans.app
          ((iA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩) =
          ((t.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u ≫ qA⟩⟩).fst := by
        erw [h3]; exact Category.comp_id _
      have h1' : ((tA.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u⟩⟩).fst ≫
          (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (αA u).hom =
          (αA (v.unop ≫ u)).hom ≫
          ((t.app ⟨b'⟩).toFunctor.map ((iA.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u⟩⟩)).fst ≫
          ((t.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u ≫ qA⟩⟩).fst := by
        have hcomp_id : ((tA.naturality v.toLoc).hom.toNatTrans.app u0).fst ≫
            (fstW.naturality v.toLoc).hom.toNatTrans.app ((tA.app ⟨b⟩).toFunctor.obj u0) =
            ((tA.naturality v.toLoc).hom.toNatTrans.app u0).fst := Category.comp_id _
        refine (congrArg (· ≫ _) hcomp_id.symm).trans (hn.symm.trans ?_)
        exact congrArg _ (congrArg _ h3')
      refine h1'.trans ?_
      congr 1
    let aA_obj : ∀ {b : Scheme.{u}ᵒᵖ} (u : b.unop ⟶ A),
        CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor :=
      fun {b} u => ⟨((tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).snd, ⟨⟨u ≫ qA⟩⟩,
        ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).iso.symm ≪≫ (f.app ⟨b⟩).toFunctor.mapIso (αA u)⟩
    have hmap_w : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (w : W.obj ⟨b⟩) (x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
        (γ : w.fst ≅ ((t.app ⟨b⟩).toFunctor.obj x).fst),
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f augS v w).hom ≫
          (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v
            ⟨w.snd, x, w.iso.symm ≪≫ (f.app ⟨b⟩).toFunctor.mapIso γ⟩).hom =
        (f.app ⟨b'⟩).toFunctor.map ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map γ.hom) ≫
          (f.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x).fst ≫
          (tS.naturality v.toLoc).inv.toNatTrans.app x := by
      intro b b' v w x γ
      erw [TauCeti.Stack.twoFiberProduct.mapIso_hom, TauCeti.Stack.twoFiberProduct.mapIso_hom]
      have hwc : (S.toSchPseudofunctor.map v.toLoc).toFunctor.map w.iso.hom ≫
          (S.toSchPseudofunctor.map v.toLoc).toFunctor.map
            (w.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map γ.hom) =
          (S.toSchPseudofunctor.map v.toLoc).toFunctor.map ((f.app ⟨b⟩).toFunctor.map γ.hom) := by
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_assoc]
      simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rw [← Category.assoc ((augS.naturality v.toLoc).inv.toNatTrans.app w.snd),
        Cat.Hom.inv_hom_id_toNatTrans_app (augS.naturality v.toLoc), Category.id_comp]
      erw [← Category.assoc ((S.toSchPseudofunctor.map v.toLoc).toFunctor.map w.iso.hom), hwc]
      erw [← Category.assoc ((f.naturality v.toLoc).hom.toNatTrans.app w.fst),
        ← (f.naturality v.toLoc).hom.toNatTrans.naturality γ.hom, Category.assoc]
      rfl
    let aA : yoneda.obj A ⟶ Q.space :=
      { app := fun b => TypeCat.ofHom (fun u => Q.pointOf (aA_obj u))
        naturality := fun {b b'} v => by
          ext u
          change Q.pointOf (aA_obj (v.unop ≫ u)) = Q.space.map v (Q.pointOf (aA_obj u))
          rw [← Q.pointOf_restrict v (aA_obj u)]
          apply Q.pointOf_eq_iff.2
          let et := (Cat.Hom.toNatIso (tA.naturality v.toLoc)).app ⟨⟨u⟩⟩
          let heq : (⟨⟨(v.unop ≫ u) ≫ qA⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩) =
              ⟨⟨v.unop ≫ u ≫ qA⟩⟩ := ULift.ext (Discrete.ext (Category.assoc _ _ _))
          refine ⟨CategoricalPullback.mkIso (mkCP et).2 (eqToIso heq) ?_⟩
          have hetw : (augS.app ⟨b'⟩).toFunctor.map et.hom.snd =
              ((tA.app ⟨b'⟩).toFunctor.obj ⟨⟨v.unop ≫ u⟩⟩).iso.inv ≫
                (f.app ⟨b'⟩).toFunctor.map et.hom.fst ≫
                (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f augS v
                  ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩)).hom := by
            erw [Iso.eq_inv_comp]
            exact et.hom.w.symm
          change (augS.app ⟨b'⟩).toFunctor.map et.hom.snd ≫
              (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v (aA_obj u)).hom =
            (((tA.app ⟨b'⟩).toFunctor.obj ⟨⟨v.unop ≫ u⟩⟩).iso.inv ≫
              (f.app ⟨b'⟩).toFunctor.map (αA (v.unop ≫ u)).hom) ≫
              (f.app ⟨b'⟩).toFunctor.map ((t.app ⟨b'⟩).toFunctor.map (eqToHom heq)).fst
          rw [hetw]
          erw [Category.assoc, Category.assoc]
          erw [hmap_w v ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩) ⟨⟨u ≫ qA⟩⟩ (αA u)]
          simp only [Category.assoc]
          erw [← Category.assoc ((f.app ⟨b'⟩).toFunctor.map et.hom.fst),
            ← (f.app ⟨b'⟩).toFunctor.map_comp, hα_nat v u,
            (f.app ⟨b'⟩).toFunctor.map_comp, (f.app ⟨b'⟩).toFunctor.map_comp]
          simp only [Category.assoc]
          erw [hcancel_tS, Category.comp_id]
          rfl }
    let toSrc_obj : ∀ {b : Scheme.{u}ᵒᵖ}
        (r : CategoricalPullback (L.app ⟨b⟩).toFunctor (tA.app ⟨b⟩).toFunctor),
        CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor :=
      fun {b} r => ⟨r.fst.snd, ⟨⟨r.snd.down.as ≫ qA⟩⟩,
        r.fst.iso.symm ≪≫ (f.app ⟨b⟩).toFunctor.mapIso
          ((eFst r.fst).symm ≪≫ (mkCP r.iso).1 ≪≫ αA r.snd.down.as)⟩
    let toSrc : R.space ⟶ Q.space :=
      { app := fun b => TypeCat.ofHom (fun z => Q.pointOf (toSrc_obj (R.objOf z)))
        naturality := fun {b b'} v => by
          ext z
          change Q.pointOf (toSrc_obj (R.objOf (R.space.map v z))) =
            Q.space.map v (Q.pointOf (toSrc_obj (R.objOf z)))
          rw [← Q.pointOf_restrict v (toSrc_obj (R.objOf z))]
          apply Q.pointOf_eq_iff.2
          have hR_nat : Nonempty (R.objOf (R.space.map v z) ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} L tA v).obj (R.objOf z)) :=
            R.pointOf_eq_iff.1 (by rw [R.pointOf_objOf, R.pointOf_restrict, R.pointOf_objOf])
          obtain ⟨eR⟩ := hR_nat
          let r' := R.objOf (R.space.map v z)
          let r := R.objOf z
          have hu : r'.snd.down.as = v.unop ≫ r.snd.down.as := hom_eq (yoneda.obj A) eR.hom.snd
          have heq : (⟨⟨r'.snd.down.as ≫ qA⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩) =
              ⟨⟨v.unop ≫ r.snd.down.as ≫ qA⟩⟩ :=
            ULift.ext (Discrete.ext (by rw [hu, Category.assoc]))
          refine ⟨CategoricalPullback.mkIso (mkCP (mkCP eR).1).2 (eqToIso heq) ?_⟩
          have herw : (augS.app ⟨b'⟩).toFunctor.map eR.hom.fst.snd =
              r'.fst.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map eR.hom.fst.fst ≫
                (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f augS v r.fst).hom := by
            erw [Iso.eq_inv_comp]
            exact eR.hom.fst.w.symm
          have hstep : eR.hom.fst.fst ≫
              (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                ((eFst r.fst).inv ≫ r.iso.hom.fst ≫ (αA r.snd.down.as).hom) =
              ((eFst r'.fst).inv ≫ r'.iso.hom.fst ≫ (αA r'.snd.down.as).hom) ≫
                ((t.app ⟨b'⟩).toFunctor.map (eqToHom heq)).fst ≫
                ((t.naturality v.toLoc).hom.toNatTrans.app ⟨⟨r.snd.down.as ≫ qA⟩⟩).fst := by
            have h1 : (eFst r'.fst).hom ≫ eR.hom.fst.fst ≫
                (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (eFst r.fst).inv =
                ((L.app ⟨b'⟩).toFunctor.map eR.hom.fst).fst ≫
                  ((L.naturality v.toLoc).hom.toNatTrans.app r.fst).fst := by
              have hnat : ((L.app ⟨b'⟩).toFunctor.map eR.hom.fst).fst ≫
                  (eFst ((W.map v.toLoc).toFunctor.obj r.fst)).hom =
                  (eFst r'.fst).hom ≫ eR.hom.fst.fst :=
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverFst ⟨b'⟩)).hom.naturality
                  eR.hom.fst)
              have h2 := heFst_nat v r.fst
              erw [← Category.assoc, ← hnat, Category.assoc, ← h2, Category.assoc,
                ← CategoryTheory.Functor.map_comp, (eFst r.fst).hom_inv_id,
                CategoryTheory.Functor.map_id, Category.comp_id]
              rfl
            have h1' : eR.hom.fst.fst ≫
                (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (eFst r.fst).inv =
                (eFst r'.fst).inv ≫ ((L.app ⟨b'⟩).toFunctor.map eR.hom.fst).fst ≫
                  ((L.naturality v.toLoc).hom.toNatTrans.app r.fst).fst := by
              erw [Iso.eq_inv_comp]; exact h1
            have hrw : ((L.app ⟨b'⟩).toFunctor.map eR.hom.fst).fst ≫
                ((L.naturality v.toLoc).hom.toNatTrans.app r.fst).fst ≫
                (X.toSchPseudofunctor.map v.toLoc).toFunctor.map r.iso.hom.fst =
                r'.iso.hom.fst ≫ ((tA.app ⟨b'⟩).toFunctor.map eR.hom.snd).fst ≫
                  ((tA.naturality v.toLoc).hom.toNatTrans.app r.snd).fst := by
              have hw := congrArg CategoricalPullback.Hom.fst eR.hom.w
              have hmi := congrArg CategoricalPullback.Hom.fst
                (TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} L tA v r)
              change ((L.app ⟨b'⟩).toFunctor.map eR.hom.fst).fst ≫
                  ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} L tA v r).hom).fst =
                r'.iso.hom.fst ≫ ((tA.app ⟨b'⟩).toFunctor.map eR.hom.snd).fst at hw
              have htc : ((tA.naturality v.toLoc).inv.toNatTrans.app r.snd).fst ≫
                  ((tA.naturality v.toLoc).hom.toNatTrans.app r.snd).fst = 𝟙 _ :=
                congrArg CategoricalPullback.Hom.fst
                  (Cat.Hom.inv_hom_id_toNatTrans_app (tA.naturality v.toLoc) r.snd)
              have hw' := congrArg (· ≫ ((tA.naturality v.toLoc).hom.toNatTrans.app r.snd).fst) hw
              rw [hmi] at hw'
              change (((L.app ⟨b'⟩).toFunctor.map eR.hom.fst).fst ≫
                  ((L.naturality v.toLoc).hom.toNatTrans.app r.fst).fst ≫
                  (X.toSchPseudofunctor.map v.toLoc).toFunctor.map r.iso.hom.fst ≫
                  ((tA.naturality v.toLoc).inv.toNatTrans.app r.snd).fst) ≫
                  ((tA.naturality v.toLoc).hom.toNatTrans.app r.snd).fst = _ at hw'
              erw [Category.assoc, Category.assoc, Category.assoc, htc, Category.comp_id] at hw'
              exact hw'.trans (Category.assoc _ _ _)
            have hαe : ((tA.app ⟨b'⟩).toFunctor.map eR.hom.snd).fst ≫
                ((tA.naturality v.toLoc).hom.toNatTrans.app r.snd).fst ≫
                (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (αA r.snd.down.as).hom =
                (αA r'.snd.down.as).hom ≫
                  ((t.app ⟨b'⟩).toFunctor.map (eqToHom heq)).fst ≫
                  ((t.naturality v.toLoc).hom.toNatTrans.app ⟨⟨r.snd.down.as ≫ qA⟩⟩).fst := by
              have hnatα : ((tA.app ⟨b'⟩).toFunctor.map eR.hom.snd).fst ≫ (αA (v.unop ≫ r.snd.down.as)).hom =
                  (αA r'.snd.down.as).hom ≫ ((t.app ⟨b'⟩).toFunctor.map ((iA.app ⟨b'⟩).toFunctor.map eR.hom.snd)).fst :=
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hα ⟨b'⟩)).hom.naturality eR.hom.snd
              let heq_assoc : (⟨⟨(v.unop ≫ r.snd.down.as) ≫ qA⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩) =
                  ⟨⟨v.unop ≫ r.snd.down.as ≫ qA⟩⟩ := ULift.ext (Discrete.ext (Category.assoc _ _ _))
              erw [hα_nat v r.snd.down.as]
              erw [← Category.assoc (((tA.app ⟨b'⟩).toFunctor.map eR.hom.snd).fst), hnatα]
              erw [Category.assoc, ← Category.assoc (((t.app ⟨b'⟩).toFunctor.map ((iA.app ⟨b'⟩).toFunctor.map eR.hom.snd)).fst)]
              apply congrArg ((αA r'.snd.down.as).hom ≫ ·)
              apply congrArg (· ≫ _)
              change ((t.app ⟨b'⟩).toFunctor.map _ ≫ (t.app ⟨b'⟩).toFunctor.map _).fst = _
              erw [← (t.app ⟨b'⟩).toFunctor.map_comp]
              exact congrArg (fun m => ((t.app ⟨b'⟩).toFunctor.map m).fst) Discrete.hom_eq
            erw [(X.toSchPseudofunctor.map v.toLoc).toFunctor.map_comp,
              (X.toSchPseudofunctor.map v.toLoc).toFunctor.map_comp]
            erw [← Category.assoc eR.hom.fst.fst, h1']
            have hrw' : ((L.app ⟨b'⟩).toFunctor.map eR.hom.fst).fst ≫
                ((L.naturality v.toLoc).hom.toNatTrans.app r.fst).fst ≫
                (X.toSchPseudofunctor.map v.toLoc).toFunctor.map r.iso.hom.fst =
                r'.iso.hom.fst ≫ ((tA.app ⟨b'⟩).toFunctor.map eR.hom.snd).fst ≫
                ((tA.naturality v.toLoc).hom.toNatTrans.app r.snd).fst := hrw
            erw [Category.assoc (eFst r'.fst).inv,
              Category.assoc ((L.app ⟨b'⟩).toFunctor.map eR.hom.fst).fst,
              ← Category.assoc ((L.naturality v.toLoc).hom.toNatTrans.app r.fst).fst,
              ← Category.assoc ((L.app ⟨b'⟩).toFunctor.map eR.hom.fst).fst,
              hrw', Category.assoc, Category.assoc, hαe]
            erw [Category.assoc, Category.assoc]
            rfl
          change (augS.app ⟨b'⟩).toFunctor.map eR.hom.fst.snd ≫
              (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v (toSrc_obj r)).hom =
            (r'.fst.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map
              ((eFst r'.fst).inv ≫ r'.iso.hom.fst ≫ (αA r'.snd.down.as).hom)) ≫
              (f.app ⟨b'⟩).toFunctor.map ((t.app ⟨b'⟩).toFunctor.map (eqToHom heq)).fst
          calc (augS.app ⟨b'⟩).toFunctor.map eR.hom.fst.snd ≫
                (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v (toSrc_obj r)).hom
              = r'.fst.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map eR.hom.fst.fst ≫
                  ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f augS v r.fst).hom ≫
                  (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v (toSrc_obj r)).hom) := by
                    rw [herw]; exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
            _ = r'.fst.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map
                  (eR.hom.fst.fst ≫ (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                    ((eFst r.fst).inv ≫ r.iso.hom.fst ≫ (αA r.snd.down.as).hom)) ≫
                  (f.naturality v.toLoc).hom.toNatTrans.app
                    ((t.app ⟨b⟩).toFunctor.obj ⟨⟨r.snd.down.as ≫ qA⟩⟩).fst ≫
                  (tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨r.snd.down.as ≫ qA⟩⟩ := by
                    erw [hmap_w v r.fst ⟨⟨r.snd.down.as ≫ qA⟩⟩ ((eFst r.fst).symm ≪≫ (mkCP r.iso).1 ≪≫ αA r.snd.down.as),
                      ← Category.assoc ((f.app ⟨b'⟩).toFunctor.map eR.hom.fst.fst),
                      ← CategoryTheory.Functor.map_comp]
                    rfl
            _ = _ := by
                    erw [hstep, (f.app ⟨b'⟩).toFunctor.map_comp, (f.app ⟨b'⟩).toFunctor.map_comp,
                      (f.app ⟨b'⟩).toFunctor.map_comp, (f.app ⟨b'⟩).toFunctor.map_comp]
                    simp only [Category.assoc]
                    erw [hcancel_tS, Category.comp_id]
                    rfl }
    have hw : toSrc ≫ LQ = R.toBase ≫ aA := by
      ext b z
      have : (Q.equiv b).IsEquivalence := Q.isEquivalence b
      let r := R.objOf z
      change LQ.app b (Q.pointOf (toSrc_obj r)) = Q.pointOf (aA_obj (R.toBase.app b z))
      rw [hLQ_app]
      apply Q.pointOf_eq_iff.2
      have heQ : Q.objOf (Q.pointOf (toSrc_obj r)) ≅ toSrc_obj r :=
        (Q.equiv b).asEquivalence.counitIso.app (toSrc_obj r)
      let eW0 : toW (toSrc_obj r) ≅ r.fst :=
        CategoricalPullback.mkIso ((αA r.snd.down.as).symm ≪≫ (mkCP r.iso).1.symm ≪≫ eFst r.fst)
          (Iso.refl _) (by
            dsimp only [toW, toSrc_obj, Iso.symm, Iso.trans, Iso.refl,
              CategoryTheory.Functor.mapIso]
            erw [(f.app ⟨b⟩).toFunctor.map_comp, (f.app ⟨b⟩).toFunctor.map_comp,
              (f.app ⟨b⟩).toFunctor.map_comp, (f.app ⟨b⟩).toFunctor.map_comp,
              (augS.app ⟨b⟩).toFunctor.map_id, Category.comp_id]
            simp only [Category.assoc]
            erw [Category.assoc, Category.assoc]
            rfl)
      let eW : toW (Q.objOf (Q.pointOf (toSrc_obj r))) ≅ r.fst := toWIso heQ ≪≫ eW0
      let eL : (L.app ⟨b⟩).toFunctor.obj (toW (Q.objOf (Q.pointOf (toSrc_obj r)))) ≅
          (tA.app ⟨b⟩).toFunctor.obj ⟨⟨R.toBase.app b z⟩⟩ :=
        (L.app ⟨b⟩).toFunctor.mapIso eW ≪≫ r.iso
      let hsnd : (Q.objOf (Q.pointOf (toSrc_obj r))).snd ≅ ⟨⟨R.toBase.app b z ≫ qA⟩⟩ :=
        (mkCP heQ).2 ≪≫ eqToIso (ULift.ext (Discrete.ext (by
          exact congrArg (· ≫ qA) (R.toBase_app b z).symm)))
      refine ⟨CategoricalPullback.mkIso (mkCP eL).2 hsnd ?_⟩
      let c' := Q.objOf (Q.pointOf (toSrc_obj r))
      have heLw : (augS.app ⟨b⟩).toFunctor.map eL.hom.snd ≫
          ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨R.toBase.app b z⟩⟩).iso.inv =
          ((L.app ⟨b⟩).toFunctor.obj (toW c')).iso.inv ≫ (f.app ⟨b⟩).toFunctor.map eL.hom.fst := by
        have hw0 : ((L.app ⟨b⟩).toFunctor.obj (toW c')).iso.hom ≫
            (augS.app ⟨b⟩).toFunctor.map eL.hom.snd =
            (f.app ⟨b⟩).toFunctor.map eL.hom.fst ≫
            ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨R.toBase.app b z⟩⟩).iso.hom := eL.hom.w.symm
        calc (augS.app ⟨b⟩).toFunctor.map eL.hom.snd ≫
              ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨R.toBase.app b z⟩⟩).iso.inv
            = ((L.app ⟨b⟩).toFunctor.obj (toW c')).iso.inv ≫
              (((L.app ⟨b⟩).toFunctor.obj (toW c')).iso.hom ≫
                (augS.app ⟨b⟩).toFunctor.map eL.hom.snd) ≫
              ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨R.toBase.app b z⟩⟩).iso.inv := by
                exact (Category.id_comp _).symm.trans
                  (by rw [← Iso.inv_hom_id ((L.app ⟨b⟩).toFunctor.obj (toW c')).iso]; simp only [Category.assoc])
          _ = ((L.app ⟨b⟩).toFunctor.obj (toW c')).iso.inv ≫
              (f.app ⟨b⟩).toFunctor.map eL.hom.fst ≫
              (((tA.app ⟨b⟩).toFunctor.obj ⟨⟨R.toBase.app b z⟩⟩).iso.hom ≫
                ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨R.toBase.app b z⟩⟩).iso.inv) := by
                rw [hw0, Category.assoc]
          _ = _ := by rw [Iso.hom_inv_id, Category.comp_id]
      have hfst : eL.hom.fst ≫ (αA (R.toBase.app b z)).hom =
          (eFst (toW c')).hom ≫ ((t.app ⟨b⟩).toFunctor.map hsnd.hom).fst := by
        have hnat : ((L.app ⟨b⟩).toFunctor.map eW.hom).fst ≫ (eFst r.fst).hom =
            (eFst (toW c')).hom ≫ eW.hom.fst :=
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverFst ⟨b⟩)).hom.naturality eW.hom)
        have hnat' : ((L.app ⟨b⟩).toFunctor.map eW.hom).fst =
            ((eFst (toW c')).hom ≫ eW.hom.fst) ≫ (eFst r.fst).inv :=
          (Iso.eq_comp_inv (eFst r.fst)).mpr hnat
        change (((L.app ⟨b⟩).toFunctor.map eW.hom).fst ≫ r.iso.hom.fst) ≫
            (αA (R.toBase.app b z)).hom = _
        rw [hnat']
        have hrc : r.iso.inv.fst ≫ r.iso.hom.fst = 𝟙 _ :=
          congrArg CategoricalPullback.Hom.fst r.iso.inv_hom_id
        have hbase : r.snd.down.as = R.toBase.app b z := (R.toBase_app b z).symm
        have heWf : eW.hom.fst = ((t.app ⟨b⟩).toFunctor.map heQ.hom.snd).fst ≫
            (αA r.snd.down.as).inv ≫ r.iso.inv.fst ≫ (eFst r.fst).hom := rfl
        rw [heWf]
        have hstep_w : ((((eFst (toW c')).hom ≫
              ((t.app ⟨b⟩).toFunctor.map heQ.hom.snd).fst ≫
              (αA r.snd.down.as).inv ≫ r.iso.inv.fst ≫ (eFst r.fst).hom) ≫
            (eFst r.fst).inv) ≫ r.iso.hom.fst) ≫ (αA (R.toBase.app b z)).hom =
          (eFst (toW c')).hom ≫ ((t.app ⟨b⟩).toFunctor.map heQ.hom.snd).fst ≫
            (αA r.snd.down.as).inv ≫ (αA (R.toBase.app b z)).hom := by
          have hl : ∀ {C : Type _} [Category C] {X₁ X₂ X₃ X₄ X₅ X₆ X₇ : C}
              (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄) (d : X₄ ⟶ X₅) (e : X₅ ⟶ X₆)
              (e' : X₆ ⟶ X₅) (d' : X₅ ⟶ X₄) (f : X₄ ⟶ X₇),
              e ≫ e' = 𝟙 X₅ → d ≫ d' = 𝟙 X₄ →
              ((((a ≫ b ≫ c ≫ d ≫ e) ≫ e') ≫ d') ≫ f) = a ≫ b ≫ c ≫ f := by
            intro C _ X₁ X₂ X₃ X₄ X₅ X₆ X₇ a b c d e e' d' f hee hdd
            simp only [Category.assoc]
            rw [← Category.assoc e, hee, Category.id_comp, ← Category.assoc d, hdd, Category.id_comp]
          exact hl _ _ _ _ _ _ _ _ (eFst r.fst).hom_inv_id hrc
        erw [hstep_w]
        have hαeq : (αA r.snd.down.as).inv ≫ (αA (R.toBase.app b z)).hom =
            ((t.app ⟨b⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext (by rw [hbase])) :
              (⟨⟨r.snd.down.as ≫ qA⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) =
                ⟨⟨R.toBase.app b z ≫ qA⟩⟩))).fst := by
          erw [Iso.inv_hom_id, eqToHom_refl, (t.app ⟨b⟩).toFunctor.map_id]
          rfl
        rw [hαeq]
        congr 1
        change ((t.app ⟨b⟩).toFunctor.map heQ.hom.snd ≫ (t.app ⟨b⟩).toFunctor.map _).fst = _
        erw [← (t.app ⟨b⟩).toFunctor.map_comp]
        exact congrArg (fun m => ((t.app ⟨b⟩).toFunctor.map m).fst) Discrete.hom_eq
      change (augS.app ⟨b⟩).toFunctor.map eL.hom.snd ≫
          ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨R.toBase.app b z⟩⟩).iso.inv ≫
          (f.app ⟨b⟩).toFunctor.map (αA (R.toBase.app b z)).hom =
        (((L.app ⟨b⟩).toFunctor.obj (toW c')).iso.inv ≫
          (f.app ⟨b⟩).toFunctor.map (eFst (toW c')).hom) ≫
          (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map hsnd.hom).fst
      rw [← Category.assoc, heLw, Category.assoc, ← Functor.map_comp, hfst, Functor.map_comp,
        Category.assoc]
    let liftMap : R.space ⟶ pullback LQ aA := pullback.lift toSrc R.toBase hw
    have hlift_iso : IsIso liftMap := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro b
      rw [isIso_iff_bijective]
      have : (R.equiv b).IsEquivalence := R.isEquivalence b
      have : (Q.equiv b).IsEquivalence := Q.isEquivalence b
      constructor
      · intro z₁ z₂ hz
        have h1 : Q.pointOf (toSrc_obj (R.objOf z₁)) = Q.pointOf (toSrc_obj (R.objOf z₂)) := by
          have hl₁ := congrArg (fun m => m.app b z₁) (pullback.lift_fst toSrc R.toBase hw)
          have hl₂ := congrArg (fun m => m.app b z₂) (pullback.lift_fst toSrc R.toBase hw)
          exact hl₁.symm.trans ((congrArg ((pullback.fst LQ aA).app b) hz).trans hl₂)
        have h2 : R.toBase.app b z₁ = R.toBase.app b z₂ := by
          have hl₁ := congrArg (fun m => m.app b z₁) (pullback.lift_snd toSrc R.toBase hw)
          have hl₂ := congrArg (fun m => m.app b z₂) (pullback.lift_snd toSrc R.toBase hw)
          exact hl₁.symm.trans ((congrArg ((pullback.snd LQ aA).app b) hz).trans hl₂)
        obtain ⟨eQ⟩ := Q.pointOf_eq_iff.1 h1
        let r₁ := R.objOf z₁
        let r₂ := R.objOf z₂
        have hu : r₁.snd.down.as = r₂.snd.down.as := by
          exact (R.toBase_app b z₁).symm.trans (h2.trans (R.toBase_app b z₂))
        let es : r₁.snd ≅ r₂.snd := eqToIso (ULift.ext (Discrete.ext hu))
        let ex : r₁.fst.fst ≅ r₂.fst.fst :=
          (eFst r₁.fst).symm ≪≫ (mkCP r₁.iso).1 ≪≫
            (mkCP ((tA.app ⟨b⟩).toFunctor.mapIso es)).1 ≪≫ (mkCP r₂.iso).1.symm ≪≫ eFst r₂.fst
        let ew : r₁.fst ≅ r₂.fst := CategoricalPullback.mkIso ex (mkCP eQ).1 (by
          have hqw := eQ.hom.w
          have hαeq : (αA r₁.snd.down.as).hom ≫ ((t.app ⟨b⟩).toFunctor.map eQ.hom.snd).fst =
              ((tA.app ⟨b⟩).toFunctor.map es.hom).fst ≫ (αA r₂.snd.down.as).hom := by
            have hnat := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hα ⟨b⟩)).hom.naturality es.hom
            have heqs : eQ.hom.snd =
                ((iA.app ⟨b⟩).toFunctor.map es.hom) := Discrete.hom_eq
            rw [heqs]
            exact hnat.symm
          have hrc : r₂.iso.hom.fst ≫ r₂.iso.inv.fst = 𝟙 _ :=
            congrArg CategoricalPullback.Hom.fst r₂.iso.hom_inv_id
          have hqw' : (augS.app ⟨b⟩).toFunctor.map eQ.hom.fst ≫ r₂.fst.iso.inv ≫
              (f.app ⟨b⟩).toFunctor.map ((eFst r₂.fst).inv ≫ r₂.iso.hom.fst ≫ (αA r₂.snd.down.as).hom) =
              r₁.fst.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map ((eFst r₁.fst).inv ≫ r₁.iso.hom.fst) ≫
              (f.app ⟨b⟩).toFunctor.map ((tA.app ⟨b⟩).toFunctor.map es.hom).fst ≫
              (f.app ⟨b⟩).toFunctor.map (αA r₂.snd.down.as).hom := by
            change (augS.app ⟨b⟩).toFunctor.map eQ.hom.fst ≫ r₂.fst.iso.inv ≫
              (f.app ⟨b⟩).toFunctor.map ((eFst r₂.fst).inv ≫ r₂.iso.hom.fst ≫ (αA r₂.snd.down.as).hom) =
              (r₁.fst.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map
                ((eFst r₁.fst).inv ≫ r₁.iso.hom.fst ≫ (αA r₁.snd.down.as).hom)) ≫
              (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map eQ.hom.snd).fst at hqw
            rw [hqw]
            simp only [CategoryTheory.Functor.map_comp, Category.assoc]
            congr 2
            have hm1 : (f.app ⟨b⟩).toFunctor.map (r₁.iso.hom.fst ≫ (αA r₁.snd.down.as).hom) =
                (f.app ⟨b⟩).toFunctor.map r₁.iso.hom.fst ≫
                  (f.app ⟨b⟩).toFunctor.map (αA r₁.snd.down.as).hom :=
              (f.app ⟨b⟩).toFunctor.map_comp _ _
            erw [hm1, Category.assoc]
            congr 1
            erw [← (f.app ⟨b⟩).toFunctor.map_comp, hαeq, (f.app ⟨b⟩).toFunctor.map_comp]
          have h2' := congrArg (r₁.fst.iso.hom ≫ · ≫
            (f.app ⟨b⟩).toFunctor.map (αA r₂.snd.down.as).inv ≫
            (f.app ⟨b⟩).toFunctor.map r₂.iso.inv.fst ≫
            (f.app ⟨b⟩).toFunctor.map (eFst r₂.fst).hom ≫ r₂.fst.iso.hom) hqw'
          symm
          change r₁.fst.iso.hom ≫ (augS.app ⟨b⟩).toFunctor.map eQ.hom.fst =
            (f.app ⟨b⟩).toFunctor.map ((eFst r₁.fst).inv ≫ r₁.iso.hom.fst ≫
              ((tA.app ⟨b⟩).toFunctor.map es.hom).fst ≫ r₂.iso.inv.fst ≫ (eFst r₂.fst).hom) ≫
            r₂.fst.iso.hom
          simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc,
            Iso.inv_hom_id_assoc] at h2' ⊢
          have hmf2 : (f.app ⟨b⟩).toFunctor.map (r₂.iso.hom.fst ≫ (αA r₂.snd.down.as).hom) =
              (f.app ⟨b⟩).toFunctor.map r₂.iso.hom.fst ≫
                (f.app ⟨b⟩).toFunctor.map (αA r₂.snd.down.as).hom :=
            CategoryTheory.Functor.map_comp (f.app ⟨b⟩).toFunctor _ _
          erw [hmf2] at h2'
          simp only [Category.assoc] at h2'
          have hc1 : (f.app ⟨b⟩).toFunctor.map (αA r₂.snd.down.as).hom ≫
              (f.app ⟨b⟩).toFunctor.map (αA r₂.snd.down.as).inv = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
          have hc2 : (f.app ⟨b⟩).toFunctor.map r₂.iso.hom.fst ≫
              (f.app ⟨b⟩).toFunctor.map r₂.iso.inv.fst = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp, hrc, CategoryTheory.Functor.map_id]
          have hc3 : (f.app ⟨b⟩).toFunctor.map (eFst r₂.fst).inv ≫
              (f.app ⟨b⟩).toFunctor.map (eFst r₂.fst).hom = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
          erw [← Category.assoc ((f.app ⟨b⟩).toFunctor.map (αA r₂.snd.down.as).hom), hc1, Category.id_comp,
            ← Category.assoc ((f.app ⟨b⟩).toFunctor.map r₂.iso.hom.fst), hc2, Category.id_comp,
            ← Category.assoc ((f.app ⟨b⟩).toFunctor.map (eFst r₂.fst).inv), hc3, Category.id_comp,
            Iso.inv_hom_id, Category.comp_id] at h2'
          exact h2')
        rw [← R.pointOf_objOf z₁, ← R.pointOf_objOf z₂]
        apply R.pointOf_eq_iff.2
        refine ⟨CategoricalPullback.mkIso ew es ?_⟩
        have hkfst : ((L.app ⟨b⟩).toFunctor.map ew.hom ≫ r₂.iso.hom).fst =
            (r₁.iso.hom ≫ (tA.app ⟨b⟩).toFunctor.map es.hom).fst := by
          have hnat := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverFst ⟨b⟩)).hom.naturality ew.hom)
          have h1' : ((L.app ⟨b⟩).toFunctor.map ew.hom).fst =
              ((eFst r₁.fst).hom ≫ ex.hom) ≫ (eFst r₂.fst).inv :=
            (Iso.eq_comp_inv (eFst r₂.fst)).mpr hnat
          have hrc : r₂.iso.inv.fst ≫ r₂.iso.hom.fst = 𝟙 _ :=
            congrArg CategoricalPullback.Hom.fst r₂.iso.inv_hom_id
          change ((L.app ⟨b⟩).toFunctor.map ew.hom).fst ≫ r₂.iso.hom.fst =
            r₁.iso.hom.fst ≫ ((tA.app ⟨b⟩).toFunctor.map es.hom).fst
          rw [h1']
          dsimp only [ex, mkCP, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
          rw [hrc, Category.comp_id]
        let mkQHom : ∀ (k : (tA.app ⟨b⟩).toFunctor.obj r₁.snd ⟶ (tA.app ⟨b⟩).toFunctor.obj r₂.snd),
            k.fst = ((tA.app ⟨b⟩).toFunctor.map es.hom).fst →
            CategoricalPullback.Hom (aA_obj r₁.snd.down.as) (aA_obj r₂.snd.down.as) := fun k hk =>
          { fst := k.snd
            snd := eqToHom (ULift.ext (Discrete.ext (by rw [hu])))
            w := by
              have hkw : (augS.app ⟨b⟩).toFunctor.map k.snd ≫
                  ((tA.app ⟨b⟩).toFunctor.obj r₂.snd).iso.inv =
                  ((tA.app ⟨b⟩).toFunctor.obj r₁.snd).iso.inv ≫ (f.app ⟨b⟩).toFunctor.map k.fst := by
                have hk0 : ((tA.app ⟨b⟩).toFunctor.obj r₁.snd).iso.hom ≫
                    (augS.app ⟨b⟩).toFunctor.map k.snd =
                    (f.app ⟨b⟩).toFunctor.map k.fst ≫
                    ((tA.app ⟨b⟩).toFunctor.obj r₂.snd).iso.hom := k.w.symm
                calc (augS.app ⟨b⟩).toFunctor.map k.snd ≫
                      ((tA.app ⟨b⟩).toFunctor.obj r₂.snd).iso.inv
                    = ((tA.app ⟨b⟩).toFunctor.obj r₁.snd).iso.inv ≫
                      (((tA.app ⟨b⟩).toFunctor.obj r₁.snd).iso.hom ≫
                        (augS.app ⟨b⟩).toFunctor.map k.snd) ≫
                      ((tA.app ⟨b⟩).toFunctor.obj r₂.snd).iso.inv := by
                        exact (Category.id_comp _).symm.trans
                          (by rw [← Iso.inv_hom_id ((tA.app ⟨b⟩).toFunctor.obj r₁.snd).iso]; simp only [Category.assoc])
                  _ = ((tA.app ⟨b⟩).toFunctor.obj r₁.snd).iso.inv ≫
                      (f.app ⟨b⟩).toFunctor.map k.fst ≫
                      (((tA.app ⟨b⟩).toFunctor.obj r₂.snd).iso.hom ≫
                        ((tA.app ⟨b⟩).toFunctor.obj r₂.snd).iso.inv) := by
                        rw [hk0, Category.assoc]
                  _ = _ := by rw [Iso.hom_inv_id, Category.comp_id]
              have hαeq : ((tA.app ⟨b⟩).toFunctor.map es.hom).fst ≫ (αA r₂.snd.down.as).hom =
                  (αA r₁.snd.down.as).hom ≫
                    ((t.app ⟨b⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext (by rw [hu]))))).fst := by
                have hnat := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hα ⟨b⟩)).hom.naturality es.hom
                refine hnat.trans ?_
                have hdeq : (iA.app ⟨b⟩).toFunctor.map es.hom =
                    eqToHom (show @Eq ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
                      ((iA.app ⟨b⟩).toFunctor.obj r₁.snd) ((iA.app ⟨b⟩).toFunctor.obj r₂.snd) from
                      ULift.ext (Discrete.ext (congrArg (· ≫ qA) hu))) :=
                  Discrete.hom_eq
                exact congrArg (fun m => (αA r₁.snd.down.as).hom ≫ ((t.app ⟨b⟩).toFunctor.map m).fst) hdeq
              change (augS.app ⟨b⟩).toFunctor.map k.snd ≫
                  ((tA.app ⟨b⟩).toFunctor.obj r₂.snd).iso.inv ≫
                  (f.app ⟨b⟩).toFunctor.map (αA r₂.snd.down.as).hom =
                (((tA.app ⟨b⟩).toFunctor.obj r₁.snd).iso.inv ≫
                  (f.app ⟨b⟩).toFunctor.map (αA r₁.snd.down.as).hom) ≫
                  (f.app ⟨b⟩).toFunctor.map
                    ((t.app ⟨b⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext (by rw [hu]))))).fst
              rw [← Category.assoc, hkw, Category.assoc, Category.assoc]
              congr 1
              erw [← (f.app ⟨b⟩).toFunctor.map_comp, hk, hαeq, (f.app ⟨b⟩).toFunctor.map_comp] }
        let k₁ := r₁.iso.inv ≫ (L.app ⟨b⟩).toFunctor.map ew.hom ≫ r₂.iso.hom
        let k₂ := (tA.app ⟨b⟩).toFunctor.map es.hom
        have hk₁ : k₁.fst = k₂.fst := by
          have hrc : r₁.iso.inv.fst ≫ r₁.iso.hom.fst = 𝟙 _ :=
            congrArg CategoricalPullback.Hom.fst r₁.iso.inv_hom_id
          change r₁.iso.inv.fst ≫ ((L.app ⟨b⟩).toFunctor.map ew.hom ≫ r₂.iso.hom).fst = _
          rw [hkfst]
          change r₁.iso.inv.fst ≫ r₁.iso.hom.fst ≫ k₂.fst = _
          rw [← Category.assoc, hrc, Category.id_comp]
        have hksnd' : k₁.snd = k₂.snd :=
          congrArg CategoricalPullback.Hom.fst
            ((Q.subsingleton_hom b _ _).elim (mkQHom k₁ hk₁) (mkQHom k₂ rfl))
        have hksnd : ((L.app ⟨b⟩).toFunctor.map ew.hom ≫ r₂.iso.hom).snd =
            (r₁.iso.hom ≫ (tA.app ⟨b⟩).toFunctor.map es.hom).snd := by
          have hrc : r₁.iso.hom.snd ≫ r₁.iso.inv.snd = 𝟙 _ :=
            congrArg CategoricalPullback.Hom.snd r₁.iso.hom_inv_id
          change ((L.app ⟨b⟩).toFunctor.map ew.hom ≫ r₂.iso.hom).snd =
            r₁.iso.hom.snd ≫ k₂.snd
          rw [← hksnd']
          change _ = r₁.iso.hom.snd ≫ r₁.iso.inv.snd ≫ ((L.app ⟨b⟩).toFunctor.map ew.hom ≫ r₂.iso.hom).snd
          rw [← Category.assoc, hrc, Category.id_comp]
        exact CategoricalPullback.Hom.ext hkfst hksnd
      · intro p
        let q := (pullback.fst LQ aA).app b p
        let u := (pullback.snd LQ aA).app b p
        have hqu : LQ.app b q = aA.app b u :=
          congrArg (fun m => m.app b p) (pullback.condition (f := LQ) (g := aA))
        rw [hLQ_app] at hqu
        obtain ⟨eQ⟩ := Q.pointOf_eq_iff.1 hqu
        let c := Q.objOf q
        let eL : (L.app ⟨b⟩).toFunctor.obj (toW c) ≅ (tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩ :=
          CategoricalPullback.mkIso
            (eFst (toW c) ≪≫ (mkCP ((t.app ⟨b⟩).toFunctor.mapIso (mkCP eQ).2)).1 ≪≫ (αA u).symm)
            (mkCP eQ).1 (by
              have hqw := eQ.hom.w
              change (augS.app ⟨b⟩).toFunctor.map eQ.hom.fst ≫
                  (((tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).iso.inv ≫ (f.app ⟨b⟩).toFunctor.map (αA u).hom) =
                (((L.app ⟨b⟩).toFunctor.obj (toW c)).iso.inv ≫
                  (f.app ⟨b⟩).toFunctor.map (eFst (toW c)).hom) ≫
                  (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map eQ.hom.snd).fst at hqw
              have h1' := congrArg (fun m => ((L.app ⟨b⟩).toFunctor.obj (toW c)).iso.hom ≫ m ≫
                (f.app ⟨b⟩).toFunctor.map (αA u).inv ≫ ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).iso.hom) hqw
              have hc : (f.app ⟨b⟩).toFunctor.map (αA u).hom ≫
                  (f.app ⟨b⟩).toFunctor.map (αA u).inv = 𝟙 _ := by
                rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
              symm
              change ((L.app ⟨b⟩).toFunctor.obj (toW c)).iso.hom ≫
                  (augS.app ⟨b⟩).toFunctor.map eQ.hom.fst =
                (f.app ⟨b⟩).toFunctor.map ((eFst (toW c)).hom ≫
                  ((t.app ⟨b⟩).toFunctor.map eQ.hom.snd).fst ≫ (αA u).inv) ≫
                  ((tA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).iso.hom
              simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc] at h1' ⊢
              erw [← Category.assoc ((f.app ⟨b⟩).toFunctor.map (αA u).hom), hc, Category.id_comp,
                Iso.inv_hom_id, Category.comp_id] at h1'
              exact h1')
        let z := R.pointOf ⟨toW c, ⟨⟨u⟩⟩, eL⟩
        refine ⟨z, ?_⟩
        have hz_iso : R.objOf z ≅ ⟨toW c, ⟨⟨u⟩⟩, eL⟩ := (R.equiv b).asEquivalence.counitIso.app _
        have h1 : (pullback.fst LQ aA).app b (liftMap.app b z) = q := by
          have hl : (pullback.fst LQ aA).app b (liftMap.app b z) = toSrc.app b z :=
            congrArg (fun m : R.space ⟶ Q.space => m.app b z) (pullback.lift_fst toSrc R.toBase hw)
          rw [hl, ← Q.pointOf_objOf q]
          apply Q.pointOf_eq_iff.2
          have hu' : (R.objOf z).snd.down.as = u := hom_eq (yoneda.obj A) hz_iso.hom.snd
          let heq_q : (⟨⟨u ≫ qA⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) =
              ⟨⟨(R.objOf z).snd.down.as ≫ qA⟩⟩ :=
            ULift.ext (Discrete.ext (by rw [hu']))
          refine ⟨CategoricalPullback.mkIso (mkCP (mkCP hz_iso).1).2
            ((mkCP eQ).2 ≪≫ eqToIso heq_q).symm ?_⟩
          have hwz : (augS.app ⟨b⟩).toFunctor.map hz_iso.hom.fst.snd ≫ c.iso.hom =
              (R.objOf z).fst.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map hz_iso.hom.fst.fst :=
            (Iso.eq_inv_comp _).mpr (by
              have h := hz_iso.hom.fst.w.symm
              change (R.objOf z).fst.iso.hom ≫ (augS.app ⟨b⟩).toFunctor.map hz_iso.hom.fst.snd =
                (f.app ⟨b⟩).toFunctor.map hz_iso.hom.fst.fst ≫ c.iso.inv at h
              rw [← Category.assoc, h]
              exact (Category.assoc _ _ _).trans (by erw [Iso.inv_hom_id, Category.comp_id]))
          change (augS.app ⟨b⟩).toFunctor.map hz_iso.hom.fst.snd ≫ c.iso.hom =
            ((R.objOf z).fst.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map
              ((eFst (R.objOf z).fst).inv ≫ (R.objOf z).iso.hom.fst ≫
                (αA (R.objOf z).snd.down.as).hom)) ≫
              (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map
                (eqToHom (ULift.ext (Discrete.ext (by rw [hu']))) ≫ eQ.inv.snd)).fst
          rw [hwz, Category.assoc, ← CategoryTheory.Functor.map_comp]
          congr 2
          have hnat := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverFst ⟨b⟩)).hom.naturality
            hz_iso.hom.fst)
          have hrf : ((L.app ⟨b⟩).toFunctor.map hz_iso.hom.fst).fst ≫ eL.hom.fst =
              (R.objOf z).iso.hom.fst ≫ ((tA.app ⟨b⟩).toFunctor.map hz_iso.hom.snd).fst :=
            congrArg CategoricalPullback.Hom.fst hz_iso.hom.w
          have hαeq : ((tA.app ⟨b⟩).toFunctor.map hz_iso.hom.snd).fst ≫ (αA u).hom =
              (αA (R.objOf z).snd.down.as).hom ≫
                ((t.app ⟨b⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext (by rw [hu']))))).fst := by
            have hn := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hα ⟨b⟩)).hom.naturality
              hz_iso.hom.snd
            refine hn.trans ?_
            have hdeq : (iA.app ⟨b⟩).toFunctor.map hz_iso.hom.snd =
                eqToHom (show @Eq ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
                  ((iA.app ⟨b⟩).toFunctor.obj (R.objOf z).snd) ((iA.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩) from
                  ULift.ext (Discrete.ext (congrArg (· ≫ qA) hu'))) :=
              Discrete.hom_eq
            exact congrArg (fun m => (αA (R.objOf z).snd.down.as).hom ≫ ((t.app ⟨b⟩).toFunctor.map m).fst) hdeq
          have hqinv : ((t.app ⟨b⟩).toFunctor.map eQ.hom.snd).fst ≫
              ((t.app ⟨b⟩).toFunctor.map eQ.inv.snd).fst = 𝟙 _ := by
            change ((t.app ⟨b⟩).toFunctor.map eQ.hom.snd ≫ (t.app ⟨b⟩).toFunctor.map eQ.inv.snd).fst = _
            rw [← CategoryTheory.Functor.map_comp,
              show eQ.hom.snd ≫ eQ.inv.snd = 𝟙 _ from congrArg CategoricalPullback.Hom.snd eQ.hom_inv_id,
              CategoryTheory.Functor.map_id]; rfl
          rw [Category.assoc (eFst (R.objOf z).fst).inv]
          apply (Iso.eq_inv_comp (eFst (R.objOf z).fst)).mpr
          erw [← hnat]
          have hrf' := congrArg (· ≫ (αA u).hom ≫ ((t.app ⟨b⟩).toFunctor.map eQ.inv.snd).fst) hrf
          have heLf : eL.hom.fst = (eFst (toW c)).hom ≫
              ((t.app ⟨b⟩).toFunctor.map eQ.hom.snd).fst ≫ (αA u).inv := rfl
          rw [heLf] at hrf'
          simp only [Category.assoc, Iso.inv_hom_id_assoc] at hrf'
          rw [hqinv, Category.comp_id, ← Category.assoc ((tA.app ⟨b⟩).toFunctor.map hz_iso.hom.snd).fst,
            hαeq] at hrf'
          erw [Category.assoc (αA (R.objOf z).snd.down.as).hom] at hrf'
          erw [(t.app ⟨b⟩).toFunctor.map_comp]
          exact hrf'.trans (Category.assoc _ _ _).symm
        have h2 : (pullback.snd LQ aA).app b (liftMap.app b z) = u := by
          have hl : (pullback.snd LQ aA).app b (liftMap.app b z) = R.toBase.app b z :=
            congrArg (fun m : R.space ⟶ yoneda.obj A => m.app b z) (pullback.lift_snd toSrc R.toBase hw)
          rw [hl, R.toBase_app]
          exact hom_eq (yoneda.obj A) hz_iso.hom.snd
        apply yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply yonedaEquiv.injective; simpa [yonedaEquiv] using h1
        · apply yonedaEquiv.injective; simpa [yonedaEquiv] using h2
    have : IsIso liftMap := hlift_iso
    exact ⟨aA, toSrc, fun _ _ => rfl,
      IsPullback.of_iso_pullback ⟨hw⟩ (asIso liftMap) (pullback.lift_fst _ _ _)
        (pullback.lift_snd _ _ _)⟩
  exact hgoal qA tA hα R

/-- Two `M`-points of a fibre representation `Q` of `augS : V ⟶ S` over the same base map
`bM : M ⟶ T` with isomorphic `V`-components are related by an automorphism of the base-changed
presheaf `Q ×_T M` over `M`. -/
private theorem smoothFibre_aut_exists
    {S V : StackInGroupoids.{u}} (augS : StackInGroupoids.Hom V S)
    {T : Scheme.{u}} (tS : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (Q : SpaceRep augS tS)
    {M : Scheme.{u}} (bM : M ⟶ T)
    (q₁ q₂ : Q.space.obj (op M))
    (hq₁_base : (Q.objOf q₁).snd = ⟨⟨bM⟩⟩)
    (hq₂_base : (Q.objOf q₂).snd = ⟨⟨bM⟩⟩)
    (ev : (Q.objOf q₂).fst ≅ (Q.objOf q₁).fst) :
    ∃ Φ : pullback Q.toBase (yoneda.map bM) ≅ pullback Q.toBase (yoneda.map bM),
      Φ.hom ≫ pullback.snd Q.toBase (yoneda.map bM) = pullback.snd Q.toBase (yoneda.map bM) ∧
      ∀ x : (pullback Q.toBase (yoneda.map bM)).obj (op M),
        (pullback.fst Q.toBase (yoneda.map bM)).app (op M) x = q₁ →
        (pullback.snd Q.toBase (yoneda.map bM)).app (op M) x = 𝟙 M →
        (pullback.fst Q.toBase (yoneda.map bM)).app (op M) (Φ.hom.app (op M) x) = q₂ := by
  classical
  let mkCP {F₁ F₂ H : SchPseudofunctor.{u}} {α : F₁ ⟶ H} {β : F₂ ⟶ H} {b : Scheme.{u}ᵒᵖ}
      {c₁ c₂ : CategoricalPullback (α.app ⟨b⟩).toFunctor (β.app ⟨b⟩).toFunctor}
      (e : c₁ ≅ c₂) : (c₁.fst ≅ c₂.fst) × (c₁.snd ≅ c₂.snd) :=
    (⟨e.hom.fst, e.inv.fst, congrArg CategoricalPullback.Hom.fst e.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst e.inv_hom_id⟩,
     ⟨e.hom.snd, e.inv.snd, congrArg CategoricalPullback.Hom.snd e.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd e.inv_hom_id⟩)
  let iM := Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map bM)
  let sM : (schemeStack M).toSchPseudofunctor ⟶ S.toSchPseudofunctor := iM ≫ tS
  have hMb : (⟨⟨𝟙 M ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op M⟩) = ⟨⟨bM⟩⟩ :=
    ULift.ext (Discrete.ext (Category.id_comp _))
  let γ : (sM.app ⟨op M⟩).toFunctor.obj ⟨⟨𝟙 M⟩⟩ ≅ (sM.app ⟨op M⟩).toFunctor.obj ⟨⟨𝟙 M⟩⟩ :=
    (tS.app ⟨op M⟩).toFunctor.mapIso (eqToIso (hMb.trans hq₁_base.symm)) ≪≫
      (Q.objOf q₁).iso.symm ≪≫ (augS.app ⟨op M⟩).toFunctor.mapIso ev.symm ≪≫
      (Q.objOf q₂).iso ≪≫ (tS.app ⟨op M⟩).toFunctor.mapIso (eqToIso (hq₂_base.trans hMb.symm))
  let Γ : sM ≅ sM :=
    (Pseudofunctor.yonedaEquiv.{u + 1} S.toSchPseudofunctor M).fullyFaithfulFunctor.preimageIso γ
  let QM : SchemePresheaf.{u} := pullback Q.toBase (yoneda.map bM)
  let mkΦ : ∀ (Γ' : sM ≅ sM), QM ⟶ QM := fun Γ' =>
    let γ' {b : Scheme.{u}ᵒᵖ} (u : b.unop ⟶ M) :
        (tS.app ⟨b⟩).toFunctor.obj ⟨⟨u ≫ bM⟩⟩ ≅ (tS.app ⟨b⟩).toFunctor.obj ⟨⟨u ≫ bM⟩⟩ :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ' ⟨b⟩)).app ⟨⟨u⟩⟩
    let fObj {b : Scheme.{u}ᵒᵖ} (q : Q.space.obj b) (u : b.unop ⟶ M)
        (hqu : Q.toBase.app b q = u ≫ bM) :
        CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor :=
      let ept : (Q.objOf q).snd = ⟨⟨u ≫ bM⟩⟩ :=
        ULift.ext (Discrete.ext ((Q.toBase_app b q).symm.trans hqu))
      ⟨(Q.objOf q).fst, (Q.objOf q).snd,
        (Q.objOf q).iso ≪≫ (tS.app ⟨b⟩).toFunctor.mapIso (eqToIso ept) ≪≫ γ' u ≪≫
          (tS.app ⟨b⟩).toFunctor.mapIso (eqToIso ept.symm)⟩
    let toQ : QM ⟶ Q.space :=
      { app := fun b => TypeCat.ofHom (fun x =>
          Q.pointOf (fObj ((pullback.fst Q.toBase (yoneda.map bM)).app b x)
            ((pullback.snd Q.toBase (yoneda.map bM)).app b x)
            (congrArg (fun k => k.app b x) (pullback.condition (f := Q.toBase) (g := yoneda.map bM)))))
        naturality := fun {b b'} v => by
          ext x
          let q := (pullback.fst Q.toBase (yoneda.map bM)).app b x
          let u := (pullback.snd Q.toBase (yoneda.map bM)).app b x
          let q' := (pullback.fst Q.toBase (yoneda.map bM)).app b' (QM.map v x)
          let u' := (pullback.snd Q.toBase (yoneda.map bM)).app b' (QM.map v x)
          have hqu : Q.toBase.app b q = u ≫ bM :=
            congrArg (fun k => k.app b x) (pullback.condition (f := Q.toBase) (g := yoneda.map bM))
          have hqu' : Q.toBase.app b' q' = u' ≫ bM :=
            congrArg (fun k => k.app b' (QM.map v x))
              (pullback.condition (f := Q.toBase) (g := yoneda.map bM))
          have hqq' : q' = Q.space.map v q :=
            congrArg (fun k => k x) ((pullback.fst Q.toBase (yoneda.map bM)).naturality v)
          have huu' : u' = v.unop ≫ u :=
            congrArg (fun k => k x) ((pullback.snd Q.toBase (yoneda.map bM)).naturality v)
          change Q.pointOf (fObj q' u' hqu') = Q.space.map v (Q.pointOf (fObj q u hqu))
          rw [← Q.pointOf_restrict v (fObj q u hqu)]
          apply Q.pointOf_eq_iff.2
          have hQ_nat : Nonempty (Q.objOf q' ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} augS tS v).obj (Q.objOf q)) :=
            Q.pointOf_eq_iff.1 (by rw [hqq', Q.pointOf_objOf, Q.pointOf_restrict, Q.pointOf_objOf])
          obtain ⟨eQ⟩ := hQ_nat
          refine ⟨CategoricalPullback.mkIso (mkCP eQ).1 (mkCP eQ).2 ?_⟩
          let u0 : (schemeStack M).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨u⟩⟩
          have hnatΓ : (γ' (v.unop ≫ u)).hom ≫
              ((iM ≫ tS).naturality v.toLoc).hom.toNatTrans.app u0 =
              ((iM ≫ tS).naturality v.toLoc).hom.toNatTrans.app u0 ≫
                (S.toSchPseudofunctor.map v.toLoc).toFunctor.map (γ' u).hom := by
            have h0 := NatTrans.congr_app
              (congrArg Cat.Hom₂.toNatTrans (Γ'.hom.as.naturality v.toLoc)) u0
            simp only [γ', Cat.Hom.toNatIso, Pseudofunctor.StrongTrans.isoApp_hom]
            exact h0
          have hsM_nat := Pseudofunctor.StrongTrans.comp_naturality_hom_app iM tS v.toLoc u0
          erw [hsM_nat] at hnatΓ
          let hassoc_eq : @Eq ((schemeStack T).toSchPseudofunctor.obj ⟨b'⟩)
              ⟨⟨v.unop ≫ u ≫ bM⟩⟩ ⟨⟨(v.unop ≫ u) ≫ bM⟩⟩ :=
            ULift.ext (Discrete.ext (Category.assoc v.unop u bM).symm)
          have hnat_γ : (tS.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u ≫ bM⟩⟩ ≫
              (S.toSchPseudofunctor.map v.toLoc).toFunctor.map (γ' u).hom ≫
              (tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨u ≫ bM⟩⟩ =
              (tS.app ⟨b'⟩).toFunctor.map (eqToHom hassoc_eq) ≫
              (γ' (v.unop ≫ u)).hom ≫
              (tS.app ⟨b'⟩).toFunctor.map (eqToHom hassoc_eq.symm) := by
            have hiM : (iM.naturality v.toLoc).hom.toNatTrans.app u0 = eqToHom hassoc_eq.symm :=
              Discrete.hom_eq
            have hc_assoc : (tS.app ⟨b'⟩).toFunctor.map (eqToHom hassoc_eq) ≫
                (tS.app ⟨b'⟩).toFunctor.map (eqToHom hassoc_eq.symm) = 𝟙 _ := by
              erw [← (tS.app ⟨b'⟩).toFunctor.map_comp, eqToHom_trans, eqToHom_refl,
                (tS.app ⟨b'⟩).toFunctor.map_id]
            have hc_tS : (tS.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u ≫ bM⟩⟩ ≫
                (tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨u ≫ bM⟩⟩ = 𝟙 _ :=
              Cat.Hom.hom_inv_id_toNatTrans_app (tS.naturality v.toLoc) _
            have hstep_gen : ∀ {C : Type _} [Category C] {A B D : C}
                (f1 : A ⟶ B) (f2 : B ⟶ A) (g1 : B ⟶ B) (tH : A ⟶ D) (tI : D ⟶ A) (g2 : D ⟶ D),
                g1 ≫ f2 ≫ tH = (f2 ≫ tH) ≫ g2 → f1 ≫ f2 = 𝟙 A → tH ≫ tI = 𝟙 A →
                tH ≫ g2 ≫ tI = f1 ≫ g1 ≫ f2 := by
              intro C _ A B D f1 f2 g1 tH tI g2 hnat h12 ht
              calc tH ≫ g2 ≫ tI = (f1 ≫ f2) ≫ tH ≫ g2 ≫ tI := by rw [h12, Category.id_comp]
                _ = f1 ≫ ((f2 ≫ tH) ≫ g2) ≫ tI := by simp only [Category.assoc]
                _ = f1 ≫ (g1 ≫ f2 ≫ tH) ≫ tI := by rw [hnat]
                _ = f1 ≫ g1 ≫ f2 ≫ (tH ≫ tI) := by simp only [Category.assoc]
                _ = f1 ≫ g1 ≫ f2 := by rw [ht, Category.comp_id]
            exact hstep_gen
              ((tS.app ⟨b'⟩).toFunctor.map (eqToHom hassoc_eq))
              ((tS.app ⟨b'⟩).toFunctor.map (eqToHom hassoc_eq.symm))
              (γ' (v.unop ≫ u)).hom
              ((tS.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u ≫ bM⟩⟩)
              ((tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨u ≫ bM⟩⟩)
              ((S.toSchPseudofunctor.map v.toLoc).toFunctor.map (γ' u).hom)
              (by erw [hiM] at hnatΓ; exact hnatΓ)
              hc_assoc hc_tS
          have heqw : (augS.app ⟨b'⟩).toFunctor.map eQ.hom.fst ≫
              (augS.naturality v.toLoc).hom.toNatTrans.app (Q.objOf q).fst ≫
              (S.toSchPseudofunctor.map v.toLoc).toFunctor.map (Q.objOf q).iso.hom ≫
              (tS.naturality v.toLoc).inv.toNatTrans.app (Q.objOf q).snd =
              (Q.objOf q').iso.hom ≫ (tS.app ⟨b'⟩).toFunctor.map eQ.hom.snd := by
            have hw := eQ.hom.w
            rwa [TauCeti.Stack.twoFiberProduct.map_obj_iso,
              TauCeti.Stack.twoFiberProduct.mapIso_hom] at hw
          have hpt : (Q.objOf q).snd =
              (⟨⟨u ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :=
            ULift.ext (Discrete.ext ((Q.toBase_app b q).symm.trans hqu))
          have hpt' : (Q.objOf q').snd =
              (⟨⟨u' ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩) :=
            ULift.ext (Discrete.ext ((Q.toBase_app b' q').symm.trans hqu'))
          dsimp only [fObj]
          rw [TauCeti.Stack.twoFiberProduct.map_obj_iso,
            TauCeti.Stack.twoFiberProduct.mapIso_hom]
          clear_value u'
          subst huu'
          have hgen : ∀ (cq : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor)
              (cq' : CategoricalPullback (augS.app ⟨b'⟩).toFunctor (tS.app ⟨b'⟩).toFunctor)
              (hp : cq.snd = (⟨⟨u ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩))
              (hp' : cq'.snd = (⟨⟨(v.unop ≫ u) ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩))
              (e : cq' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} augS tS v).obj cq),
              (augS.app ⟨b'⟩).toFunctor.map e.hom.fst ≫
                ((augS.naturality v.toLoc).hom.toNatTrans.app cq.fst ≫
                  (S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                    (cq.iso ≪≫ (tS.app ⟨b⟩).toFunctor.mapIso (eqToIso hp) ≪≫ γ' u ≪≫
                      (tS.app ⟨b⟩).toFunctor.mapIso (eqToIso hp.symm)).hom ≫
                  (tS.naturality v.toLoc).inv.toNatTrans.app cq.snd) =
              (cq'.iso ≪≫ (tS.app ⟨b'⟩).toFunctor.mapIso (eqToIso hp') ≪≫ γ' (v.unop ≫ u) ≪≫
                (tS.app ⟨b'⟩).toFunctor.mapIso (eqToIso hp'.symm)).hom ≫
                (tS.app ⟨b'⟩).toFunctor.map e.hom.snd := by
            rintro ⟨qf, qs, qi⟩ ⟨qf', qs', qi'⟩ hp hp' e
            dsimp only at hp hp'
            subst hp; subst hp'
            have hew : (augS.app ⟨b'⟩).toFunctor.map e.hom.fst ≫
                (augS.naturality v.toLoc).hom.toNatTrans.app qf ≫
                (S.toSchPseudofunctor.map v.toLoc).toFunctor.map qi.hom ≫
                (tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨u ≫ bM⟩⟩ =
                qi'.hom ≫ (tS.app ⟨b'⟩).toFunctor.map e.hom.snd := by
              have hw := e.hom.w
              rwa [TauCeti.Stack.twoFiberProduct.map_obj_iso,
                TauCeti.Stack.twoFiberProduct.mapIso_hom] at hw
            simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, eqToIso.hom, eqToHom_refl,
              CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
              CategoryTheory.Functor.map_comp]
            dsimp only [Iso.trans, CategoryTheory.Functor.mapIso, eqToIso]
            have hid_b : (tS.app ⟨b⟩).toFunctor.map (eqToHom (rfl :
                (⟨⟨u ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) = ⟨⟨u ≫ bM⟩⟩)) = 𝟙 _ := by
              erw [eqToHom_refl, (tS.app ⟨b⟩).toFunctor.map_id]
            have hid_b' : (tS.app ⟨b'⟩).toFunctor.map (eqToHom (rfl :
                (⟨⟨(v.unop ≫ u) ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩) =
                  ⟨⟨(v.unop ≫ u) ≫ bM⟩⟩)) = 𝟙 _ := by
              erw [eqToHom_refl, (tS.app ⟨b'⟩).toFunctor.map_id]
            erw [hid_b, hid_b', (S.toSchPseudofunctor.map v.toLoc).toFunctor.map_id,
              Category.id_comp, Category.comp_id,
              Category.assoc ((S.toSchPseudofunctor.map v.toLoc).toFunctor.map qi.hom),
              Category.assoc qi'.hom]
            have htc : (tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨u ≫ bM⟩⟩ ≫
                (tS.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u ≫ bM⟩⟩ = 𝟙 _ :=
              Cat.Hom.inv_hom_id_toNatTrans_app (tS.naturality v.toLoc) _
            have hmid_eq : (augS.app ⟨b'⟩).toFunctor.map e.hom.fst ≫
                (augS.naturality v.toLoc).hom.toNatTrans.app qf ≫
                (S.toSchPseudofunctor.map v.toLoc).toFunctor.map qi.hom ≫
                (S.toSchPseudofunctor.map v.toLoc).toFunctor.map (γ' u).hom ≫
                (tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨u ≫ bM⟩⟩ =
                ((augS.app ⟨b'⟩).toFunctor.map e.hom.fst ≫
                  (augS.naturality v.toLoc).hom.toNatTrans.app qf ≫
                  (S.toSchPseudofunctor.map v.toLoc).toFunctor.map qi.hom ≫
                  (tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨u ≫ bM⟩⟩) ≫
                ((tS.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u ≫ bM⟩⟩ ≫
                  (S.toSchPseudofunctor.map v.toLoc).toFunctor.map (γ' u).hom ≫
                  (tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨u ≫ bM⟩⟩) := by
              have hl : ∀ {C : Type _} [Category C] {X₁ X₂ X₃ X₄ X₅ X₆ : C}
                  (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄) (ti : X₄ ⟶ X₅) (th : X₅ ⟶ X₄)
                  (g : X₄ ⟶ X₆), ti ≫ th = 𝟙 X₄ →
                  a ≫ b ≫ c ≫ g = (a ≫ b ≫ c ≫ ti) ≫ th ≫ g := by
                intro C _ X₁ X₂ X₃ X₄ X₅ X₆ a b c ti th g h
                simp only [Category.assoc, ← Category.assoc ti, h, Category.id_comp]
              exact hl _ _ _ _ _ _ htc
            have hfin : ∀ {C : Type _} [Category C] {P Q R : C}
                (q : P ⟶ Q) (m : Q ⟶ R) (n : R ⟶ Q) (g : Q ⟶ Q),
                m ≫ n = 𝟙 Q → (q ≫ m) ≫ (n ≫ g ≫ m) = q ≫ g ≫ m := by
              intro C _ P Q R q m n g hmn
              simp only [Category.assoc, ← Category.assoc m, hmn, Category.id_comp]
            have hmn : (tS.app ⟨b'⟩).toFunctor.map e.hom.snd ≫
                (tS.app ⟨b'⟩).toFunctor.map (eqToHom hassoc_eq) = 𝟙 _ := by
              have heq_id : e.hom.snd ≫ eqToHom hassoc_eq = 𝟙 _ := Discrete.hom_eq
              erw [← (tS.app ⟨b'⟩).toFunctor.map_comp, heq_id, (tS.app ⟨b'⟩).toFunctor.map_id]
            have hmeq : (tS.app ⟨b'⟩).toFunctor.map (eqToHom hassoc_eq.symm) =
                (tS.app ⟨b'⟩).toFunctor.map e.hom.snd :=
              congrArg (tS.app ⟨b'⟩).toFunctor.map Discrete.hom_eq
            have hlhs : ((augS.app ⟨b'⟩).toFunctor.map e.hom.fst ≫
                  (augS.naturality v.toLoc).hom.toNatTrans.app qf ≫
                  (S.toSchPseudofunctor.map v.toLoc).toFunctor.map qi.hom ≫
                  (tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨u ≫ bM⟩⟩) ≫
                ((tS.naturality v.toLoc).hom.toNatTrans.app ⟨⟨u ≫ bM⟩⟩ ≫
                  (S.toSchPseudofunctor.map v.toLoc).toFunctor.map (γ' u).hom ≫
                  (tS.naturality v.toLoc).inv.toNatTrans.app ⟨⟨u ≫ bM⟩⟩) =
                qi'.hom ≫ (γ' (v.unop ≫ u)).hom ≫ (tS.app ⟨b'⟩).toFunctor.map e.hom.snd := by
              erw [hew, hnat_γ, hmeq]
              exact hfin qi'.hom _ _ _ hmn
            exact hmid_eq.trans (hlhs.trans (by
              erw [Category.id_comp, Category.comp_id, hid_b']; rfl))
          exact hgen (Q.objOf q) (Q.objOf q') hpt hpt' eQ }
    pullback.lift toQ (pullback.snd Q.toBase (yoneda.map bM)) (by
      ext b x
      have : (Q.equiv b).IsEquivalence := Q.isEquivalence b
      let q := (pullback.fst Q.toBase (yoneda.map bM)).app b x
      let u := (pullback.snd Q.toBase (yoneda.map bM)).app b x
      have hc : Q.toBase.app b q = u ≫ bM :=
        congrArg (fun k => k.app b x)
          (pullback.condition (f := Q.toBase) (g := yoneda.map bM))
      change Q.toBase.app b (Q.pointOf (fObj q u hc)) = u ≫ bM
      rw [Q.toBase_app]
      have he := (Q.equiv b).asEquivalence.counitIso.app (fObj q u hc)
      have h1 := hom_eq (yoneda.obj T) he.hom.snd
      have h2 := Q.toBase_app b q
      exact h1.trans (h2.symm.trans hc))
  have hΦ_inv : mkΦ Γ ≫ mkΦ Γ.symm = 𝟙 QM ∧ mkΦ Γ.symm ≫ mkΦ Γ = 𝟙 QM := by
    have hcomp : ∀ (Γ₁ Γ₂ : sM ≅ sM), Γ₂ = Γ₁.symm → mkΦ Γ₁ ≫ mkΦ Γ₂ = 𝟙 QM := by
      intro Γ₁ Γ₂ h12
      subst h12
      apply pullback.hom_ext
      · ext b x
        have : (Q.equiv b).IsEquivalence := Q.isEquivalence b
        let q := (pullback.fst Q.toBase (yoneda.map bM)).app b x
        let u := (pullback.snd Q.toBase (yoneda.map bM)).app b x
        have hqu : Q.toBase.app b q = u ≫ bM :=
          congrArg (fun k => k.app b x) (pullback.condition (f := Q.toBase) (g := yoneda.map bM))
        let γ₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ₁ ⟨b⟩)).app ⟨⟨u⟩⟩
        have hpt : (Q.objOf q).snd = ⟨⟨u ≫ bM⟩⟩ :=
          ULift.ext (Discrete.ext ((Q.toBase_app b q).symm.trans hqu))
        let c1 : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor :=
          ⟨(Q.objOf q).fst, (Q.objOf q).snd,
            (Q.objOf q).iso ≪≫ (tS.app ⟨b⟩).toFunctor.mapIso (eqToIso hpt) ≪≫ γ₁ ≪≫
              (tS.app ⟨b⟩).toFunctor.mapIso (eqToIso hpt.symm)⟩
        have hf1 : (pullback.fst Q.toBase (yoneda.map bM)).app b ((mkΦ Γ₁).app b x) =
            Q.pointOf c1 :=
          congrArg (fun k : QM ⟶ Q.space => k.app b x) (pullback.lift_fst _ _ _)
        have hs1 : (pullback.snd Q.toBase (yoneda.map bM)).app b ((mkΦ Γ₁).app b x) = u :=
          congrArg (fun k : QM ⟶ yoneda.obj M => k.app b x) (pullback.lift_snd _ _ _)
        have hf2 : (pullback.fst Q.toBase (yoneda.map bM)).app b
            ((mkΦ Γ₁.symm).app b ((mkΦ Γ₁).app b x)) =
            (mkΦ Γ₁.symm ≫ pullback.fst Q.toBase (yoneda.map bM)).app b ((mkΦ Γ₁).app b x) := rfl
        change (pullback.fst Q.toBase (yoneda.map bM)).app b
            ((mkΦ Γ₁.symm).app b ((mkΦ Γ₁).app b x)) = q
        rw [← Q.pointOf_objOf q]
        refine (hf2.trans ?_)
        dsimp only [mkΦ]
        rw [pullback.lift_fst]
        apply Q.pointOf_eq_iff.2
        have he1 : Q.objOf ((pullback.fst Q.toBase (yoneda.map bM)).app b ((mkΦ Γ₁).app b x)) ≅ c1 :=
          eqToIso (congrArg Q.objOf hf1) ≪≫ (Q.equiv b).asEquivalence.counitIso.app c1
        refine ⟨CategoricalPullback.mkIso (mkCP he1).1 (mkCP he1).2 ?_⟩
        have hgen : ∀ (q' : Q.space.obj b) (u' : b.unop ⟶ M)
            (hqu' : Q.toBase.app b q' = u' ≫ bM) (hu' : u' = u)
            (he : Q.objOf q' ≅ c1),
            (augS.app ⟨b⟩).toFunctor.map he.hom.fst ≫ (Q.objOf q).iso.hom =
              ((Q.objOf q').iso.hom ≫
                (tS.app ⟨b⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext ((Q.toBase_app b q').symm.trans hqu')) :
                  (Q.objOf q').snd = (⟨⟨u' ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩))) ≫
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ₁.symm ⟨b⟩)).app ⟨⟨u'⟩⟩).hom ≫
                (tS.app ⟨b⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext ((Q.toBase_app b q').symm.trans hqu')) :
                  (Q.objOf q').snd = (⟨⟨u' ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)).symm)) ≫
              (tS.app ⟨b⟩).toFunctor.map he.hom.snd := by
          intro q' u' hqu' hu' he
          subst hu'
          have hw1 := he.hom.w
          have hqiso : (Q.objOf q).iso.hom = c1.iso.hom ≫
              (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt) ≫ γ₁.inv ≫
              (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt.symm) := by
            change (Q.objOf q).iso.hom =
              ((Q.objOf q).iso.hom ≫ (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt) ≫ γ₁.hom ≫
                (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt.symm)) ≫
              (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt) ≫ γ₁.inv ≫
              (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt.symm)
            have hpc1 : (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt.symm) ≫
                (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt) = 𝟙 _ := by
              erw [← (tS.app ⟨b⟩).toFunctor.map_comp, eqToHom_trans, eqToHom_refl,
                (tS.app ⟨b⟩).toFunctor.map_id]
            have hpc2 : (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt) ≫
                (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt.symm) = 𝟙 _ := by
              erw [← (tS.app ⟨b⟩).toFunctor.map_comp, eqToHom_trans, eqToHom_refl,
                (tS.app ⟨b⟩).toFunctor.map_id]
            symm
            simp only [Category.assoc]
            erw [Category.assoc γ₁.hom,
              ← Category.assoc ((tS.app ⟨b⟩).toFunctor.map (eqToHom hpt.symm)), hpc1,
              Category.id_comp, ← Category.assoc γ₁.hom, Iso.hom_inv_id, Category.id_comp,
              hpc2, Category.comp_id]
          let ptM : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨u ≫ bM⟩⟩
          have hpt' : (Q.objOf q').snd = ptM :=
            ULift.ext (Discrete.ext ((Q.toBase_app b q').symm.trans hqu'))
          have he1_eq : he.hom.snd ≫ eqToHom (hpt : (Q.objOf q).snd = ptM) = eqToHom hpt' :=
            Discrete.hom_eq
          have he2_eq : eqToHom (hpt.symm : ptM = (Q.objOf q).snd) = eqToHom hpt'.symm ≫ he.hom.snd :=
            Discrete.hom_eq
          have hm1 : (tS.app ⟨b⟩).toFunctor.map he.hom.snd ≫
              (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt) =
              (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt') := by
            erw [← (tS.app ⟨b⟩).toFunctor.map_comp, he1_eq]
          have hm2 : (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt.symm) =
              (tS.app ⟨b⟩).toFunctor.map (eqToHom hpt'.symm) ≫
              (tS.app ⟨b⟩).toFunctor.map he.hom.snd := by
            erw [← (tS.app ⟨b⟩).toFunctor.map_comp, ← he2_eq]
          rw [hqiso, ← Category.assoc ((augS.app ⟨b⟩).toFunctor.map he.hom.fst), hw1]
          simp only [Category.assoc]
          congr 1
          erw [← Category.assoc ((tS.app ⟨b⟩).toFunctor.map he.hom.snd), hm1, hm2]
          simp only [γ₁, Cat.Hom.toNatIso, Pseudofunctor.StrongTrans.isoApp_hom,
            Pseudofunctor.StrongTrans.isoApp_inv, Iso.symm_hom, Category.assoc]
          erw [Category.assoc]
          rfl
        exact hgen _ _
          (congrArg (fun k => k.app b ((mkΦ Γ₁).app b x))
            (pullback.condition (f := Q.toBase) (g := yoneda.map bM))) hs1 he1
      · simp [mkΦ]
    exact ⟨hcomp Γ Γ.symm rfl, hcomp Γ.symm Γ rfl⟩
  let Φ : QM ≅ QM := ⟨mkΦ Γ, mkΦ Γ.symm, hΦ_inv.1, hΦ_inv.2⟩
  refine ⟨⟨mkΦ Γ, mkΦ Γ.symm, hΦ_inv.1, hΦ_inv.2⟩, pullback.lift_snd _ _ _, ?_⟩
  intro x hf hs
  have : (Q.equiv (op M)).IsEquivalence := Q.isEquivalence (op M)
  change (mkΦ Γ ≫ pullback.fst Q.toBase (yoneda.map bM)).app (op M) x = q₂
  rw [← Q.pointOf_objOf q₂]
  dsimp only [mkΦ]
  rw [pullback.lift_fst]
  apply Q.pointOf_eq_iff.2
  have hΓ_eval : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ ⟨op M⟩)).app
      ⟨⟨𝟙 M⟩⟩ = γ := by
    apply Iso.ext
    have hm := (Pseudofunctor.yonedaEquiv.{u + 1} S.toSchPseudofunctor M).fullyFaithfulFunctor.map_preimage
      (X := sM) (Y := sM) γ.hom
    simp only [Pseudofunctor.yonedaEquiv_functor, Pseudofunctor.yonedaEvaluation_map] at hm
    change (Pseudofunctor.StrongTrans.isoApp Γ ⟨op M⟩).hom.toNatTrans.app ⟨⟨𝟙 M⟩⟩ = γ.hom
    rw [Pseudofunctor.StrongTrans.isoApp_hom]
    exact hm
  have hgen : ∀ (qx : Q.space.obj (op M)) (ux : M ⟶ M)
      (hqux : Q.toBase.app (op M) qx = ux ≫ bM),
      qx = q₁ → ux = 𝟙 M →
      Nonempty (CategoricalPullback.mk (Q.objOf qx).fst (Q.objOf qx).snd
        ((Q.objOf qx).iso ≪≫
          (tS.app ⟨op M⟩).toFunctor.mapIso (eqToIso (ULift.ext (Discrete.ext
            ((Q.toBase_app (op M) qx).symm.trans hqux)) :
            (Q.objOf qx).snd = (⟨⟨ux ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op M⟩))) ≪≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ ⟨op M⟩)).app ⟨⟨ux⟩⟩ ≪≫
          (tS.app ⟨op M⟩).toFunctor.mapIso (eqToIso (ULift.ext (Discrete.ext
            ((Q.toBase_app (op M) qx).symm.trans hqux)) :
            (Q.objOf qx).snd = (⟨⟨ux ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op M⟩)).symm))
        ≅ Q.objOf q₂) := by
    rintro qx ux hqux hq hu
    subst qx ux
    refine ⟨CategoricalPullback.mkIso ev.symm (eqToIso (hq₁_base.trans hq₂_base.symm)) ?_⟩
    rw [hΓ_eval]
    have hiso_eq : ∀ (p₁ p₂ : (schemeStack T).toSchPseudofunctor.obj ⟨op M⟩)
        (h : p₁ = p₂), (tS.app ⟨op M⟩).toFunctor.map (eqToHom h) ≫
        (tS.app ⟨op M⟩).toFunctor.map (eqToHom h.symm) = 𝟙 _ := by
      rintro p₁ _ rfl; simp [(tS.app ⟨op M⟩).toFunctor.map_id]
    simp only [γ, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, eqToIso.hom,
      Category.assoc]
    dsimp only [Iso.trans, Iso.symm, CategoryTheory.Functor.mapIso, eqToIso]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    have heq1 : (tS.app ⟨op M⟩).toFunctor.map (eqToHom (hMb.trans hq₁_base.symm)) =
        (tS.app ⟨op M⟩).toFunctor.map (eqToHom hMb) ≫
        (tS.app ⟨op M⟩).toFunctor.map (eqToHom hq₁_base.symm) := by
      erw [← (tS.app ⟨op M⟩).toFunctor.map_comp, eqToHom_trans]
    have h12 : (tS.app ⟨op M⟩).toFunctor.map
        (eqToHom (ULift.ext (Discrete.ext ((Q.toBase_app (op M) q₁).symm.trans hqux)) :
          (Q.objOf q₁).snd = (⟨⟨𝟙 M ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op M⟩))) =
        (tS.app ⟨op M⟩).toFunctor.map (eqToHom (hq₁_base.trans hMb.symm)) :=
      rfl
    erw [h12]
    have hc1 : (tS.app ⟨op M⟩).toFunctor.map (eqToHom (hq₁_base.trans hMb.symm)) ≫
        (tS.app ⟨op M⟩).toFunctor.map (eqToHom (hMb.trans hq₁_base.symm)) = 𝟙 _ := by
      erw [← (tS.app ⟨op M⟩).toFunctor.map_comp, eqToHom_trans, eqToHom_refl,
        (tS.app ⟨op M⟩).toFunctor.map_id]
    have hc2 : (tS.app ⟨op M⟩).toFunctor.map (eqToHom (hq₂_base.trans hMb.symm)) ≫
        (tS.app ⟨op M⟩).toFunctor.map (eqToHom (hMb.trans hq₁_base.symm)) ≫
        (tS.app ⟨op M⟩).toFunctor.map (eqToHom (hq₁_base.trans hq₂_base.symm)) = 𝟙 _ := by
      erw [← (tS.app ⟨op M⟩).toFunctor.map_comp, ← (tS.app ⟨op M⟩).toFunctor.map_comp,
        eqToHom_trans, eqToHom_trans, eqToHom_refl, (tS.app ⟨op M⟩).toFunctor.map_id]
    erw [← Category.assoc ((tS.app ⟨op M⟩).toFunctor.map (eqToHom (hq₁_base.trans hMb.symm))),
      hc1, Category.id_comp, Iso.hom_inv_id_assoc]
    have hsym : (tS.app ⟨op M⟩).toFunctor.map (eqToHom
        ((ULift.ext (Discrete.ext ((Q.toBase_app (op M) q₁).symm.trans hqux)) :
          (Q.objOf q₁).snd = (⟨⟨𝟙 M ≫ bM⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op M⟩))).symm) =
        (tS.app ⟨op M⟩).toFunctor.map (eqToHom (hMb.trans hq₁_base.symm)) := rfl
    erw [hsym, hc2, Category.comp_id]
  exact hgen _ _
    (congrArg (fun k => k.app (op M) x) (pullback.condition (f := Q.toBase) (g := yoneda.map bM)))
    hf hs

/-- Two morphisms `pM_Q, gM : M ⟶ πQ.U` into an étale presentation of a fibre representation
`Q` over the same base map `bM : M ⟶ T` whose images in `V` are isomorphic induce the same smooth
relative dimension of `pQ : πQ.U ⟶ T` at `pM_Q m` and `gM m`. -/
private theorem smoothFibre_relDim_eq
    {S V : StackInGroupoids.{u}} (augS : StackInGroupoids.Hom V S)
    {T : Scheme.{u}} (tS : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (Q : SpaceRep augS tS) (πQ : EtalePresentation Q.space)
    (pQ : πQ.U ⟶ T) (hpQ_eq : yoneda.map pQ = πQ.a ≫ Q.toBase)
    {M : Scheme.{u}} (pM_Q gM : M ⟶ πQ.U) (hgM_base : gM ≫ pQ = pM_Q ≫ pQ)
    (m : M) (d₁ d₂ : ℕ) (W₁ W₂ : πQ.U.Opens)
    (hm₁ : pM_Q m ∈ W₁) (hm₂ : gM m ∈ W₂)
    [SmoothOfRelativeDimension d₁ (W₁.ι ≫ pQ)]
    [SmoothOfRelativeDimension d₂ (W₂.ι ≫ pQ)]
    (hq₁_base : (Q.objOf (πQ.a.app (op M) pM_Q)).snd = ⟨⟨pM_Q ≫ pQ⟩⟩)
    (hq₂_base : (Q.objOf (πQ.a.app (op M) gM)).snd = ⟨⟨pM_Q ≫ pQ⟩⟩)
    (ev : (Q.objOf (πQ.a.app (op M) gM)).fst ≅ (Q.objOf (πQ.a.app (op M) pM_Q)).fst) :
    d₁ = d₂ := by
  classical
  let bM : M ⟶ T := pM_Q ≫ pQ
  let q₁ : Q.space.obj (op M) := πQ.a.app (op M) pM_Q
  let q₂ : Q.space.obj (op M) := πQ.a.app (op M) gM
  have hrQ := πQ.isEtaleAtlas.relativelyRepresentable
  let QM : SchemePresheaf.{u} := pullback Q.toBase (yoneda.map bM)
  obtain ⟨Φ, hΦ_snd, hΦ_pt⟩ := smoothFibre_aut_exists augS tS Q bM q₁ q₂ hq₁_base hq₂_base ev
  let P : Scheme.{u} := pullback pQ bM
  let φ : yoneda.obj P ⟶ QM :=
    pullback.lift (yoneda.map (pullback.fst pQ bM) ≫ πQ.a) (yoneda.map (pullback.snd pQ bM)) (by
      rw [Category.assoc, ← hpQ_eq, ← Functor.map_comp, pullback.condition, Functor.map_comp])
  have hφ_pb : IsPullback (yoneda.map (pullback.fst pQ bM)) φ πQ.a
      (pullback.fst Q.toBase (yoneda.map bM)) := by
    have hout : IsPullback (yoneda.map (pullback.fst pQ bM))
        (φ ≫ pullback.snd Q.toBase (yoneda.map bM)) (πQ.a ≫ Q.toBase) (yoneda.map bM) := by
      rw [pullback.lift_snd, ← hpQ_eq]
      exact (IsPullback.of_hasPullback pQ bM).map yoneda
    exact IsPullback.of_bot hout (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  have hφ_et : MorphismProperty.presheaf @Etale φ := by
    have _ : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
    exact (MorphismProperty.presheaf @Etale.{u}).of_isPullback hφ_pb πQ.isEtaleAtlas.etale
  let a₁ : yoneda.obj P ⟶ Q.space := φ ≫ Φ.hom ≫ pullback.fst Q.toBase (yoneda.map bM)
  let Z' : Scheme.{u} := hrQ.pullback a₁
  let pZ₁ : Z' ⟶ P := hrQ.snd a₁
  let pZQ : Z' ⟶ πQ.U := hrQ.fst' a₁
  have _ : Etale pZ₁ := πQ.isEtaleAtlas.etale_snd a₁
  have hpZQ_b : pZQ ≫ pQ = pZ₁ ≫ pullback.snd pQ bM ≫ bM := yoneda.map_injective (by
    calc yoneda.map (pZQ ≫ pQ)
        = yoneda.map pZQ ≫ πQ.a ≫ Q.toBase := by
            rw [CategoryTheory.Functor.map_comp, hpQ_eq]
      _ = yoneda.map pZ₁ ≫ a₁ ≫ Q.toBase := by
            rw [← Category.assoc, ← Category.assoc, (hrQ.isPullback' a₁).w]
      _ = yoneda.map pZ₁ ≫ φ ≫ Φ.hom ≫ pullback.snd Q.toBase (yoneda.map bM) ≫
            yoneda.map bM := by
            simp only [a₁, Category.assoc, pullback.condition]
      _ = yoneda.map pZ₁ ≫ φ ≫ pullback.snd Q.toBase (yoneda.map bM) ≫ yoneda.map bM := by
            have hΦs : Φ.hom ≫ pullback.snd Q.toBase (yoneda.map bM) =
                pullback.snd Q.toBase (yoneda.map bM) := hΦ_snd
            rw [← Category.assoc Φ.hom, hΦs]
      _ = yoneda.map (pZ₁ ≫ pullback.snd pQ bM ≫ bM) := by
            have hφs : φ ≫ pullback.snd Q.toBase (yoneda.map bM) =
                yoneda.map (pullback.snd pQ bM) := pullback.lift_snd _ _ _
            rw [← Category.assoc φ, hφs, ← yoneda.map_comp (pullback.snd pQ bM) bM,
              ← yoneda.map_comp pZ₁])
  let pZ₂ : Z' ⟶ P := pullback.lift pZQ (pZ₁ ≫ pullback.snd pQ bM) hpZQ_b
  have _ : Etale pZ₂ := by
    have hsq : IsPullback (yoneda.map pZ₁) (yoneda.map pZ₂) (φ ≫ Φ.hom) φ := by
      have hpZ₂_fst : pZ₂ ≫ pullback.fst pQ bM = pZQ := pullback.lift_fst _ _ _
      have hpZ₂_snd : pZ₂ ≫ pullback.snd pQ bM = pZ₁ ≫ pullback.snd pQ bM :=
        pullback.lift_snd _ _ _
      have hφf : φ ≫ pullback.fst Q.toBase (yoneda.map bM) =
          yoneda.map (pullback.fst pQ bM) ≫ πQ.a := pullback.lift_fst _ _ _
      have hφs : φ ≫ pullback.snd Q.toBase (yoneda.map bM) =
          yoneda.map (pullback.snd pQ bM) := pullback.lift_snd _ _ _
      have hΦs : Φ.hom ≫ pullback.snd Q.toBase (yoneda.map bM) =
          pullback.snd Q.toBase (yoneda.map bM) := hΦ_snd
      have hwZ : yoneda.map pZ₁ ≫ φ ≫ Φ.hom = yoneda.map pZ₂ ≫ φ := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc,
            show φ ≫ Φ.hom ≫ pullback.fst Q.toBase (yoneda.map bM) = a₁ from rfl,
            ← (hrQ.isPullback' a₁).w, Category.assoc (yoneda.map pZ₂), hφf,
            ← Category.assoc, ← yoneda.map_comp pZ₂, hpZ₂_fst]
        · rw [Category.assoc, Category.assoc, hΦs, hφs, Category.assoc (yoneda.map pZ₂), hφs,
            ← yoneda.map_comp pZ₁, ← yoneda.map_comp pZ₂, hpZ₂_snd]
      refine ⟨⟨hwZ⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
      · intro c
        exact (hrQ.isPullback' a₁).lift (c.snd ≫ yoneda.map (pullback.fst pQ bM)) c.fst (by
          have h := congrArg (· ≫ pullback.fst Q.toBase (yoneda.map bM)) c.condition
          simpa [a₁, φ, Category.assoc] using h.symm)
      · intro c
        exact (hrQ.isPullback' a₁).lift_snd _ _ _
      · intro c
        have hw_c : (c.snd ≫ yoneda.map (pullback.fst pQ bM)) ≫ πQ.a = c.fst ≫ a₁ := by
          have h := congrArg (· ≫ pullback.fst Q.toBase (yoneda.map bM)) c.condition
          simpa [a₁, φ, Category.assoc] using h.symm
        have h1 := (hrQ.isPullback' a₁).lift_fst (c.snd ≫ yoneda.map (pullback.fst pQ bM)) c.fst hw_c
        have h2 := (hrQ.isPullback' a₁).lift_snd (c.snd ≫ yoneda.map (pullback.fst pQ bM)) c.fst hw_c
        have hc := congrArg (· ≫ pullback.snd Q.toBase (yoneda.map bM)) c.condition
        simp only [φ, Category.assoc, pullback.lift_snd] at hc
        rw [hΦ_snd, pullback.lift_snd] at hc
        apply (IsPullback.of_hasPullback pQ bM).map yoneda |>.hom_ext
        · rw [Category.assoc, ← yoneda.map_comp pZ₂ (pullback.fst pQ bM), hpZ₂_fst, h1]
        · rw [Category.assoc, ← yoneda.map_comp pZ₂ (pullback.snd pQ bM), hpZ₂_snd,
            yoneda.map_comp pZ₁ (pullback.snd pQ bM), ← Category.assoc, h2, hc]
      · intro c k hk₁ hk₂
        apply (hrQ.isPullback' a₁).hom_ext
        · rw [(hrQ.isPullback' a₁).lift_fst, ← hk₂, Category.assoc,
            ← CategoryTheory.Functor.map_comp, hpZ₂_fst]
        · rw [(hrQ.isPullback' a₁).lift_snd]; exact hk₁
    have _ : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
    have _ : (MorphismProperty.presheaf @Etale.{u}).IsMultiplicative :=
      MorphismProperty.relative_isMultiplicative _
    have _ : IsIso Φ.hom := Φ.isIso_hom
    have hcomp_et : MorphismProperty.presheaf @Etale (φ ≫ Φ.hom) :=
      (MorphismProperty.presheaf @Etale.{u}).comp_mem _ _ hφ_et
        ((MorphismProperty.presheaf @Etale.{u}).of_isIso Φ.hom)
    exact MorphismProperty.of_relative_map
      ((MorphismProperty.presheaf @Etale.{u}).of_isPullback hsq hcomp_et)
  let u₁ : M ⟶ P := pullback.lift pM_Q (𝟙 M) (by simp [bM])
  have hu₁_a₁ : yoneda.map u₁ ≫ a₁ = yoneda.map gM ≫ πQ.a := by
    apply yonedaEquiv.injective
    have hf : (pullback.fst Q.toBase (yoneda.map bM)).app (op M)
        ((yoneda.map u₁ ≫ φ).app (op M) (𝟙 M)) = q₁ := by
      have := congrArg (fun k : yoneda.obj M ⟶ Q.space => k.app (op M) (𝟙 M))
        (show yoneda.map u₁ ≫ φ ≫ pullback.fst Q.toBase (yoneda.map bM) =
          yoneda.map pM_Q ≫ πQ.a by
          rw [pullback.lift_fst, ← Category.assoc, ← Functor.map_comp, pullback.lift_fst])
      simpa [q₁, Category.id_comp] using this
    have hs : (pullback.snd Q.toBase (yoneda.map bM)).app (op M)
        ((yoneda.map u₁ ≫ φ).app (op M) (𝟙 M)) = 𝟙 M := by
      exact congrArg (fun k : yoneda.obj M ⟶ yoneda.obj M => k.app (op M) (𝟙 M))
        (show yoneda.map u₁ ≫ φ ≫ pullback.snd Q.toBase (yoneda.map bM) = 𝟙 (yoneda.obj M) by
          rw [pullback.lift_snd, ← CategoryTheory.Functor.map_comp, pullback.lift_snd,
            CategoryTheory.Functor.map_id])
    exact hΦ_pt ((yoneda.map u₁ ≫ φ).app (op M) (𝟙 M)) hf hs
  let sZ : M ⟶ Z' := hrQ.lift' gM u₁ hu₁_a₁.symm
  let Z_open : Z'.Opens :=
    (pZ₁ ≫ pullback.fst pQ bM) ⁻¹ᵁ W₁ ⊓ (pZ₂ ≫ pullback.fst pQ bM) ⁻¹ᵁ W₂
  have hmZ : sZ m ∈ Z_open := by
    constructor
    · change (pZ₁ ≫ pullback.fst pQ bM) (sZ m) ∈ W₁
      have h : sZ ≫ pZ₁ ≫ pullback.fst pQ bM = pM_Q := by
        rw [← Category.assoc, hrQ.lift'_snd, pullback.lift_fst]
      have := congrArg (fun k : M ⟶ πQ.U => k m) h
      simpa using this ▸ hm₁
    · change (pZ₂ ≫ pullback.fst pQ bM) (sZ m) ∈ W₂
      have h : sZ ≫ pZ₂ ≫ pullback.fst pQ bM = gM := by
        rw [show pZ₂ ≫ pullback.fst pQ bM = pZQ from pullback.lift_fst _ _ _, hrQ.lift'_fst]
      have := congrArg (fun k : M ⟶ πQ.U => k m) h
      simpa using this ▸ hm₂
  have hsm_pb : ∀ (d : ℕ) (W' : πQ.U.Opens) [SmoothOfRelativeDimension d (W'.ι ≫ pQ)],
      SmoothOfRelativeDimension d ((pullback.fst pQ bM ⁻¹ᵁ W').ι ≫ pullback.snd pQ bM) := by
    intro d W' hd
    let U' := pullback.fst pQ bM ⁻¹ᵁ W'
    have hsq : IsPullback ((pullback.fst pQ bM).resLE W' U' le_rfl) (U'.ι ≫ pullback.snd pQ bM)
        (W'.ι ≫ pQ) bM := by
      let liftU : ∀ (c : PullbackCone (W'.ι ≫ pQ) bM), c.pt ⟶ U'.toScheme := fun c =>
        AlgebraicGeometry.IsOpenImmersion.lift U'.ι (pullback.lift (c.fst ≫ W'.ι) c.snd c.condition) (by
          rintro _ ⟨x, rfl⟩
          rw [Scheme.Opens.range_ι]
          change (pullback.fst pQ bM) (pullback.lift (c.fst ≫ W'.ι) c.snd c.condition x) ∈ W'
          have h := congrArg (fun k : c.pt ⟶ πQ.U => k x)
            (pullback.lift_fst (c.fst ≫ W'.ι) c.snd c.condition)
          simpa using h ▸ (c.fst x).2)
      have hliftU : ∀ (c : PullbackCone (W'.ι ≫ pQ) bM),
          liftU c ≫ U'.ι = pullback.lift (c.fst ≫ W'.ι) c.snd c.condition := fun c =>
        AlgebraicGeometry.IsOpenImmersion.lift_fac U'.ι _ _
      refine ⟨⟨by rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
        pullback.condition, ← Category.assoc]⟩, ⟨PullbackCone.IsLimit.mk _ liftU ?_ ?_ ?_⟩⟩
      · intro c
        rw [← cancel_mono W'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
          hliftU c]
        erw [pullback.lift_fst]
      · intro c
        rw [← Category.assoc, hliftU c]
        erw [pullback.lift_snd]
      · intro c k hk₁ hk₂
        rw [← cancel_mono U'.ι, hliftU c]
        apply pullback.hom_ext
        · erw [pullback.lift_fst, Category.assoc,
            ← Scheme.Hom.resLE_comp_ι (pullback.fst pQ bM) (U := W') (V := U') le_rfl,
            ← Category.assoc, hk₁]
        · erw [pullback.lift_snd, Category.assoc, hk₂]
    exact MorphismProperty.of_isPullback hsq hd
  have _ : SmoothOfRelativeDimension d₁ ((pullback.fst pQ bM ⁻¹ᵁ W₁).ι ≫ pullback.snd pQ bM) :=
    hsm_pb d₁ W₁
  have _ : SmoothOfRelativeDimension d₂ ((pullback.fst pQ bM ⁻¹ᵁ W₂).ι ≫ pullback.snd pQ bM) :=
    hsm_pb d₂ W₂
  let r₁ : Z_open.toScheme ⟶ (pullback.fst pQ bM ⁻¹ᵁ W₁).toScheme :=
    pZ₁.resLE _ Z_open inf_le_left
  let r₂ : Z_open.toScheme ⟶ (pullback.fst pQ bM ⁻¹ᵁ W₂).toScheme :=
    pZ₂.resLE _ Z_open inf_le_right
  have _ : Etale r₁ := by
    have h : r₁ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₁).ι = Z_open.ι ≫ pZ₁ :=
      Scheme.Hom.resLE_comp_ι pZ₁ inf_le_left
    have _ : Etale (r₁ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₁).ι) := h.symm ▸ inferInstance
    exact Etale.of_comp r₁ (pullback.fst pQ bM ⁻¹ᵁ W₁).ι
  have _ : Etale r₂ := by
    have h : r₂ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₂).ι = Z_open.ι ≫ pZ₂ :=
      Scheme.Hom.resLE_comp_ι pZ₂ inf_le_right
    have _ : Etale (r₂ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₂).ι) := h.symm ▸ inferInstance
    exact Etale.of_comp r₂ (pullback.fst pQ bM ⁻¹ᵁ W₂).ι
  have _ : SmoothOfRelativeDimension d₁
      (r₁ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₁).ι ≫ pullback.snd pQ bM) := by
    have h : SmoothOfRelativeDimension (0 + d₁)
        (r₁ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₁).ι ≫ pullback.snd pQ bM) := inferInstance
    rwa [zero_add] at h
  have h2_sm : SmoothOfRelativeDimension d₂
      (r₂ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₂).ι ≫ pullback.snd pQ bM) := by
    have h : SmoothOfRelativeDimension (0 + d₂)
        (r₂ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₂).ι ≫ pullback.snd pQ bM) := inferInstance
    rwa [zero_add] at h
  have heq_map : r₂ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₂).ι ≫ pullback.snd pQ bM =
      r₁ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₁).ι ≫ pullback.snd pQ bM := by
    have hr1 : r₁ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₁).ι = Z_open.ι ≫ pZ₁ :=
      Scheme.Hom.resLE_comp_ι pZ₁ inf_le_left
    have hr2 : r₂ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₂).ι = Z_open.ι ≫ pZ₂ :=
      Scheme.Hom.resLE_comp_ι pZ₂ inf_le_right
    rw [← Category.assoc, ← Category.assoc, hr2, hr1, Category.assoc, Category.assoc]
    dsimp only [pZ₂]
    erw [pullback.lift_snd]
  rw [heq_map] at h2_sm
  let pZ := r₁ ≫ (pullback.fst pQ bM ⁻¹ᵁ W₁).ι ≫ pullback.snd pQ bM
  exact_mod_cast
    (topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension pZ d₁
      (pZ ⟨sZ m, hmZ⟩) (pZ.asFiber ⟨sZ m, hmZ⟩)).symm.trans
    (topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension pZ d₂
      (pZ ⟨sZ m, hmZ⟩) (pZ.asFiber ⟨sZ m, hmZ⟩))

/-- Representable form on a 2-fibre product: if `augS : V ⟶ S` is representable smooth
and `L : X ×_S V ⟶ X ×_S V` is representable unramified and preserves both projections
`fst` and `snd` up to 2-isomorphism, then `L` is representable étale. Preserving `snd`
ensures that `fst` has the same relative dimension at corresponding points of the source
and target of `L`. -/
theorem isRepresentableWith_etale_of_unramified_over_smooth
    {X S V : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (augS : StackInGroupoids.Hom V S)
    (L : TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS)
    (haugS : IsRepresentableWith (HoldsViaSome @Smooth) augS)
    (hOverFst : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS)
    (hOverSnd : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS)
    (hUnr : IsRepresentableWith (HoldsViaSome @Unramified) L) :
    IsRepresentableWith (HoldsViaSome @Etale) L := by
  classical
  -- Step 1: Local smooth relative dimension and Zariski-local étaleness on schemes.
  have hSmoothLocal : ∀ {A B : Scheme.{u}} (q : A ⟶ B) [Smooth q] (a : A),
      ∃ (d : ℕ) (W : A.Opens), a ∈ W ∧ SmoothOfRelativeDimension d (W.ι ≫ q) := by
    intro A B q hq a
    obtain ⟨U₀, hU₀, V₀, hV₀, ha, e, hstd⟩ :=
      (Smooth.iff_forall_exists_isStandardSmooth q).mp hq a
    letI : Algebra Γ(B, U₀) Γ(A, V₀) := (q.appLE U₀ V₀ e).hom.toAlgebra
    obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hstd.toAlgebra
    refine ⟨P.dimension, V₀, ha, ?_⟩
    rw [smoothOfRelativeDimension_iff]
    intro x
    have _ : IsAffine V₀.toScheme := hV₀
    have e' : (⊤ : V₀.toScheme.Opens) ≤ (V₀.ι ≫ q) ⁻¹ᵁ U₀ := by
      intro y _
      exact e y.2
    refine ⟨U₀, hU₀, ⊤, isAffineOpen_top _, trivial, e', ?_⟩
    have eTop : (⊤ : V₀.toScheme.Opens) ≤ V₀.ι ⁻¹ᵁ V₀ := fun y _ => y.2
    have hcomp : ((V₀.ι ≫ q).appLE U₀ ⊤ e').hom =
        (V₀.ι.appLE V₀ ⊤ eTop).hom.comp (q.appLE U₀ V₀ e).hom :=
      (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_comp_appLE V₀.ι q U₀ V₀ ⊤ e eTop)).symm
    rw [hcomp]
    have _ : IsIso (V₀.ι.appLE V₀ ⊤ eTop) := by
      have _ : IsIso (V₀.ι.app V₀) :=
        Scheme.Hom.isIso_app V₀.ι V₀ (fun y hy => ⟨⟨y, hy⟩, rfl⟩)
      have h2 : V₀.ι ⁻¹ᵁ V₀ = ⊤ := eq_top_iff.mpr eTop
      have _ : IsIso (homOfLE eTop) :=
        ⟨homOfLE h2.le, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      simp only [Scheme.Hom.appLE]
      infer_instance
    have hstdd : (q.appLE U₀ V₀ e).hom.IsStandardSmoothOfRelativeDimension P.dimension :=
      ⟨ι, σ, hσ, hι, ⟨P, rfl⟩⟩
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1
      (q.appLE U₀ V₀ e).hom (asIso (V₀.ι.appLE V₀ ⊤ eTop)).commRingCatIsoToRingEquiv hstdd
  have hEtaleLocal : ∀ {A B : Scheme.{u}} (q : A ⟶ B),
      (∀ a : A, ∃ (W : A.Opens), a ∈ W ∧ Etale (W.ι ≫ q)) → Etale q := by
    intro A B q h
    rw [Etale.iff_smoothOfRelativeDimension_zero, smoothOfRelativeDimension_iff]
    intro a
    obtain ⟨W, ha, hW⟩ := h a
    rw [Etale.iff_smoothOfRelativeDimension_zero, smoothOfRelativeDimension_iff] at hW
    obtain ⟨U₀, hU₀, V₀, hV₀, haV₀, e, hstd⟩ := hW ⟨a, ha⟩
    have hVimg : IsAffineOpen (W.ι ''ᵁ V₀) := hV₀.image_of_isOpenImmersion W.ι
    have haimg : a ∈ W.ι ''ᵁ V₀ := ⟨⟨a, ha⟩, haV₀, rfl⟩
    have eimg : W.ι ''ᵁ V₀ ≤ q ⁻¹ᵁ U₀ := by
      rintro _ ⟨y, hy, rfl⟩
      exact e hy
    refine ⟨U₀, hU₀, W.ι ''ᵁ V₀, hVimg, haimg, eimg, ?_⟩
    have eV : V₀ ≤ W.ι ⁻¹ᵁ (W.ι ''ᵁ V₀) := fun y hy => ⟨y, hy, rfl⟩
    have hcomp : ((W.ι ≫ q).appLE U₀ V₀ e).hom =
        (W.ι.appLE (W.ι ''ᵁ V₀) V₀ eV).hom.comp (q.appLE U₀ (W.ι ''ᵁ V₀) eimg).hom :=
      (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_comp_appLE W.ι q U₀ (W.ι ''ᵁ V₀) V₀ eimg eV)).symm
    rw [hcomp] at hstd
    have _ : IsIso (W.ι.appLE (W.ι ''ᵁ V₀) V₀ eV) := by
      have h1 : IsIso (W.ι.app (W.ι ''ᵁ V₀)) :=
        Scheme.Hom.isIso_app W.ι (W.ι ''ᵁ V₀) (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
      have h2 : W.ι ⁻¹ᵁ (W.ι ''ᵁ V₀) = V₀ := by
        ext y; simp
      have h3 : IsIso (homOfLE eV) :=
        ⟨homOfLE h2.le, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      simp only [Scheme.Hom.appLE]
      infer_instance
    let eiso := (asIso (W.ι.appLE (W.ι ''ᵁ V₀) V₀ eV)).commRingCatIsoToRingEquiv
    have hinv : (q.appLE U₀ (W.ι ''ᵁ V₀) eimg).hom =
        eiso.symm.toRingHom.comp
          (eiso.toRingHom.comp (q.appLE U₀ (W.ι ''ᵁ V₀) eimg).hom) := by
      ext r; simp
    rw [hinv]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ eiso.symm hstd
  -- Step 2: Set up the 2-fibre product notation and smooth test representation `Q` of `augS`.
  let W : SchPseudofunctor.{u} := TauCeti.Stack.twoFiberProduct.{u + 1, u} f augS
  let fstW : W ⟶ X.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS
  let sndW : W ⟶ V.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS
  let mkCP {F₁ F₂ H : SchPseudofunctor.{u}} {α : F₁ ⟶ H} {β : F₂ ⟶ H} {b : Scheme.{u}ᵒᵖ}
      {c₁ c₂ : CategoricalPullback (α.app ⟨b⟩).toFunctor (β.app ⟨b⟩).toFunctor}
      (e : c₁ ≅ c₂) : (c₁.fst ≅ c₂.fst) × (c₁.snd ≅ c₂.snd) :=
    (⟨e.hom.fst, e.inv.fst, congrArg CategoricalPullback.Hom.fst e.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst e.inv_hom_id⟩,
     ⟨e.hom.snd, e.inv.snd, congrArg CategoricalPullback.Hom.snd e.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd e.inv_hom_id⟩)
  let eFst {b : Scheme.{u}ᵒᵖ} (w : W.obj ⟨b⟩) :
      ((L.app ⟨b⟩).toFunctor.obj w).fst ≅ w.fst :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverFst ⟨b⟩)).app w
  let eSnd {b : Scheme.{u}ᵒᵖ} (w : W.obj ⟨b⟩) :
      ((L.app ⟨b⟩).toFunctor.obj w).snd ≅ w.snd :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverSnd ⟨b⟩)).app w
  have heFst_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (w : W.obj ⟨b⟩),
      ((L.naturality v.toLoc).hom.toNatTrans.app w).fst ≫
        (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (eFst w).hom =
      (eFst ((W.map v.toLoc).toFunctor.obj w)).hom := by
    intro b b' v w
    have hn := NatTrans.congr_app
      (congrArg Cat.Hom₂.toNatTrans (hOverFst.hom.as.naturality v.toLoc)) w
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hn
    erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app L fstW v.toLoc w] at hn
    have hid : ∀ (F : (W.obj ⟨b⟩) ⟶ (X.toSchPseudofunctor.obj ⟨b'⟩)) (z : W.obj ⟨b⟩),
        ((Iso.refl F).hom.toNatTrans.app z) = 𝟙 _ := fun _ _ => rfl
    erw [hid, hid, Category.comp_id, Category.comp_id] at hn
    simp only [eFst, Cat.Hom.toNatIso, NatIso.ofComponents, Pseudofunctor.StrongTrans.isoApp_hom]
    exact hn.symm
  refine ⟨hUnr.1, hUnr.2.1, fun T t => ?_⟩
  obtain ⟨RL, -⟩ := hUnr.2.2 T t
  let tS : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor := t ≫ fstW ≫ f
  obtain ⟨Q, ⟨πQ, hpQ⟩⟩ := haugS.2.2 T tS
  let pQ : πQ.U ⟶ T := yoneda.preimage (πQ.a ≫ Q.toBase)
  have _ : Smooth pQ := hpQ
  have hpQ_eq : yoneda.map pQ = πQ.a ≫ Q.toBase := yoneda.map_preimage _
  let toW {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor) : W.obj ⟨b⟩ :=
    ⟨((t.app ⟨b⟩).toFunctor.obj c.snd).fst, c.fst, c.iso.symm⟩
  let toWMap {b : Scheme.{u}ᵒᵖ}
      {c₁ c₂ : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor}
      (k : c₁ ⟶ c₂) : toW c₁ ⟶ toW c₂ :=
    { fst := ((t.app ⟨b⟩).toFunctor.map k.snd).fst
      snd := k.fst
      w := by
        have hw := k.w
        change (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd).fst ≫ c₂.iso.inv =
          c₁.iso.inv ≫ (augS.app ⟨b⟩).toFunctor.map k.fst
        erw [Iso.comp_inv_eq, Category.assoc, hw, ← Category.assoc, c₁.iso.inv_hom_id,
          Category.id_comp]
        rfl }
  let toWIso {b : Scheme.{u}ᵒᵖ}
      {c₁ c₂ : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor}
      (e : c₁ ≅ c₂) : toW c₁ ≅ toW c₂ :=
    { hom := toWMap e.hom
      inv := toWMap e.inv
      hom_inv_id := CategoricalPullback.Hom.ext (by
        change ((t.app ⟨b⟩).toFunctor.map e.hom.snd ≫ (t.app ⟨b⟩).toFunctor.map e.inv.snd).fst = _
        rw [← CategoryTheory.Functor.map_comp, show e.hom.snd ≫ e.inv.snd = 𝟙 _ from
          congrArg CategoricalPullback.Hom.snd e.hom_inv_id, CategoryTheory.Functor.map_id]; rfl)
        (congrArg CategoricalPullback.Hom.fst e.hom_inv_id)
      inv_hom_id := CategoricalPullback.Hom.ext (by
        change ((t.app ⟨b⟩).toFunctor.map e.inv.snd ≫ (t.app ⟨b⟩).toFunctor.map e.hom.snd).fst = _
        rw [← CategoryTheory.Functor.map_comp, show e.inv.snd ≫ e.hom.snd = 𝟙 _ from
          congrArg CategoricalPullback.Hom.snd e.inv_hom_id, CategoryTheory.Functor.map_id]; rfl)
        (congrArg CategoricalPullback.Hom.fst e.inv_hom_id) }
  have htS_inv : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
      (tS.naturality v.toLoc).inv.toNatTrans.app x =
        (f.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x).fst ≫
          (f.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app x).fst := by
    intro b b' v x
    have h1 := Pseudofunctor.StrongTrans.comp_naturality_inv_app t (fstW ≫ f) v.toLoc x
    have h2 := Pseudofunctor.StrongTrans.comp_naturality_inv_app fstW f v.toLoc
      ((t.app ⟨b⟩).toFunctor.obj x)
    rw [h1, h2]
    dsimp only [fstW, TauCeti.Stack.twoFiberProduct.fst]
    erw [(f.app ⟨b'⟩).toFunctor.map_id, Category.comp_id]
    rfl
  let toWPull {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (c : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor) :
      toW ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} augS tS v).obj c) ≅
        (W.map v.toLoc).toFunctor.obj (toW c) :=
    CategoricalPullback.mkIso
      (mkCP ((Cat.Hom.toNatIso (t.naturality v.toLoc)).app c.snd)).1 (Iso.refl _) (by
        have hcomp_t : (f.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c.snd).fst ≫
            (f.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).hom.toNatTrans.app c.snd).fst = 𝟙 _ := by
          rw [← (f.app ⟨b'⟩).toFunctor.map_comp,
            show ((t.naturality v.toLoc).inv.toNatTrans.app c.snd).fst ≫
                ((t.naturality v.toLoc).hom.toNatTrans.app c.snd).fst = 𝟙 _ from
              congrArg CategoricalPullback.Hom.fst
                (Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality v.toLoc) c.snd),
            (f.app ⟨b'⟩).toFunctor.map_id]
        have h1 : (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v c).hom ≫
            (f.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).hom.toNatTrans.app c.snd).fst ≫
            (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f augS v (toW c)).hom = 𝟙 _ := by
          rw [TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} augS tS v c,
            TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} f augS v (toW c)]
          dsimp only [toW]
          rw [htS_inv]
          have hf_cancel : (f.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd).fst ≫
              (f.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd).fst = 𝟙 _ :=
            Cat.Hom.inv_hom_id_toNatTrans_app (f.naturality v.toLoc) _
          have hS_cancel : (S.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
              (S.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.inv = 𝟙 _ := by
            rw [← (S.toSchPseudofunctor.map v.toLoc).toFunctor.map_comp, c.iso.hom_inv_id,
              (S.toSchPseudofunctor.map v.toLoc).toFunctor.map_id]
          have haug_cancel : (augS.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
              (augS.naturality v.toLoc).inv.toNatTrans.app c.fst = 𝟙 _ :=
            Cat.Hom.hom_inv_id_toNatTrans_app (augS.naturality v.toLoc) _
          simp only [Category.assoc, Iso.symm_hom]
          erw [Category.assoc ((S.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom),
            Category.assoc ((f.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd).fst),
            ← Category.assoc ((f.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c.snd).fst),
            hcomp_t, Category.id_comp,
            ← Category.assoc ((f.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd).fst),
            hf_cancel, Category.id_comp,
            ← Category.assoc ((S.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom),
            hS_cancel, Category.id_comp, haug_cancel]
          rfl
        have hiso1 : ((W.map v.toLoc).toFunctor.obj (toW c)).iso =
            TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f augS v (toW c) :=
          TauCeti.Stack.twoFiberProduct.map_obj_iso.{u + 1, u} f augS v (toW c)
        have hiso2 : (toW ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} augS tS v).obj c)).iso =
            (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v c).symm :=
          congrArg Iso.symm (TauCeti.Stack.twoFiberProduct.map_obj_iso.{u + 1, u} augS tS v c)
        dsimp only [mkCP, Iso.refl_hom]
        rw [hiso1, hiso2, Iso.symm_hom]
        erw [(augS.app ⟨b'⟩).toFunctor.map_id, Category.comp_id]
        exact ((Iso.eq_inv_comp (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v c)).mpr
          h1).trans (Category.comp_id _))
  -- Step 3: Build the induced endomorphism `LQ : Q.space ⟶ Q.space` over `T`.
  let lqObj {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor) :
      CategoricalPullback (augS.app ⟨b⟩).toFunctor (tS.app ⟨b⟩).toFunctor :=
    ⟨((L.app ⟨b⟩).toFunctor.obj (toW c)).snd, c.snd,
      ((L.app ⟨b⟩).toFunctor.obj (toW c)).iso.symm ≪≫
        (f.app ⟨b⟩).toFunctor.mapIso (eFst (toW c))⟩
  let LQ : Q.space ⟶ Q.space :=
    { app := fun b => TypeCat.ofHom (fun z => Q.pointOf (lqObj (Q.objOf z)))
      naturality := fun {b b'} v => by
        ext z
        change Q.pointOf (lqObj (Q.objOf (Q.space.map v z))) =
          Q.space.map v (Q.pointOf (lqObj (Q.objOf z)))
        rw [← Q.pointOf_restrict v (lqObj (Q.objOf z))]
        apply Q.pointOf_eq_iff.2
        have hQ : Nonempty (Q.objOf (Q.space.map v z) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} augS tS v).obj (Q.objOf z)) :=
          Q.pointOf_eq_iff.1 (by rw [Q.pointOf_objOf, Q.pointOf_restrict, Q.pointOf_objOf])
        obtain ⟨eQ⟩ := hQ
        let c := Q.objOf z
        let eW : toW (Q.objOf (Q.space.map v z)) ≅ (W.map v.toLoc).toFunctor.obj (toW c) :=
          toWIso eQ ≪≫ toWPull v c
        let eL : (L.app ⟨b'⟩).toFunctor.obj (toW (Q.objOf (Q.space.map v z))) ≅
            (W.map v.toLoc).toFunctor.obj ((L.app ⟨b⟩).toFunctor.obj (toW c)) :=
          (L.app ⟨b'⟩).toFunctor.mapIso eW ≪≫
            (Cat.Hom.toNatIso (L.naturality v.toLoc)).app (toW c)
        refine ⟨CategoricalPullback.mkIso (mkCP eL).2 (mkCP eQ).2 ?_⟩
        let c' := Q.objOf (Q.space.map v z)
        let y' := (L.app ⟨b'⟩).toFunctor.obj (toW c')
        let y := (L.app ⟨b⟩).toFunctor.obj (toW c)
        have heLw : (augS.app ⟨b'⟩).toFunctor.map eL.hom.snd =
            y'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map eL.hom.fst ≫
              (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f augS v y).hom := by
          have hw := eL.hom.w
          erw [Iso.eq_inv_comp]
          exact hw.symm
        have hmid : (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f augS v y).hom ≫
            (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v (lqObj c)).hom =
            (f.naturality v.toLoc).hom.toNatTrans.app y.fst ≫
              (S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                ((f.app ⟨b⟩).toFunctor.map (eFst (toW c)).hom) ≫
              (tS.naturality v.toLoc).inv.toNatTrans.app c.snd := by
          erw [TauCeti.Stack.twoFiberProduct.mapIso_hom, TauCeti.Stack.twoFiberProduct.mapIso_hom]
          dsimp only [lqObj, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
          have haug : (augS.naturality v.toLoc).inv.toNatTrans.app y.snd ≫
              (augS.naturality v.toLoc).hom.toNatTrans.app y.snd = 𝟙 _ :=
            Cat.Hom.inv_hom_id_toNatTrans_app (augS.naturality v.toLoc) y.snd
          simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
          rw [← Category.assoc ((augS.naturality v.toLoc).inv.toNatTrans.app y.snd), haug,
            Category.id_comp]
          have hyc : (S.toSchPseudofunctor.map v.toLoc).toFunctor.map y.iso.hom ≫
              (S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                (y.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map (eFst (toW c)).hom) =
              (S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                ((f.app ⟨b⟩).toFunctor.map (eFst (toW c)).hom) := by
            rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_assoc]
          erw [← Category.assoc ((S.toSchPseudofunctor.map v.toLoc).toFunctor.map y.iso.hom), hyc]
          rfl
        have hnatf : (f.naturality v.toLoc).hom.toNatTrans.app y.fst ≫
            (S.toSchPseudofunctor.map v.toLoc).toFunctor.map
              ((f.app ⟨b⟩).toFunctor.map (eFst (toW c)).hom) =
            (f.app ⟨b'⟩).toFunctor.map
              ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map (eFst (toW c)).hom) ≫
              (f.naturality v.toLoc).hom.toNatTrans.app (toW c).fst :=
          ((f.naturality v.toLoc).hom.toNatTrans.naturality (eFst (toW c)).hom).symm
        have heFst_step : eL.hom.fst ≫
            (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (eFst (toW c)).hom =
            (eFst (toW c')).hom ≫ eW.hom.fst := by
          change (((L.app ⟨b'⟩).toFunctor.map eW.hom).fst ≫
              ((L.naturality v.toLoc).hom.toNatTrans.app (toW c)).fst) ≫
              (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (eFst (toW c)).hom = _
          erw [Category.assoc, heFst_nat v (toW c)]
          exact ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hOverFst ⟨b'⟩)).hom.naturality eW.hom)
        have hcancel_tS : (f.app ⟨b'⟩).toFunctor.map
            ((t.naturality v.toLoc).hom.toNatTrans.app c.snd).fst ≫
            (f.naturality v.toLoc).hom.toNatTrans.app (toW c).fst ≫
            (tS.naturality v.toLoc).inv.toNatTrans.app c.snd = 𝟙 _ := by
          rw [htS_inv v c.snd]
          erw [← Category.assoc ((f.naturality v.toLoc).hom.toNatTrans.app _),
            Cat.Hom.hom_inv_id_toNatTrans_app (f.naturality v.toLoc), Category.id_comp,
            ← CategoryTheory.Functor.map_comp]
          have hth : ((t.naturality v.toLoc).hom.toNatTrans.app c.snd).fst ≫
              ((t.naturality v.toLoc).inv.toNatTrans.app c.snd).fst = 𝟙 _ :=
            congrArg CategoricalPullback.Hom.fst (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality v.toLoc) c.snd)
          rw [hth, CategoryTheory.Functor.map_id]
        change (augS.app ⟨b'⟩).toFunctor.map eL.hom.snd ≫
            (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v (lqObj c)).hom =
          (y'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map (eFst (toW c')).hom) ≫
            (f.app ⟨b'⟩).toFunctor.map ((t.app ⟨b'⟩).toFunctor.map eQ.hom.snd).fst
        calc (augS.app ⟨b'⟩).toFunctor.map eL.hom.snd ≫
              (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v (lqObj c)).hom
            = y'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map eL.hom.fst ≫
                ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f augS v y).hom ≫
                (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} augS tS v (lqObj c)).hom) := by
                  rw [heLw]; exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
          _ = y'.iso.inv ≫ (f.app ⟨b'⟩).toFunctor.map
                (eL.hom.fst ≫ (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (eFst (toW c)).hom) ≫
                (f.naturality v.toLoc).hom.toNatTrans.app (toW c).fst ≫
                (tS.naturality v.toLoc).inv.toNatTrans.app c.snd := by
                  erw [hmid, ← Category.assoc ((f.naturality _).hom.toNatTrans.app _), hnatf,
                    Category.assoc, ← Category.assoc ((f.app ⟨b'⟩).toFunctor.map eL.hom.fst),
                    ← (f.app ⟨b'⟩).toFunctor.map_comp]
          _ = _ := by
                  rw [heFst_step]
                  have heWf : eW.hom.fst = ((t.app ⟨b'⟩).toFunctor.map eQ.hom.snd).fst ≫
                      ((t.naturality v.toLoc).hom.toNatTrans.app c.snd).fst := rfl
                  rw [heWf]
                  erw [(f.app ⟨b'⟩).toFunctor.map_comp, (f.app ⟨b'⟩).toFunctor.map_comp]
                  simp only [Category.assoc]
                  erw [hcancel_tS, Category.comp_id]
                  rfl }
  have hLQ_base : LQ ≫ Q.toBase = Q.toBase := by
    ext b z
    have : (Q.equiv b).IsEquivalence := Q.isEquivalence b
    change Q.toBase.app b (Q.pointOf (lqObj (Q.objOf z))) = Q.toBase.app b z
    rw [Q.toBase_app, Q.toBase_app]
    have he := (Q.equiv b).asEquivalence.counitIso.app (lqObj (Q.objOf z))
    exact hom_eq (yoneda.obj T) he.hom.snd
  -- Helper: cancel `t.naturality.hom.fst ≫ f.naturality.hom ≫ tS.naturality.inv`.
  have hcancel_tS : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
      (f.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).hom.toNatTrans.app x).fst ≫
        (f.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x).fst ≫
        (tS.naturality v.toLoc).inv.toNatTrans.app x = 𝟙 _ := by
    intro b b' v x
    rw [htS_inv v x]
    erw [← Category.assoc ((f.naturality v.toLoc).hom.toNatTrans.app _),
      Cat.Hom.hom_inv_id_toNatTrans_app (f.naturality v.toLoc), Category.id_comp,
      ← CategoryTheory.Functor.map_comp]
    have hth : ((t.naturality v.toLoc).hom.toNatTrans.app x).fst ≫
        ((t.naturality v.toLoc).inv.toNatTrans.app x).fst = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.fst (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality v.toLoc) x)
    rw [hth, CategoryTheory.Functor.map_id]
  -- Step 4: Pullback characterization along `LQ` for any `SpaceRep L tA`.
  -- Step 4: Pullback characterization along `LQ` for any `SpaceRep L tA`.
  have hpb := fun {A : Scheme.{u}} (qA : A ⟶ T)
      (tA : (schemeStack A).toSchPseudofunctor ⟶ W)
      (hα : tA ≫ fstW ≅ Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map qA) ≫ t ≫ fstW)
      (R : SpaceRep L tA) =>
    smoothFibreEndo_pullback f augS L hOverFst t Q LQ (fun _ _ => rfl) heFst_nat hcancel_tS qA tA hα R
  -- Apply `hpb` to `t` (giving `RL.space ≅ pullback LQ σ`) and to `sQ` (giving `FL.space ≅ pullback LQ πQ.a`).
  let hαT : t ≫ fstW ≅ Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (𝟙 T)) ≫ t ≫ fstW :=
    (Pseudofunctor.yonedaEquiv.{u + 1} X.toSchPseudofunctor T).fullyFaithfulFunctor.preimageIso
      (eqToIso (congrArg (fun y : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ =>
        ((t.app ⟨op T⟩).toFunctor.obj y).fst) (ULift.ext (Discrete.ext (by simp; rfl)))))
  obtain ⟨σ, toSrcR, hσ_app, hpbR⟩ := hpb (𝟙 T) t hαT RL
  let q0 : Q.space.obj (op πQ.U) := πQ.a.app (op πQ.U) (𝟙 πQ.U)
  have hq0_base : (Q.objOf q0).snd.down.as = pQ := by
    have := Q.toBase_app (op πQ.U) q0
    have h2 : Q.toBase.app (op πQ.U) q0 = pQ := by
      change (πQ.a ≫ Q.toBase).app (op πQ.U) (𝟙 πQ.U) = pQ
      rw [← hpQ_eq]
      exact Category.id_comp pQ
    exact this.symm.trans h2
  let w0 : W.obj ⟨op πQ.U⟩ := toW (Q.objOf q0)
  let sQ : (schemeStack πQ.U).toSchPseudofunctor ⟶ W :=
    Pseudofunctor.yonedaPullbackObj W πQ.U w0
  let e_sQ_id : (sQ.app ⟨op πQ.U⟩).toFunctor.obj ⟨⟨𝟙 πQ.U⟩⟩ ≅ w0 :=
    (Cat.Hom.toNatIso (W.mapId ⟨op πQ.U⟩)).app w0
  let iQ := Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map pQ)
  let hq0_pt : (Q.objOf q0).snd = (⟨⟨𝟙 πQ.U ≫ pQ⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op πQ.U⟩) :=
    ULift.ext (Discrete.ext (by rw [hq0_base, Category.id_comp]))
  let hαQ_id : ((sQ ≫ fstW).app ⟨op πQ.U⟩).toFunctor.obj ⟨⟨𝟙 πQ.U⟩⟩ ≅
      ((iQ ≫ t ≫ fstW).app ⟨op πQ.U⟩).toFunctor.obj (show (schemeStack πQ.U).toSchPseudofunctor.obj ⟨op πQ.U⟩ from ⟨⟨𝟙 πQ.U⟩⟩) :=
    (mkCP e_sQ_id).1 ≪≫ eqToIso (congrArg (fun y : (schemeStack T).toSchPseudofunctor.obj ⟨op πQ.U⟩ =>
      ((t.app ⟨op πQ.U⟩).toFunctor.obj y).fst) hq0_pt)
  let hαQ : sQ ≫ fstW ≅ iQ ≫ t ≫ fstW :=
    (Pseudofunctor.yonedaEquiv.{u + 1} X.toSchPseudofunctor πQ.U).fullyFaithfulFunctor.preimageIso hαQ_id
  obtain ⟨FL, ⟨πL, hg⟩⟩ := hUnr.2.2 πQ.U sQ
  let g : πL.U ⟶ πQ.U := yoneda.preimage (πL.a ≫ FL.toBase)
  have _ : Unramified g := hg
  have hg_eq : yoneda.map g = πL.a ≫ FL.toBase := yoneda.map_preimage _
  obtain ⟨aQ, toSrcF, haQ_app, hpbF⟩ := hpb pQ sQ hαQ FL
  have haQ_eq : aQ = πQ.a := by
    apply yonedaEquiv.injective
    change aQ.app (op πQ.U) (𝟙 πQ.U) = q0
    rw [haQ_app (op πQ.U) (𝟙 πQ.U), ← Q.pointOf_objOf q0]
    apply Q.pointOf_eq_iff.2
    have hαQ_eval : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hαQ ⟨op πQ.U⟩)).app
        ⟨⟨𝟙 πQ.U⟩⟩ = hαQ_id := by
      apply Iso.ext
      have hm := (Pseudofunctor.yonedaEquiv.{u + 1} X.toSchPseudofunctor πQ.U).fullyFaithfulFunctor.map_preimage
        (X := sQ ≫ fstW) (Y := iQ ≫ t ≫ fstW) hαQ_id.hom
      simp only [Pseudofunctor.yonedaEquiv_functor, Pseudofunctor.yonedaEvaluation_map] at hm
      change (Pseudofunctor.StrongTrans.isoApp hαQ ⟨op πQ.U⟩).hom.toNatTrans.app ⟨⟨𝟙 πQ.U⟩⟩ = hαQ_id.hom
      rw [Pseudofunctor.StrongTrans.isoApp_hom]
      exact hm
    refine ⟨CategoricalPullback.mkIso (mkCP e_sQ_id).2 (eqToIso hq0_pt.symm) ?_⟩
    have hew : (augS.app ⟨op πQ.U⟩).toFunctor.map e_sQ_id.hom.snd ≫ (Q.objOf q0).iso.hom =
        ((sQ.app ⟨op πQ.U⟩).toFunctor.obj ⟨⟨𝟙 πQ.U⟩⟩).iso.inv ≫
          (f.app ⟨op πQ.U⟩).toFunctor.map e_sQ_id.hom.fst :=
      (Iso.eq_inv_comp _).mpr (by
        have h := e_sQ_id.hom.w.symm
        change ((sQ.app ⟨op πQ.U⟩).toFunctor.obj ⟨⟨𝟙 πQ.U⟩⟩).iso.hom ≫
            (augS.app ⟨op πQ.U⟩).toFunctor.map e_sQ_id.hom.snd =
          (f.app ⟨op πQ.U⟩).toFunctor.map e_sQ_id.hom.fst ≫ (Q.objOf q0).iso.inv at h
        rw [← Category.assoc, h]
        exact (Category.assoc _ _ _).trans (by erw [Iso.inv_hom_id, Category.comp_id]))
    change (augS.app ⟨op πQ.U⟩).toFunctor.map e_sQ_id.hom.snd ≫ (Q.objOf q0).iso.hom =
      (((sQ.app ⟨op πQ.U⟩).toFunctor.obj ⟨⟨𝟙 πQ.U⟩⟩).iso.inv ≫
        (f.app ⟨op πQ.U⟩).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hαQ ⟨op πQ.U⟩)).app ⟨⟨𝟙 πQ.U⟩⟩).hom) ≫
        (f.app ⟨op πQ.U⟩).toFunctor.map ((t.app ⟨op πQ.U⟩).toFunctor.map (eqToHom hq0_pt.symm)).fst
    rw [hew, hαQ_eval, Category.assoc]
    congr 1
    erw [← (f.app ⟨op πQ.U⟩).toFunctor.map_comp]
    congr 1
    have hc : (eqToIso (congrArg (fun y : (schemeStack T).toSchPseudofunctor.obj ⟨op πQ.U⟩ =>
        ((t.app ⟨op πQ.U⟩).toFunctor.obj y).fst) hq0_pt)).hom ≫
        ((t.app ⟨op πQ.U⟩).toFunctor.map (eqToHom hq0_pt.symm)).fst = 𝟙 _ := by
      have hgen : ∀ (p₁ p₂ : (schemeStack T).toSchPseudofunctor.obj ⟨op πQ.U⟩) (hp : p₁ = p₂),
          (eqToIso (congrArg (fun y : (schemeStack T).toSchPseudofunctor.obj ⟨op πQ.U⟩ =>
            ((t.app ⟨op πQ.U⟩).toFunctor.obj y).fst) hp)).hom ≫
            ((t.app ⟨op πQ.U⟩).toFunctor.map (eqToHom hp.symm)).fst = 𝟙 _ := by
        rintro p₁ _ rfl; simp [(t.app ⟨op πQ.U⟩).toFunctor.map_id]
      exact hgen _ _ hq0_pt
    erw [Iso.trans_hom, Category.assoc, hc, Category.comp_id]
  rw [haQ_eq] at hpbF
  -- Step 5: Pull back `πL.a ≫ toSrcF` along `πQ.a` to compare `pM_Q` and `gM` in `U_Q`.
  have hrQ := πQ.isEtaleAtlas.relativelyRepresentable
  have htoSrcF_et : MorphismProperty.presheaf @Etale toSrcF := by
    have _ : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
    exact (MorphismProperty.presheaf @Etale.{u}).of_isPullback hpbF.flip πQ.isEtaleAtlas.etale
  let M : Scheme.{u} := hrQ.pullback (πL.a ≫ toSrcF)
  let pM_Q : M ⟶ πQ.U := hrQ.fst' (πL.a ≫ toSrcF)
  let pM_L : M ⟶ πL.U := hrQ.snd (πL.a ≫ toSrcF)
  have _ : Etale pM_L := πQ.isEtaleAtlas.etale_snd (πL.a ≫ toSrcF)
  have _ : Surjective pM_L := πQ.isEtaleAtlas.surjective_snd (πL.a ≫ toSrcF)
  have _ : Etale pM_Q := by
    have _ : (MorphismProperty.presheaf @Etale.{u}).IsMultiplicative :=
      MorphismProperty.relative_isMultiplicative _
    have hcomp_et : MorphismProperty.presheaf @Etale (πL.a ≫ toSrcF) :=
      MorphismProperty.comp_mem _ _ _ πL.isEtaleAtlas.etale htoSrcF_et
    have _ : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
    exact MorphismProperty.of_relative_map
      ((MorphismProperty.presheaf @Etale.{u}).of_isPullback
        (hrQ.isPullback' (πL.a ≫ toSrcF)).flip hcomp_et)
  let gM : M ⟶ πQ.U := pM_L ≫ g
  have _ : Unramified gM := inferInstance
  have hgM_w : yoneda.map gM ≫ πQ.a = yoneda.map pM_Q ≫ πQ.a ≫ LQ := by
    calc yoneda.map gM ≫ πQ.a
        = yoneda.map pM_L ≫ πL.a ≫ FL.toBase ≫ πQ.a := by
            simp only [gM, Functor.map_comp, Category.assoc, hg_eq]
      _ = yoneda.map pM_L ≫ πL.a ≫ toSrcF ≫ LQ := by rw [← hpbF.w]
      _ = yoneda.map pM_Q ≫ πQ.a ≫ LQ := by
            rw [← Category.assoc πL.a toSrcF, ← Category.assoc (yoneda.map pM_L)]
            change (yoneda.map (hrQ.snd (πL.a ≫ toSrcF)) ≫ πL.a ≫ toSrcF) ≫ LQ = _
            rw [← (hrQ.isPullback' (πL.a ≫ toSrcF)).w, Category.assoc]
  have hgM_base : gM ≫ pQ = pM_Q ≫ pQ := yoneda.map_injective (by
    calc yoneda.map (gM ≫ pQ)
        = (yoneda.map gM ≫ πQ.a) ≫ Q.toBase := by
            rw [yoneda.map_comp gM pQ, hpQ_eq, Category.assoc]
      _ = yoneda.map pM_Q ≫ πQ.a ≫ Q.toBase := by
            rw [hgM_w, Category.assoc, Category.assoc, hLQ_base]
      _ = yoneda.map (pM_Q ≫ pQ) := by
            rw [← hpQ_eq, ← yoneda.map_comp pM_Q pQ])
  -- Step 6: Show `gM : M ⟶ πQ.U` is étale via `scheme_etale_of_unramified_of_smooth_equal_relDim`.
  have hgM_et : Etale gM := by
    apply hEtaleLocal gM
    intro m
    obtain ⟨d₁, W₁, hm₁, hd₁⟩ := hSmoothLocal pQ (pM_Q m)
    obtain ⟨d₂, W₂, hm₂, hd₂⟩ := hSmoothLocal pQ (gM m)
    let M₀ : M.Opens := pM_Q ⁻¹ᵁ W₁ ⊓ gM ⁻¹ᵁ W₂
    have hm₀ : m ∈ M₀ := ⟨hm₁, hm₂⟩
    have hd_eq : d₁ = d₂ := by
      let bM : M ⟶ T := pM_Q ≫ pQ
      let q₁ : Q.space.obj (op M) := πQ.a.app (op M) pM_Q
      let q₂ : Q.space.obj (op M) := πQ.a.app (op M) gM
      have hq₁₂ : q₂ = Q.pointOf (lqObj (Q.objOf q₁)) := by
        have h := congrArg (fun k : yoneda.obj M ⟶ Q.space => k.app (op M) (𝟙 M)) hgM_w
        simpa [q₁, q₂, LQ, Category.id_comp] using h
      have hL12_ne : Nonempty (Q.objOf q₂ ≅ lqObj (Q.objOf q₁)) :=
        Q.pointOf_eq_iff.1 (by rw [Q.pointOf_objOf, hq₁₂])
      obtain ⟨eL12⟩ := hL12_ne
      have hq₁_base : (Q.objOf q₁).snd = ⟨⟨bM⟩⟩ := ULift.ext (Discrete.ext (by
        refine (Q.toBase_app (op M) q₁).symm.trans ?_
        have := congrArg (fun k : yoneda.obj πQ.U ⟶ yoneda.obj T => k.app (op M) pM_Q) hpQ_eq
        simpa [q₁, bM] using this.symm))
      have hq₂_base : (Q.objOf q₂).snd = ⟨⟨bM⟩⟩ := ULift.ext (Discrete.ext (by
        refine (Q.toBase_app (op M) q₂).symm.trans ?_
        have := congrArg (fun k : yoneda.obj πQ.U ⟶ yoneda.obj T => k.app (op M) gM) hpQ_eq
        simpa [q₂, bM, hgM_base] using this.symm))
      let ev : (Q.objOf q₂).fst ≅ (Q.objOf q₁).fst :=
        (mkCP eL12).1 ≪≫ eSnd (toW (Q.objOf q₁))
      exact smoothFibre_relDim_eq augS tS Q πQ pQ hpQ_eq pM_Q gM hgM_base m d₁ d₂ W₁ W₂ hm₁ hm₂ hq₁_base hq₂_base ev
    subst hd_eq
    refine ⟨M₀, hm₀, ?_⟩
    let g₀ : M₀.toScheme ⟶ W₂.toScheme := gM.resLE W₂ M₀ inf_le_right
    have _ : Unramified g₀ := by
      have hg₀_w : g₀ ≫ W₂.ι = M₀.ι ≫ gM := Scheme.Hom.resLE_comp_ι gM inf_le_right
      have _ : Unramified (g₀ ≫ W₂.ι) := hg₀_w.symm ▸ inferInstance
      exact Unramified.of_comp g₀ W₂.ι
    have hp₀_eq : g₀ ≫ (W₂.ι ≫ pQ) = pM_Q.resLE W₁ M₀ inf_le_left ≫ (W₁.ι ≫ pQ) := by
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι gM inf_le_right,
        ← Category.assoc (pM_Q.resLE W₁ M₀ inf_le_left), Scheme.Hom.resLE_comp_ι pM_Q inf_le_left,
        Category.assoc, hgM_base, Category.assoc]
    have _ : Etale (pM_Q.resLE W₁ M₀ inf_le_left) := by
      have hr : pM_Q.resLE W₁ M₀ inf_le_left ≫ W₁.ι = M₀.ι ≫ pM_Q :=
        Scheme.Hom.resLE_comp_ι pM_Q inf_le_left
      have _ : Etale (pM_Q.resLE W₁ M₀ inf_le_left ≫ W₁.ι) := hr.symm ▸ inferInstance
      exact Etale.of_comp (pM_Q.resLE W₁ M₀ inf_le_left) W₁.ι
    have _ : SmoothOfRelativeDimension d₁ (pM_Q.resLE W₁ M₀ inf_le_left ≫ (W₁.ι ≫ pQ)) := by
      have h : SmoothOfRelativeDimension (0 + d₁)
          (pM_Q.resLE W₁ M₀ inf_le_left ≫ (W₁.ι ≫ pQ)) := inferInstance
      rwa [zero_add] at h
    have _ : Etale g₀ :=
      scheme_etale_of_unramified_of_smooth_equal_relDim d₁ g₀ _ (W₂.ι ≫ pQ) hp₀_eq
    rw [← Scheme.Hom.resLE_comp_ι gM inf_le_right]
    infer_instance
  -- Step 7: Pull back `gM` along `σ` to get an étale presentation of `RL.space` étale over `T`.
  let E : Scheme.{u} := hrQ.pullback σ
  let pE_Q : E ⟶ πQ.U := hrQ.fst' σ
  let pE_T : E ⟶ T := hrQ.snd σ
  have _ : Etale pE_T := πQ.isEtaleAtlas.etale_snd σ
  have _ : Surjective pE_T := πQ.isEtaleAtlas.surjective_snd σ
  let N : Scheme.{u} := pullback gM pE_Q
  let aN_L : yoneda.obj N ⟶ RL.space :=
    hpbR.lift (yoneda.map (pullback.fst gM pE_Q ≫ pM_L) ≫ πL.a ≫ toSrcF)
      (yoneda.map (pullback.snd gM pE_Q ≫ pE_T)) (by
        calc yoneda.map (pullback.fst gM pE_Q ≫ pM_L) ≫ (πL.a ≫ toSrcF) ≫ LQ
            = yoneda.map (pullback.fst gM pE_Q) ≫ yoneda.map pM_L ≫ πL.a ≫ FL.toBase ≫ πQ.a := by
                simp only [Functor.map_comp, Category.assoc, ← hpbF.w]
          _ = yoneda.map (pullback.fst gM pE_Q ≫ gM) ≫ πQ.a := by
                simp only [gM, Functor.map_comp, Category.assoc, hg_eq]
          _ = yoneda.map (pullback.snd gM pE_Q ≫ pE_Q) ≫ πQ.a := by
                rw [pullback.condition]
          _ = yoneda.map (pullback.snd gM pE_Q ≫ pE_T) ≫ σ := by
                rw [Functor.map_comp, Category.assoc, (hrQ.isPullback' σ).w, ← Category.assoc,
                  ← Functor.map_comp])
  have haN : EtaleAtlas aN_L := by
    let aM : yoneda.obj M ⟶ FL.space := yoneda.map pM_L ≫ πL.a
    have haM : EtaleAtlas aM := πL.isEtaleAtlas.yoneda_map_comp pM_L
    let K : SchemePresheaf.{u} := pullback RL.toBase (yoneda.map pE_T)
    let aN_K : yoneda.obj N ⟶ K :=
      pullback.lift aN_L (yoneda.map (pullback.snd gM pE_Q)) (by
        simp [aN_L, Functor.map_comp, Category.assoc])
    let f_K : K ⟶ FL.space :=
      hpbF.lift (pullback.fst RL.toBase (yoneda.map pE_T) ≫ toSrcR)
        (pullback.snd RL.toBase (yoneda.map pE_T) ≫ yoneda.map pE_Q) (by
          rw [Category.assoc, hpbR.w, ← Category.assoc, pullback.condition,
            Category.assoc, Category.assoc, (hrQ.isPullback' σ).w])
    have hK_pb : IsPullback f_K (pullback.snd RL.toBase (yoneda.map pE_T))
        FL.toBase (yoneda.map pE_Q) := by
      refine ⟨⟨by simp [f_K]⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
      · intro c
        refine pullback.lift (hpbR.lift (c.fst ≫ toSrcF) (c.snd ≫ yoneda.map pE_T) (by
          rw [Category.assoc, hpbF.w, ← Category.assoc, c.condition, Category.assoc,
            (hrQ.isPullback' σ).w, ← Category.assoc])) c.snd (by simp)
      · intro c
        apply hpbF.hom_ext
        · simp [f_K, Category.assoc]
        · simp [f_K, Category.assoc, c.condition]
      · intro c; simp
      · intro c k hk₁ hk₂
        apply pullback.hom_ext
        · apply hpbR.hom_ext
          · have := congrArg (· ≫ toSrcF) hk₁
            simpa [f_K, Category.assoc] using this
          · rw [Category.assoc, pullback.condition, ← Category.assoc, hk₂, Category.assoc]
            simp
        · simpa using hk₂
    have hNK_w : yoneda.map (pullback.fst gM pE_Q) ≫ aM = aN_K ≫ f_K := by
      apply hpbF.hom_ext
      · simp [aN_K, f_K, aN_L, aM, Category.assoc, Functor.map_comp]
      · simp [aN_K, f_K, aM, Category.assoc, ← hg_eq, ← Functor.map_comp, pullback.condition, gM]
    have hNK_pb : IsPullback (yoneda.map (pullback.fst gM pE_Q)) aN_K aM f_K := by
      have hout : IsPullback (yoneda.map (pullback.fst gM pE_Q))
          (aN_K ≫ pullback.snd RL.toBase (yoneda.map pE_T))
          (aM ≫ FL.toBase) (yoneda.map pE_Q) := by
        rw [pullback.lift_snd,
          show aM ≫ FL.toBase = yoneda.map gM by simp [aM, gM, hg_eq, Functor.map_comp]]
        exact (IsPullback.of_hasPullback gM pE_Q).map yoneda
      exact IsPullback.of_bot hout hNK_w hK_pb
    have _ : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
    have _ : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Surjective.{u}
    have _ : (MorphismProperty.presheaf @Etale.{u}).IsMultiplicative :=
      MorphismProperty.relative_isMultiplicative _
    have _ : (MorphismProperty.presheaf @Surjective.{u}).IsMultiplicative :=
      MorphismProperty.relative_isMultiplicative _
    have hfst_et : MorphismProperty.presheaf @Etale (pullback.fst RL.toBase (yoneda.map pE_T)) :=
      (MorphismProperty.presheaf @Etale.{u}).of_isPullback
        (IsPullback.of_hasPullback RL.toBase (yoneda.map pE_T)).flip
        (MorphismProperty.relative_map (inferInstance : Etale pE_T))
    have hfst_surj : MorphismProperty.presheaf @Surjective (pullback.fst RL.toBase (yoneda.map pE_T)) :=
      (MorphismProperty.presheaf @Surjective.{u}).of_isPullback
        (IsPullback.of_hasPullback RL.toBase (yoneda.map pE_T)).flip
        (MorphismProperty.relative_map (inferInstance : Surjective pE_T))
    have haN_eq : aN_L = aN_K ≫ pullback.fst RL.toBase (yoneda.map pE_T) :=
      (pullback.lift_fst _ _ _).symm
    rw [haN_eq]
    exact ⟨(MorphismProperty.presheaf @Etale.{u}).comp_mem _ _
        ((MorphismProperty.presheaf @Etale.{u}).of_isPullback hNK_pb haM.etale) hfst_et,
      (MorphismProperty.presheaf @Surjective.{u}).comp_mem _ _
        ((MorphismProperty.presheaf @Surjective.{u}).of_isPullback hNK_pb haM.surjective) hfst_surj⟩
  refine ⟨RL, ⟨⟨N, aN_L, haN⟩, ?_⟩⟩
  have hcomp : yoneda.preimage (aN_L ≫ RL.toBase) = pullback.snd gM pE_Q ≫ pE_T :=
    yoneda.map_injective (by rw [yoneda.map_preimage, hpbR.lift_snd])
  show Etale (yoneda.preimage (aN_L ≫ RL.toBase))
  rw [hcomp]
  infer_instance

/-- First projection of `X ×_S V → X` inherits representable smoothness from `augS`,
specializing `twoFibreProductFst_isRepresentableWith` to `HoldsViaSome @Smooth`. -/
theorem twoFibreProductFst_isRepresentableWith_smooth
    (haugS : IsRepresentableWith (HoldsViaSome @Smooth) augS) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS) :=
  twoFibreProductFst_isRepresentableWith f augS haugS

/-- Unique comparison of any two maps into the terminal pseudofunctor. -/
noncomputable def terminalHomIso {K : SchPseudofunctor.{u}}
    (φ ψ : K ⟶ TauCeti.Stack.terminal.{u + 1, u}) : φ ≅ ψ where
  hom := TauCeti.Stack.terminal.homMk φ ψ
  inv := TauCeti.Stack.terminal.homMk ψ φ
  hom_inv_id :=
    TauCeti.Stack.terminal.hom_ext φ φ
      (TauCeti.Stack.terminal.homMk φ ψ ≫ TauCeti.Stack.terminal.homMk ψ φ) (𝟙 φ)
  inv_hom_id :=
    TauCeti.Stack.terminal.hom_ext ψ ψ
      (TauCeti.Stack.terminal.homMk ψ φ ≫ TauCeti.Stack.terminal.homMk φ ψ) (𝟙 ψ)

/-- The unique cell `fst ≫ tX ≅ snd ≫ tV` into the terminal. -/
noncomputable def twoFibreProduct_δterm :
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≫
        TauCeti.Stack.terminal.lift.{u + 1, u} X.toSchPseudofunctor ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS ≫
        TauCeti.Stack.terminal.lift.{u + 1, u} V.toSchPseudofunctor :=
  terminalHomIso _ _

/-- Postcomposition cancel for plain representability: if `φ : G → H` and
`ψ : F → H` are representable by algebraic spaces and `L ≫ φ ≅ ψ`, then `L`
is representable by algebraic spaces (Stacks / `isRepresentableByAlgebraicSpaces_of_postcomp`). -/
theorem isRepresentableWith_of_postcomp
    {F G H : SchPseudofunctor.{u}} (L : F ⟶ G) (φ : G ⟶ H) (ψ : F ⟶ H)
    (hOver : L ≫ φ ≅ ψ)
    (hφ : IsRepresentableWith (fun _ _ _ => True) φ)
    (hψ : IsRepresentableWith (fun _ _ _ => True) ψ) :
    IsRepresentableWith (fun _ _ _ => True) L := by
  have hLφ : IsRepresentableWith (fun _ _ _ => True) (L ≫ φ) :=
    isRepresentableWith_of_iso hOver.symm hψ
  refine ⟨hψ.1, hφ.1, fun T t => ?_⟩
  obtain ⟨S, -⟩ := hφ.2.2 T (t.vcomp φ)
  obtain ⟨R, -⟩ := hLφ.2.2 T (t.vcomp φ)
  exact ⟨(spaceRep_of_postcomp L φ t S R).some, trivial⟩

/-- SpaceRep form of diagonal base change (Stacks 02XE / DiagonalBaseChange).
One general lemma serving both: (1) of_comp chart factor `T ×_G F → T ×_H F`
(base change of `Δ_φ` for representable `φ`), and (2) `X ×_S V → X × V`
(base change of `Δ_S` for Deligne–Mumford `S`). CatFibered
`TwoFibreProductOver.DiagonalBaseChange` has no TauCeti/SpaceRep bridge. -/
theorem isRepresentableWith_unramified_diagonal_base_change :
    (∀ {F G H : SchPseudofunctor.{u}} (L : F ⟶ G) (φ : G ⟶ H),
      IsRepresentableWith (fun _ _ _ => True) L →
      IsRepresentableWith (fun _ _ _ => True) φ →
      IsRepresentableWith (HoldsViaSome @Unramified) (L ≫ φ) →
      IsRepresentableWith (HoldsViaSome @Unramified) L) ∧
    (∀ {X' S' V' : StackInGroupoids.{u}}
      (f' : StackInGroupoids.Hom X' S') (augS' : StackInGroupoids.Hom V' S'),
      IsDeligneMumford S' →
      IsRepresentableWith (fun _ _ _ => True) f' →
      IsRepresentableWith (HoldsViaSome @Smooth) augS' →
      IsRepresentableWith (HoldsViaSome @Unramified)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
          (TauCeti.Stack.terminal.lift.{u + 1, u} X'.toSchPseudofunctor)
          (TauCeti.Stack.terminal.lift.{u + 1, u} V'.toSchPseudofunctor)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' augS')
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' augS')
          (terminalHomIso _ _))) := by
  classical
  constructor
  · -- Part (1): cancellation for unramified representable morphisms.
    intro F G H L φ hL hφ hcomp
    refine ⟨hL.1, hL.2.1, fun T t => ?_⟩
    obtain ⟨RL, -⟩ := hL.2.2 T t
    obtain ⟨S, -⟩ := hφ.2.2 T (t.vcomp φ)
    obtain ⟨R, hR⟩ := hcomp.2.2 T (t.vcomp φ)
    obtain ⟨ψ, hψ_app⟩ := exists_spaceRep_postcomp_map L φ t S R
    have hψ : ψ ≫ S.toBase = R.toBase := by
      ext b x
      have : (S.equiv b).IsEquivalence := S.isEquivalence b
      change S.toBase.app b (ψ.app b x) = R.toBase.app b x
      rw [hψ_app, S.toBase_app]
      have he := (S.equiv b).asEquivalence.counitIso.app
        ((compFibreToBase L φ (t.vcomp φ) b).obj (R.objOf x))
      exact (hom_eq (yoneda.obj T) he.hom.snd).trans (R.toBase_app b x).symm
    let sec : ∀ {b : Scheme.{u}ᵒᵖ} (_y : b.unop ⟶ T),
        CategoricalPullback (φ.app ⟨b⟩).toFunctor ((t.vcomp φ).app ⟨b⟩).toFunctor :=
      fun {b} y =>
        ⟨(t.app ⟨b⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨y⟩⟩),
          (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨y⟩⟩), Iso.refl _⟩
    let σ : yoneda.obj T ⟶ S.space := yonedaEquiv.symm (S.pointOf (sec (𝟙 T)))
    have hσ_app : ∀ (b : Scheme.{u}ᵒᵖ) (y : b.unop ⟶ T),
        σ.app b y = S.pointOf (sec y) := by
      intro b y
      change S.space.map y.op (S.pointOf (sec (𝟙 T))) = S.pointOf (sec y)
      rw [← S.pointOf_restrict y.op (sec (𝟙 T))]
      apply S.pointOf_eq_iff.2
      let v : op T ⟶ b := y.op
      let xT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
        show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
      refine ⟨CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (t.naturality v.toLoc)).app xT).symm (Iso.refl _) ?_⟩
      change (φ.app ⟨b⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app xT) ≫ 𝟙 _ =
        ((φ.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj xT) ≫
          (H.map v.toLoc).toFunctor.map (𝟙 _) ≫
          ((t.vcomp φ).naturality v.toLoc).inv.toNatTrans.app xT) ≫
          ((t.vcomp φ).app ⟨b⟩).toFunctor.map (𝟙 _)
      have hcompInv : ((t.vcomp φ).naturality v.toLoc).inv.toNatTrans.app xT =
          (φ.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj xT) ≫
            (φ.app ⟨b⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app xT) :=
        Pseudofunctor.StrongTrans.comp_naturality_inv_app t φ v.toLoc xT
      have hφi : (φ.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj xT) ≫
          (φ.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj xT) = 𝟙 _ :=
        Cat.Hom.hom_inv_id_toNatTrans_app (φ.naturality v.toLoc) ((t.app ⟨op T⟩).toFunctor.obj xT)
      rw [hcompInv]
      erw [(H.map v.toLoc).toFunctor.map_id, ((t.vcomp φ).app ⟨b⟩).toFunctor.map_id,
        Category.comp_id, Category.comp_id, Category.id_comp, ← Category.assoc, hφi,
        Category.id_comp]
    have hσ : σ ≫ S.toBase = 𝟙 (yoneda.obj T) := by
      ext b y
      have : (S.equiv b).IsEquivalence := S.isEquivalence b
      change S.toBase.app b (σ.app b y) = y
      rw [hσ_app, S.toBase_app]
      have he := (S.equiv b).asEquivalence.counitIso.app (sec y)
      exact hom_eq (yoneda.obj T) he.hom.snd
    let toA : ∀ {b : Scheme.{u}ᵒᵖ},
        CategoricalPullback (L.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor →
        CategoricalPullback ((L.vcomp φ).app ⟨b⟩).toFunctor ((t.vcomp φ).app ⟨b⟩).toFunctor :=
      fun {b} c => ⟨c.fst, c.snd, (φ.app ⟨b⟩).toFunctor.mapIso c.iso⟩
    let p₁ : RL.space ⟶ R.space :=
      { app := fun b => TypeCat.ofHom (fun z : RL.space.obj b => R.pointOf (toA (RL.objOf z)))
        naturality := fun {b b'} v => by
          ext z
          change R.pointOf (toA (RL.objOf (RL.space.map v z))) =
            R.space.map v (R.pointOf (toA (RL.objOf z)))
          rw [← R.pointOf_restrict v (toA (RL.objOf z))]
          apply R.pointOf_eq_iff.2
          have hRL : Nonempty (RL.objOf (RL.space.map v z) ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} L t v).obj (RL.objOf z)) := by
            apply RL.pointOf_eq_iff.1
            rw [RL.pointOf_objOf, RL.pointOf_restrict, RL.pointOf_objOf]
          obtain ⟨eRL⟩ := hRL
          refine ⟨CategoricalPullback.mkIso
            { hom := eRL.hom.fst, inv := eRL.inv.fst
              hom_inv_id := congrArg CategoricalPullback.Hom.fst eRL.hom_inv_id
              inv_hom_id := congrArg CategoricalPullback.Hom.fst eRL.inv_hom_id }
            { hom := eRL.hom.snd, inv := eRL.inv.snd
              hom_inv_id := congrArg CategoricalPullback.Hom.snd eRL.hom_inv_id
              inv_hom_id := congrArg CategoricalPullback.Hom.snd eRL.inv_hom_id } ?_⟩
          have hL_hom := Pseudofunctor.StrongTrans.comp_naturality_hom_app L φ v.toLoc (RL.objOf z).fst
          have ht_inv := Pseudofunctor.StrongTrans.comp_naturality_inv_app t φ v.toLoc (RL.objOf z).snd
          have hnatφ : (φ.app ⟨b'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map (RL.objOf z).iso.hom) ≫
              (φ.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (RL.objOf z).snd) =
              (φ.naturality v.toLoc).hom.toNatTrans.app ((L.app ⟨b⟩).toFunctor.obj (RL.objOf z).fst) ≫
              (H.map v.toLoc).toFunctor.map ((φ.app ⟨b⟩).toFunctor.map (RL.objOf z).iso.hom) :=
            (φ.naturality v.toLoc).hom.toNatTrans.naturality (RL.objOf z).iso.hom
          have h1 : (φ.naturality v.toLoc).hom.toNatTrans.app ((L.app ⟨b⟩).toFunctor.obj (RL.objOf z).fst) ≫
              (H.map v.toLoc).toFunctor.map ((φ.app ⟨b⟩).toFunctor.map (RL.objOf z).iso.hom) ≫
              (φ.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (RL.objOf z).snd) =
              (φ.app ⟨b'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map (RL.objOf z).iso.hom) := by
            rw [← Category.assoc, ← hnatφ, Category.assoc,
              Cat.Hom.hom_inv_id_toNatTrans_app]
            erw [Category.comp_id]
          have hmapIso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (L.vcomp φ) (t.vcomp φ) v).obj
                (toA (RL.objOf z))).iso.hom =
              (φ.app ⟨b'⟩).toFunctor.map
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} L t v).obj (RL.objOf z)).iso.hom := by
            rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom,
              TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
            dsimp only [toA]
            erw [hL_hom, ht_inv]
            change ((φ.app ⟨b'⟩).toFunctor.map ((L.naturality v.toLoc).hom.toNatTrans.app (RL.objOf z).fst) ≫
                (φ.naturality v.toLoc).hom.toNatTrans.app ((L.app ⟨b⟩).toFunctor.obj (RL.objOf z).fst)) ≫
                (H.map v.toLoc).toFunctor.map ((φ.app ⟨b⟩).toFunctor.map (RL.objOf z).iso.hom) ≫
                (φ.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (RL.objOf z).snd) ≫
                (φ.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app (RL.objOf z).snd) = _
            have hmid : (φ.naturality v.toLoc).hom.toNatTrans.app ((L.app ⟨b⟩).toFunctor.obj (RL.objOf z).fst) ≫
                (H.map v.toLoc).toFunctor.map ((φ.app ⟨b⟩).toFunctor.map (RL.objOf z).iso.hom) ≫
                (φ.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (RL.objOf z).snd) ≫
                (φ.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app (RL.objOf z).snd) =
                (φ.app ⟨b'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map (RL.objOf z).iso.hom ≫
                  (t.naturality v.toLoc).inv.toNatTrans.app (RL.objOf z).snd) := by
              rw [CategoryTheory.Functor.map_comp, ← h1, Category.assoc, Category.assoc]
            rw [Category.assoc, hmid, ← CategoryTheory.Functor.map_comp]
            rfl
          change (φ.app ⟨b'⟩).toFunctor.map ((L.app ⟨b'⟩).toFunctor.map eRL.hom.fst) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (L.vcomp φ) (t.vcomp φ) v).obj
                (toA (RL.objOf z))).iso.hom =
              (φ.app ⟨b'⟩).toFunctor.map (RL.objOf (RL.space.map v z)).iso.hom ≫
                (φ.app ⟨b'⟩).toFunctor.map ((t.app ⟨b'⟩).toFunctor.map eRL.hom.snd)
          rw [hmapIso]
          erw [← (φ.app ⟨b'⟩).toFunctor.map_comp, ← (φ.app ⟨b'⟩).toFunctor.map_comp]
          exact congrArg (φ.app ⟨b'⟩).toFunctor.map eRL.hom.w }
    have hp₁_w : p₁ ≫ ψ = RL.toBase ≫ σ := by
      ext b z
      have : (R.equiv b).IsEquivalence := R.isEquivalence b
      change ψ.app b (R.pointOf (toA (RL.objOf z))) = σ.app b (RL.toBase.app b z)
      rw [hψ_app, hσ_app]
      apply S.pointOf_eq_iff.2
      have heR : R.objOf (R.pointOf (toA (RL.objOf z))) ≅ toA (RL.objOf z) :=
        (R.equiv b).asEquivalence.counitIso.app (toA (RL.objOf z))
      have hsnd_eq : (RL.objOf z).snd = (sec (RL.toBase.app b z)).snd :=
        ULift.ext (Discrete.ext rfl)
      refine ⟨(compFibreToBase L φ (t.vcomp φ) b).mapIso heR ≪≫
        CategoricalPullback.mkIso
          ((RL.objOf z).iso ≪≫ (t.app ⟨b⟩).toFunctor.mapIso (eqToIso hsnd_eq))
          (eqToIso hsnd_eq) ?_⟩
      change (φ.app ⟨b⟩).toFunctor.map
          ((RL.objOf z).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq)) ≫ 𝟙 _ =
        (φ.app ⟨b⟩).toFunctor.map (RL.objOf z).iso.hom ≫
          (φ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq))
      rw [Category.comp_id, Functor.map_comp]
    let liftMap : RL.space ⟶ pullback ψ σ := pullback.lift p₁ RL.toBase hp₁_w
    have hlift_iso : IsIso liftMap := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro b
      rw [isIso_iff_bijective]
      constructor
      · intro z₁ z₂ hz
        have h1 : R.pointOf (toA (RL.objOf z₁)) = R.pointOf (toA (RL.objOf z₂)) := by
          have hl₁ : (pullback.fst ψ σ).app b (liftMap.app b z₁) = R.pointOf (toA (RL.objOf z₁)) :=
            congrArg (fun m : RL.space ⟶ R.space => m.app b z₁) (pullback.lift_fst p₁ RL.toBase hp₁_w)
          have hl₂ : (pullback.fst ψ σ).app b (liftMap.app b z₂) = R.pointOf (toA (RL.objOf z₂)) :=
            congrArg (fun m : RL.space ⟶ R.space => m.app b z₂) (pullback.lift_fst p₁ RL.toBase hp₁_w)
          exact hl₁.symm.trans ((congrArg ((pullback.fst ψ σ).app b) hz).trans hl₂)
        obtain ⟨eA⟩ := R.pointOf_eq_iff.1 h1
        rw [← RL.pointOf_objOf z₁, ← RL.pointOf_objOf z₂]
        apply RL.pointOf_eq_iff.2
        have eG : (compFibreToBase L φ (t.vcomp φ) b).obj (toA (RL.objOf z₁)) ≅
            (compFibreToBase L φ (t.vcomp φ) b).obj (toA (RL.objOf z₂)) :=
          (compFibreToBase L φ (t.vcomp φ) b).mapIso eA
        let hsnd : (RL.objOf z₁).snd ≅ (RL.objOf z₂).snd :=
          { hom := eA.hom.snd, inv := eA.inv.snd
            hom_inv_id := congrArg CategoricalPullback.Hom.snd eA.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.snd eA.inv_hom_id }
        have eG' : (compFibreToBase L φ (t.vcomp φ) b).obj (toA (RL.objOf z₁)) ⟶
            (compFibreToBase L φ (t.vcomp φ) b).obj (toA (RL.objOf z₂)) :=
          { fst := (RL.objOf z₁).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map hsnd.hom ≫ (RL.objOf z₂).iso.inv
            snd := hsnd.hom
            w := by
              change (φ.app ⟨b⟩).toFunctor.map
                  ((RL.objOf z₁).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map hsnd.hom ≫ (RL.objOf z₂).iso.inv) ≫
                  (φ.app ⟨b⟩).toFunctor.map (RL.objOf z₂).iso.hom =
                (φ.app ⟨b⟩).toFunctor.map (RL.objOf z₁).iso.hom ≫
                  (φ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map hsnd.hom)
              rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
                Iso.inv_hom_id, Category.comp_id] }
        have hhom : eG.hom = eG' := (S.subsingleton_hom b _ _).elim _ _
        refine ⟨CategoricalPullback.mkIso
          { hom := eA.hom.fst, inv := eA.inv.fst
            hom_inv_id := congrArg CategoricalPullback.Hom.fst eA.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.fst eA.inv_hom_id }
          hsnd ?_⟩
        have hfst : (L.app ⟨b⟩).toFunctor.map eA.hom.fst =
            (RL.objOf z₁).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map hsnd.hom ≫ (RL.objOf z₂).iso.inv := by
          let m₁ : (⟨(L.app ⟨b⟩).toFunctor.obj (RL.objOf z₁).fst, (RL.objOf z₁).snd,
              (φ.app ⟨b⟩).toFunctor.mapIso (RL.objOf z₁).iso⟩ :
              CategoricalPullback (φ.app ⟨b⟩).toFunctor ((t.vcomp φ).app ⟨b⟩).toFunctor) ⟶
              ⟨(L.app ⟨b⟩).toFunctor.obj (RL.objOf z₂).fst, (RL.objOf z₂).snd,
                (φ.app ⟨b⟩).toFunctor.mapIso (RL.objOf z₂).iso⟩ :=
            { fst := (L.app ⟨b⟩).toFunctor.map eA.hom.fst, snd := hsnd.hom
              w := by
                have hw := eA.hom.w
                dsimp only [toA] at hw
                change (φ.app ⟨b⟩).toFunctor.map ((L.app ⟨b⟩).toFunctor.map eA.hom.fst) ≫
                    (φ.app ⟨b⟩).toFunctor.map (RL.objOf z₂).iso.hom =
                  (φ.app ⟨b⟩).toFunctor.map (RL.objOf z₁).iso.hom ≫
                    (φ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map hsnd.hom)
                exact hw }
          let m₂ : (⟨(L.app ⟨b⟩).toFunctor.obj (RL.objOf z₁).fst, (RL.objOf z₁).snd,
              (φ.app ⟨b⟩).toFunctor.mapIso (RL.objOf z₁).iso⟩ :
              CategoricalPullback (φ.app ⟨b⟩).toFunctor ((t.vcomp φ).app ⟨b⟩).toFunctor) ⟶
              ⟨(L.app ⟨b⟩).toFunctor.obj (RL.objOf z₂).fst, (RL.objOf z₂).snd,
                (φ.app ⟨b⟩).toFunctor.mapIso (RL.objOf z₂).iso⟩ :=
            { fst := (RL.objOf z₁).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map hsnd.hom ≫ (RL.objOf z₂).iso.inv
              snd := hsnd.hom
              w := by
                change (φ.app ⟨b⟩).toFunctor.map
                    ((RL.objOf z₁).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map hsnd.hom ≫ (RL.objOf z₂).iso.inv) ≫
                    (φ.app ⟨b⟩).toFunctor.map (RL.objOf z₂).iso.hom =
                  (φ.app ⟨b⟩).toFunctor.map (RL.objOf z₁).iso.hom ≫
                    (φ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map hsnd.hom)
                rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
                  Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] }
          exact congrArg CategoricalPullback.Hom.fst ((S.subsingleton_hom b _ _).elim m₁ m₂)
        change (L.app ⟨b⟩).toFunctor.map eA.hom.fst ≫ (RL.objOf z₂).iso.hom =
          (RL.objOf z₁).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map hsnd.hom
        rw [hfst, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · intro p
        have : (RL.equiv b).IsEquivalence := RL.isEquivalence b
        let x : R.space.obj b := (pullback.fst ψ σ).app b p
        let y : b.unop ⟶ T := (pullback.snd ψ σ).app b p
        have hxy : ψ.app b x = σ.app b y := by
          have := congrArg (fun m => m.app b p) (pullback.condition (f := ψ) (g := σ))
          exact this
        rw [hψ_app, hσ_app] at hxy
        obtain ⟨eS⟩ := S.pointOf_eq_iff.1 hxy
        let eFst : (L.app ⟨b⟩).toFunctor.obj (R.objOf x).fst ≅
            (t.app ⟨b⟩).toFunctor.obj ⟨⟨y⟩⟩ :=
          { hom := eS.hom.fst, inv := eS.inv.fst
            hom_inv_id := congrArg CategoricalPullback.Hom.fst eS.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.fst eS.inv_hom_id }
        let z : RL.space.obj b := RL.pointOf ⟨(R.objOf x).fst, ⟨⟨y⟩⟩, eFst⟩
        refine ⟨z, ?_⟩
        have hz_iso : RL.objOf z ≅ ⟨(R.objOf x).fst, ⟨⟨y⟩⟩, eFst⟩ :=
          (RL.equiv b).asEquivalence.counitIso.app _
        have h1 : (pullback.fst ψ σ).app b (liftMap.app b z) = x := by
          have hl : (pullback.fst ψ σ).app b (liftMap.app b z) = p₁.app b z :=
            congrArg (fun m => m.app b z) (pullback.lift_fst p₁ RL.toBase hp₁_w)
          rw [hl, ← R.pointOf_objOf x]
          change R.pointOf (toA (RL.objOf z)) = R.pointOf (R.objOf x)
          apply R.pointOf_eq_iff.2
          refine ⟨CategoricalPullback.mkIso
            { hom := hz_iso.hom.fst, inv := hz_iso.inv.fst
              hom_inv_id := congrArg CategoricalPullback.Hom.fst hz_iso.hom_inv_id
              inv_hom_id := congrArg CategoricalPullback.Hom.fst hz_iso.inv_hom_id }
            { hom := hz_iso.hom.snd ≫ eS.inv.snd, inv := eS.hom.snd ≫ hz_iso.inv.snd
              hom_inv_id := by
                erw [Category.assoc, ← Category.assoc eS.inv.snd,
                  show eS.inv.snd ≫ eS.hom.snd = 𝟙 _ from
                    congrArg CategoricalPullback.Hom.snd eS.inv_hom_id,
                  Category.id_comp]
                exact congrArg CategoricalPullback.Hom.snd hz_iso.hom_inv_id
              inv_hom_id := by
                erw [Category.assoc, ← Category.assoc hz_iso.inv.snd,
                  show hz_iso.inv.snd ≫ hz_iso.hom.snd = 𝟙 _ from
                    congrArg CategoricalPullback.Hom.snd hz_iso.inv_hom_id,
                  Category.id_comp]
                exact congrArg CategoricalPullback.Hom.snd eS.hom_inv_id } ?_⟩
          change (φ.app ⟨b⟩).toFunctor.map ((L.app ⟨b⟩).toFunctor.map hz_iso.hom.fst) ≫
              (R.objOf x).iso.hom =
            (φ.app ⟨b⟩).toFunctor.map (RL.objOf z).iso.hom ≫
              (φ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (hz_iso.hom.snd ≫ eS.inv.snd))
          have hwz : (φ.app ⟨b⟩).toFunctor.map ((L.app ⟨b⟩).toFunctor.map hz_iso.hom.fst) ≫
              (φ.app ⟨b⟩).toFunctor.map eFst.hom =
              (φ.app ⟨b⟩).toFunctor.map (RL.objOf z).iso.hom ≫
                (φ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map hz_iso.hom.snd) := by
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg (φ.app ⟨b⟩).toFunctor.map hz_iso.hom.w
          have hws : (φ.app ⟨b⟩).toFunctor.map eS.inv.fst ≫ (R.objOf x).iso.hom =
              𝟙 _ ≫ (φ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map eS.inv.snd) := eS.inv.w
          rw [Category.id_comp] at hws
          have hws' : (R.objOf x).iso.hom = (φ.app ⟨b⟩).toFunctor.map eFst.hom ≫
              (φ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map eS.inv.snd) := by
            rw [← hws]
            erw [← Category.assoc, ← (φ.app ⟨b⟩).toFunctor.map_comp,
              show eFst.hom ≫ eS.inv.fst = 𝟙 _ from eFst.hom_inv_id,
              (φ.app ⟨b⟩).toFunctor.map_id, Category.id_comp]
          rw [hws']
          erw [← Category.assoc, hwz, Category.assoc,
            (t.app ⟨b⟩).toFunctor.map_comp, (φ.app ⟨b⟩).toFunctor.map_comp]
          rfl
        have h2 : (pullback.snd ψ σ).app b (liftMap.app b z) = y := by
          have hl : (pullback.snd ψ σ).app b (liftMap.app b z) = RL.toBase.app b z :=
            congrArg (fun m => m.app b z) (pullback.lift_snd p₁ RL.toBase hp₁_w)
          rw [hl, RL.toBase_app]
          exact hom_eq (yoneda.obj T) hz_iso.hom.snd
        apply yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply yonedaEquiv.injective
          simpa [yonedaEquiv] using h1
        · apply yonedaEquiv.injective
          simpa [yonedaEquiv] using h2
    have : IsIso liftMap := hlift_iso
    let eP : RL.space ≅ pullback ψ σ := asIso liftMap
    have heP : eP.hom ≫ pullback.snd ψ σ = RL.toBase := pullback.lift_snd _ _ _
    -- Section cancellation for `Unramified` (same geometry as `holdsViaSome_etale_of_section_pullback`).
    obtain ⟨πU, hπU⟩ := hR
    obtain ⟨V₀, aV, haV⟩ := S.isAlgebraicSpace.exists_etaleAtlas
    let πV : EtalePresentation S.space := ⟨V₀, aV, haV⟩
    let eU : πU.U ⟶ T := yoneda.preimage (πU.a ≫ R.toBase)
    let eV : πV.U ⟶ T := yoneda.preimage (πV.a ≫ S.toBase)
    have : TauCeti.AlgebraicGeometry.Unramified eU := hπU
    have heU : yoneda.map eU = πU.a ≫ R.toBase := yoneda.map_preimage _
    have heV : yoneda.map eV = πV.a ≫ S.toBase := yoneda.map_preimage _
    have hrV := πV.isEtaleAtlas.relativelyRepresentable
    let E : Scheme.{u} := hrV.pullback σ
    let pE_V : E ⟶ πV.U := hrV.fst' σ
    let pE_T : E ⟶ T := hrV.snd σ
    have : Etale pE_T := πV.isEtaleAtlas.etale_snd σ
    have hpE_comp : pE_V ≫ eV = pE_T := yoneda.map_injective (by
      rw [Functor.map_comp, heV, ← Category.assoc, (hrV.isPullback' σ).w, Category.assoc, hσ,
        Category.comp_id])
    have : TauCeti.AlgebraicGeometry.Unramified (pE_V ≫ eV) := hpE_comp.symm ▸ inferInstance
    have : TauCeti.AlgebraicGeometry.Unramified pE_V := TauCeti.AlgebraicGeometry.Unramified.of_comp pE_V eV
    let M : Scheme.{u} := hrV.pullback (πU.a ≫ ψ)
    let pM_V : M ⟶ πV.U := hrV.fst' (πU.a ≫ ψ)
    let pM_U : M ⟶ πU.U := hrV.snd (πU.a ≫ ψ)
    have : Etale pM_U := πV.isEtaleAtlas.etale_snd (πU.a ≫ ψ)
    have : Surjective pM_U := πV.isEtaleAtlas.surjective_snd (πU.a ≫ ψ)
    have hrU := S.isAlgebraicSpace.representableDiagonal.relativelyRepresentable (πU.a ≫ ψ)
    let S_W : Scheme.{u} := hrU.pullback σ
    let pW_U : S_W ⟶ πU.U := hrU.fst' σ
    let pW_T : S_W ⟶ T := hrU.snd σ
    have hrU_w : yoneda.map pW_U ≫ πU.a ≫ ψ = yoneda.map pW_T ≫ σ := (hrU.isPullback' σ).w
    have hpW_comp : pW_U ≫ eU = pW_T := yoneda.map_injective (by
      rw [Functor.map_comp, heU, ← hψ, ← Category.assoc πU.a ψ S.toBase,
        ← Category.assoc (yoneda.map pW_U), hrU_w, Category.assoc, hσ, Category.comp_id])
    let aW : yoneda.obj S_W ⟶ pullback ψ σ :=
      pullback.lift (yoneda.map pW_U ≫ πU.a) (yoneda.map pW_T)
        (by rw [Category.assoc, hrU_w])
    have hsqW : IsPullback (yoneda.map pW_U) aW πU.a (pullback.fst ψ σ) := by
      have hout : IsPullback (yoneda.map pW_U) (aW ≫ pullback.snd ψ σ) (πU.a ≫ ψ) σ := by
        rw [show aW ≫ pullback.snd ψ σ = yoneda.map pW_T from pullback.lift_snd _ _ _]
        exact hrU.isPullback' σ
      exact IsPullback.of_bot hout (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback ψ σ)
    have haW : EtaleAtlas aW := by
      have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
      have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange @Surjective.{u}
      exact ⟨(MorphismProperty.presheaf @Etale.{u}).of_isPullback hsqW πU.isEtaleAtlas.etale,
        (MorphismProperty.presheaf @Surjective.{u}).of_isPullback hsqW πU.isEtaleAtlas.surjective⟩
    let N : Scheme.{u} := pullback pW_U pM_U
    have : Etale (pullback.fst pW_U pM_U) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback pW_U pM_U).flip inferInstance
    have : Surjective (pullback.fst pW_U pM_U) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback pW_U pM_U).flip inferInstance
    let aN : yoneda.obj N ⟶ RL.space := yoneda.map (pullback.fst pW_U pM_U) ≫ aW ≫ eP.inv
    have haN : EtaleAtlas aN := by
      have := (haW.yoneda_map_comp (pullback.fst pW_U pM_U)).comp_iso eP.symm
      simpa [aN, Category.assoc] using this
    let l : N ⟶ E := hrV.lift' (pullback.snd pW_U pM_U ≫ pM_V)
      (pullback.fst pW_U pM_U ≫ pW_T) (by
        rw [Functor.map_comp, Category.assoc, (hrV.isPullback' (πU.a ≫ ψ)).w,
          ← Category.assoc, ← Functor.map_comp, ← pullback.condition, Functor.map_comp,
          Category.assoc, hrU_w, ← Category.assoc, ← Functor.map_comp])
    have hl : IsPullback l (pullback.snd pW_U pM_U) pE_V pM_V := by
      refine ⟨⟨hrV.lift'_fst _ _ _⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
      · intro c
        let cW : c.pt ⟶ S_W := hrU.lift' (c.snd ≫ pM_U) (c.fst ≫ pE_T) (by
          rw [Functor.map_comp, Category.assoc, ← (hrV.isPullback' (πU.a ≫ ψ)).w,
            ← Category.assoc, ← Functor.map_comp, ← c.condition, Functor.map_comp,
            Category.assoc, (hrV.isPullback' σ).w, ← Category.assoc, ← Functor.map_comp])
        exact pullback.lift cW c.snd (hrU.lift'_fst _ _ _)
      · intro c
        apply hrV.hom_ext'
        · rw [Category.assoc, hrV.lift'_fst, pullback.lift_snd_assoc, c.condition.symm]
        · rw [Category.assoc, hrV.lift'_snd, pullback.lift_fst_assoc, hrU.lift'_snd]
      · intro c
        exact pullback.lift_snd _ _ _
      · intro c k hk₁ hk₂
        apply pullback.hom_ext
        · apply hrU.hom_ext'
          · rw [pullback.lift_fst, hrU.lift'_fst, Category.assoc, pullback.condition,
              ← Category.assoc, hk₂]
          · rw [pullback.lift_fst, hrU.lift'_snd]
            have h1 := congrArg (· ≫ pE_T) hk₁
            have hlT : l ≫ pE_T = pullback.fst pW_U pM_U ≫ pW_T := hrV.lift'_snd _ _ _
            simpa only [Category.assoc, hlT] using h1
        · rw [pullback.lift_snd]
          exact hk₂
    have : TauCeti.AlgebraicGeometry.Unramified (pullback.snd pW_U pM_U) :=
      MorphismProperty.of_isPullback hl inferInstance
    have hcomp_eq : yoneda.preimage (aN ≫ RL.toBase) =
        pullback.snd pW_U pM_U ≫ pM_U ≫ eU := yoneda.map_injective (by
      rw [yoneda.map_preimage]
      calc aN ≫ RL.toBase
          = yoneda.map (pullback.fst pW_U pM_U) ≫ aW ≫ (eP.inv ≫ RL.toBase) := by
              simp [aN, Category.assoc]
        _ = yoneda.map (pullback.fst pW_U pM_U) ≫ aW ≫ pullback.snd ψ σ := by
              rw [← heP, Iso.inv_hom_id_assoc]
        _ = yoneda.map (pullback.fst pW_U pM_U) ≫ yoneda.map pW_T := by
              simp [aW]
        _ = yoneda.map (pullback.fst pW_U pM_U ≫ pW_U ≫ eU) := by
              rw [hpW_comp, Functor.map_comp]
        _ = yoneda.map (pullback.snd pW_U pM_U ≫ pM_U ≫ eU) := by
              rw [← Category.assoc, pullback.condition, Category.assoc])
    exact ⟨RL, ⟨⟨N, aN, haN⟩, by
      show TauCeti.AlgebraicGeometry.Unramified (yoneda.preimage (aN ≫ RL.toBase))
      rw [hcomp_eq]
      infer_instance⟩⟩
  · -- Part (2): product comparison `X' ×_{S'} V' ⟶ X' × V'` is representable unramified.
    intro X' S' V' f' augS' hS' _hf' _haugS'
    let tX_term := TauCeti.Stack.terminal.lift.{u + 1, u} X'.toSchPseudofunctor
    let tV_term := TauCeti.Stack.terminal.lift.{u + 1, u} V'.toSchPseudofunctor
    let fstSV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' augS'
    let sndSV := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' augS'
    let φ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} tX_term tV_term fstSV sndSV
      (terminalHomIso _ _)
    refine ⟨?_, ?_, fun T t => ?_⟩
    · intro B
      refine ⟨fun {x y} k => ?_⟩
      exact (CategoricalPullback.isIso_iff _ _ k).mpr
        ⟨(X'.isGroupoid B).all_isIso k.fst, (V'.isGroupoid B).all_isIso k.snd⟩
    · intro B
      refine ⟨fun {x y} k => ?_⟩
      exact (CategoricalPullback.isIso_iff _ _ k).mpr
        ⟨(X'.isGroupoid B).all_isIso k.fst, (V'.isGroupoid B).all_isIso k.snd⟩
    · let a : (schemeStack T).toSchPseudofunctor ⟶ S'.toSchPseudofunctor :=
        t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} tX_term tV_term ≫ f'
      let b : (schemeStack T).toSchPseudofunctor ⟶ S'.toSchPseudofunctor :=
        t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} tX_term tV_term ≫ augS'
      obtain ⟨R, -⟩ := (hS'.isAlgebraicStack.diagonal T a).2.2 T b
      obtain ⟨π, hfu, hft⟩ := unramified_diagonal_of_dm S' hS' T a b R
      have hR_unr : HoldsViaSome @TauCeti.AlgebraicGeometry.Unramified R.isomToBase :=
        (holdsViaSome_iff_exists R.isomToBase).mpr
          ⟨π, { toLocallyOfFiniteType := hft, toFormallyUnramified := hfu }⟩
      let mkT : ∀ {B : Scheme.{u}ᵒᵖ}, (B.unop ⟶ T) → (schemeStack T).toSchPseudofunctor.obj ⟨B⟩ :=
        fun u => show ULift.{u + 1} (Discrete (_ ⟶ T)) from ⟨⟨u⟩⟩
      let hhom_T : ∀ {B : Scheme.{u}ᵒᵖ} {u₁ u₂ : (schemeStack T).toSchPseudofunctor.obj ⟨B⟩},
          Subsingleton (u₁ ⟶ u₂) := fun {_} {_} {_} =>
        ⟨fun _ _ => Discrete.hom_eq⟩
      have hfst_R : ∀ {B : Scheme.{u}ᵒᵖ} (z : R.isomSpace.obj B),
          (R.objOf ((equalizer.ι R.toSource R.toBase).app B z)).fst = mkT (R.isomToBase.app B z) :=
        fun {B} z => ULift.ext (Discrete.ext
          (congrArg (fun m : R.isomSpace ⟶ yoneda.obj T => m.app B z)
            (equalizer.condition R.toSource R.toBase)))
      have hsnd_R : ∀ {B : Scheme.{u}ᵒᵖ} (z : R.isomSpace.obj B),
          (R.objOf ((equalizer.ι R.toSource R.toBase).app B z)).snd = mkT (R.isomToBase.app B z) :=
        fun _ => ULift.ext (Discrete.ext rfl)
      let isomOf : ∀ {B : Scheme.{u}ᵒᵖ} (z : R.isomSpace.obj B),
          (a.app ⟨B⟩).toFunctor.obj (mkT (R.isomToBase.app B z)) ≅
            (b.app ⟨B⟩).toFunctor.obj (mkT (R.isomToBase.app B z)) :=
        fun z => (a.app _).toFunctor.mapIso (eqToIso (hfst_R z).symm) ≪≫
          (R.objOf ((equalizer.ι R.toSource R.toBase).app _ z)).iso ≪≫
          (b.app _).toFunctor.mapIso (eqToIso (hsnd_R z))
      let toFibre : ∀ {B : Scheme.{u}ᵒᵖ}, R.isomSpace.obj B →
          CategoricalPullback (φ.app ⟨B⟩).toFunctor (t.app ⟨B⟩).toFunctor :=
        fun {B} z =>
          ⟨⟨((t.app ⟨B⟩).toFunctor.obj (mkT (R.isomToBase.app B z))).fst,
            ((t.app ⟨B⟩).toFunctor.obj (mkT (R.isomToBase.app B z))).snd,
            isomOf z⟩,
            mkT (R.isomToBase.app B z),
            CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (Subsingleton.elim _ _)⟩
      have hthin : ∀ (B : Scheme.{u}ᵒᵖ)
          (c d : CategoricalPullback (φ.app ⟨B⟩).toFunctor (t.app ⟨B⟩).toFunctor),
          Subsingleton (c ⟶ d) := by
        intro B c d
        refine ⟨fun k₁ k₂ => ?_⟩
        have hs : k₁.snd = k₂.snd := hhom_T.elim _ _
        have hdi_fst : d.iso.hom.fst ≫ d.iso.inv.fst = 𝟙 _ :=
          congrArg CategoricalPullback.Hom.fst d.iso.hom_inv_id
        have hdi_snd : d.iso.hom.snd ≫ d.iso.inv.snd = 𝟙 _ :=
          congrArg CategoricalPullback.Hom.snd d.iso.hom_inv_id
        have hf1 : k₁.fst.fst = c.iso.hom.fst ≫ ((t.app ⟨B⟩).toFunctor.map k₁.snd).fst ≫
            d.iso.inv.fst := by
          have hw := congrArg (· ≫ d.iso.inv.fst) (congrArg CategoricalPullback.Hom.fst k₁.w)
          erw [Category.assoc, hdi_fst, Category.comp_id, Category.assoc] at hw
          exact hw
        have hf2 : k₂.fst.fst = c.iso.hom.fst ≫ ((t.app ⟨B⟩).toFunctor.map k₂.snd).fst ≫
            d.iso.inv.fst := by
          have hw := congrArg (· ≫ d.iso.inv.fst) (congrArg CategoricalPullback.Hom.fst k₂.w)
          erw [Category.assoc, hdi_fst, Category.comp_id, Category.assoc] at hw
          exact hw
        have hs1 : k₁.fst.snd = c.iso.hom.snd ≫ ((t.app ⟨B⟩).toFunctor.map k₁.snd).snd ≫
            d.iso.inv.snd := by
          have hw := congrArg (· ≫ d.iso.inv.snd) (congrArg CategoricalPullback.Hom.snd k₁.w)
          erw [Category.assoc, hdi_snd, Category.comp_id, Category.assoc] at hw
          exact hw
        have hs2 : k₂.fst.snd = c.iso.hom.snd ≫ ((t.app ⟨B⟩).toFunctor.map k₂.snd).snd ≫
            d.iso.inv.snd := by
          have hw := congrArg (· ≫ d.iso.inv.snd) (congrArg CategoricalPullback.Hom.snd k₂.w)
          erw [Category.assoc, hdi_snd, Category.comp_id, Category.assoc] at hw
          exact hw
        rw [hs] at hf1 hs1
        exact CategoricalPullback.Hom.ext
          (CategoricalPullback.Hom.ext (hf1.trans hf2.symm) (hs1.trans hs2.symm)) hs
      have hiso_R : ∀ {B : Scheme.{u}ᵒᵖ} (z : R.isomSpace.obj B),
          R.objOf ((equalizer.ι R.toSource R.toBase).app B z) ≅
            ⟨mkT (R.isomToBase.app B z), mkT (R.isomToBase.app B z), isomOf z⟩ := by
        intro B z
        refine CategoricalPullback.mkIso (eqToIso (hfst_R z)) (eqToIso (hsnd_R z)) ?_
        dsimp only [isomOf]
        simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, ← Category.assoc,
          ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl]
        rw [(a.app ⟨B⟩).toFunctor.map_id, Category.id_comp]
      have hι_inj : ∀ {B : Scheme.{u}ᵒᵖ} {z₁ z₂ : R.isomSpace.obj B},
          (equalizer.ι R.toSource R.toBase).app B z₁ =
            (equalizer.ι R.toSource R.toBase).app B z₂ → z₁ = z₂ := by
        intro B z₁ z₂ h
        apply yonedaEquiv.symm.injective
        apply equalizer.hom_ext
        apply yonedaEquiv.injective
        change (equalizer.ι R.toSource R.toBase).app B (R.isomSpace.map (𝟙 B) z₁) =
          (equalizer.ι R.toSource R.toBase).app B (R.isomSpace.map (𝟙 B) z₂)
        rw [R.isomSpace.map_id]
        exact h
      let R' : SpaceRep φ t :=
        { space := R.isomSpace
          isAlgebraicSpace := relativeDiagonalTest_isomSpace_algebraic R
          equiv := fun B =>
            { obj := fun x => toFibre x.down.as
              map := fun m => eqToHom (congrArg toFibre (hom_eq R.isomSpace m))
              map_id := fun _ => (hthin B _ _).elim _ _
              map_comp := fun _ _ => (hthin B _ _).elim _ _ }
          isEquivalence := fun B =>
            { faithful := ⟨fun _ => Discrete.hom_eq⟩
              full := ⟨fun {x y} k => by
                let z₁ := x.down.as
                let z₂ := y.down.as
                have hu : R.isomToBase.app B z₁ = R.isomToBase.app B z₂ :=
                  hom_eq (yoneda.obj T) k.snd
                have hksnd : k.snd = eqToHom (congrArg mkT hu) := hhom_T.elim _ _
                have hkfst : k.fst.fst = ((t.app ⟨B⟩).toFunctor.map k.snd).fst := by
                  have hw : k.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ ((t.app ⟨B⟩).toFunctor.map k.snd).fst :=
                    congrArg CategoricalPullback.Hom.fst k.w
                  simpa only [Category.comp_id, Category.id_comp] using hw
                have hksnd' : k.fst.snd = ((t.app ⟨B⟩).toFunctor.map k.snd).snd := by
                  have hw : k.fst.snd ≫ 𝟙 _ = 𝟙 _ ≫ ((t.app ⟨B⟩).toFunctor.map k.snd).snd :=
                    congrArg CategoricalPullback.Hom.snd k.w
                  simpa only [Category.comp_id, Category.id_comp] using hw
                have hx_eq : (equalizer.ι R.toSource R.toBase).app B z₁ =
                    (equalizer.ι R.toSource R.toBase).app B z₂ := by
                  rw [← R.pointOf_objOf ((equalizer.ι R.toSource R.toBase).app B z₁),
                    ← R.pointOf_objOf ((equalizer.ι R.toSource R.toBase).app B z₂)]
                  apply R.pointOf_eq_iff.2
                  let eMid : (⟨mkT (R.isomToBase.app B z₁), mkT (R.isomToBase.app B z₁), isomOf z₁⟩ :
                      CategoricalPullback (a.app ⟨B⟩).toFunctor (b.app ⟨B⟩).toFunctor) ≅
                      ⟨mkT (R.isomToBase.app B z₂), mkT (R.isomToBase.app B z₂), isomOf z₂⟩ :=
                    CategoricalPullback.mkIso
                      (eqToIso (congrArg mkT hu)) (eqToIso (congrArg mkT hu)) (by
                        have hkw : (f'.app ⟨B⟩).toFunctor.map k.fst.fst ≫ (isomOf z₂).hom =
                            (isomOf z₁).hom ≫ (augS'.app ⟨B⟩).toFunctor.map k.fst.snd := k.fst.w
                        rw [hkfst, hksnd', hksnd] at hkw
                        exact hkw)
                  exact ⟨hiso_R z₁ ≪≫ eMid ≪≫ (hiso_R z₂).symm⟩
                have hz_eq : z₁ = z₂ := hι_inj hx_eq
                exact ⟨eqToHom (ULift.ext (Discrete.ext hz_eq)), (hthin B _ _).elim _ _⟩⟩
              essSurj := ⟨fun c => by
                have : (R.equiv B).IsEquivalence := R.isEquivalence B
                let u : B.unop ⟶ T := c.snd.down.as
                have hc_snd : c.snd = mkT u := ULift.ext (Discrete.ext rfl)
                let eFst : c.fst.fst ≅ ((t.app ⟨B⟩).toFunctor.obj (mkT u)).fst :=
                  { hom := c.iso.hom.fst, inv := c.iso.inv.fst
                    hom_inv_id := congrArg CategoricalPullback.Hom.fst c.iso.hom_inv_id
                    inv_hom_id := congrArg CategoricalPullback.Hom.fst c.iso.inv_hom_id }
                let eSnd : c.fst.snd ≅ ((t.app ⟨B⟩).toFunctor.obj (mkT u)).snd :=
                  { hom := c.iso.hom.snd, inv := c.iso.inv.snd
                    hom_inv_id := congrArg CategoricalPullback.Hom.snd c.iso.hom_inv_id
                    inv_hom_id := congrArg CategoricalPullback.Hom.snd c.iso.inv_hom_id }
                let β : (a.app ⟨B⟩).toFunctor.obj (mkT u) ≅
                    (b.app ⟨B⟩).toFunctor.obj (mkT u) :=
                  ((f'.app ⟨B⟩).toFunctor.mapIso eFst).symm ≪≫ c.fst.iso ≪≫
                    (augS'.app ⟨B⟩).toFunctor.mapIso eSnd
                let x : R.space.obj B := R.pointOf ⟨mkT u, mkT u, β⟩
                have hx_iso : R.objOf x ≅ ⟨mkT u, mkT u, β⟩ :=
                  (R.equiv B).asEquivalence.counitIso.app _
                have hx_eq : R.toSource.app B x = R.toBase.app B x := by
                  rw [R.toSource_app, R.toBase_app]
                  exact (hom_eq (yoneda.obj T) hx_iso.hom.fst).trans
                    (hom_eq (yoneda.obj T) hx_iso.hom.snd).symm
                let yx : yoneda.obj B.unop ⟶ R.space := yonedaEquiv.symm x
                have hyx : yx ≫ R.toSource = yx ≫ R.toBase := by
                  apply yonedaEquiv.injective
                  simpa [yx, yonedaEquiv] using hx_eq
                let z : R.isomSpace.obj B := yonedaEquiv (equalizer.lift yx hyx)
                have hz : (equalizer.ι R.toSource R.toBase).app B z = x := by
                  change yonedaEquiv (equalizer.lift yx hyx ≫ equalizer.ι R.toSource R.toBase) = x
                  rw [equalizer.lift_ι]
                  exact yonedaEquiv.apply_symm_apply x
                have he : (⟨mkT (R.isomToBase.app B z), mkT (R.isomToBase.app B z), isomOf z⟩ :
                    CategoricalPullback (a.app ⟨B⟩).toFunctor (b.app ⟨B⟩).toFunctor) ≅
                    ⟨mkT u, mkT u, β⟩ :=
                  (hiso_R z).symm ≪≫ eqToIso (congrArg R.objOf hz) ≪≫ hx_iso
                have hu : R.isomToBase.app B z = u := hom_eq (yoneda.obj T) he.hom.fst
                let etFst : ((t.app ⟨B⟩).toFunctor.obj (mkT (R.isomToBase.app B z))).fst ≅
                    c.fst.fst :=
                  { hom := ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu))).fst ≫ eFst.inv
                    inv := eFst.hom ≫ ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).fst
                    hom_inv_id := by
                      erw [Category.assoc, ← Category.assoc eFst.inv, eFst.inv_hom_id,
                        Category.id_comp]
                      change ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu)) ≫
                        (t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).fst = _
                      rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                        (t.app ⟨B⟩).toFunctor.map_id]; rfl
                    inv_hom_id := by
                      rw [Category.assoc]
                      have h1 : ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).fst ≫
                          ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu))).fst = 𝟙 _ := by
                        change ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm)) ≫
                          (t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu))).fst = _
                        rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                          (t.app ⟨B⟩).toFunctor.map_id]; rfl
                      erw [← Category.assoc _ _ eFst.inv, h1, Category.id_comp, eFst.hom_inv_id] }
                let etSnd : ((t.app ⟨B⟩).toFunctor.obj (mkT (R.isomToBase.app B z))).snd ≅
                    c.fst.snd :=
                  { hom := ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu))).snd ≫ eSnd.inv
                    inv := eSnd.hom ≫ ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).snd
                    hom_inv_id := by
                      erw [Category.assoc, ← Category.assoc eSnd.inv, eSnd.inv_hom_id,
                        Category.id_comp]
                      change ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu)) ≫
                        (t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).snd = _
                      rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                        (t.app ⟨B⟩).toFunctor.map_id]; rfl
                    inv_hom_id := by
                      rw [Category.assoc]
                      have h1 : ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).snd ≫
                          ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu))).snd = 𝟙 _ := by
                        change ((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm)) ≫
                          (t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu))).snd = _
                        rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                          (t.app ⟨B⟩).toFunctor.map_id]; rfl
                      erw [← Category.assoc _ _ eSnd.inv, h1, Category.id_comp, eSnd.hom_inv_id] }
                refine ⟨⟨⟨z⟩⟩, ⟨CategoricalPullback.mkIso
                  (CategoricalPullback.mkIso etFst etSnd ?_)
                  (eqToIso ((congrArg mkT hu).trans hc_snd.symm)) ?_⟩⟩
                · have hew := he.hom.w
                  have hf_he : he.hom.fst = eqToHom (congrArg mkT hu) := hhom_T.elim _ _
                  have hs_he : he.hom.snd = eqToHom (congrArg mkT hu) := hhom_T.elim _ _
                  rw [hf_he, hs_he] at hew
                  change (f'.app ⟨B⟩).toFunctor.map
                      (((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu))).fst ≫ eFst.inv) ≫
                      c.fst.iso.hom =
                    (isomOf z).hom ≫ (augS'.app ⟨B⟩).toFunctor.map
                      (((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu))).snd ≫ eSnd.inv)
                  erw [(f'.app ⟨B⟩).toFunctor.map_comp, (augS'.app ⟨B⟩).toFunctor.map_comp,
                    Category.assoc]
                  have hβ : (f'.app ⟨B⟩).toFunctor.map eFst.inv ≫ c.fst.iso.hom =
                      β.hom ≫ (augS'.app ⟨B⟩).toFunctor.map eSnd.inv := by
                    dsimp only [β]
                    erw [Category.assoc, Category.assoc,
                      ← (augS'.app ⟨B⟩).toFunctor.map_comp,
                      eSnd.hom_inv_id, (augS'.app ⟨B⟩).toFunctor.map_id, Category.comp_id]
                    rfl
                  exact (congrArg _ hβ).trans <|
                    (Category.assoc _ β.hom _).symm.trans <|
                      (congrArg (· ≫ (augS'.app ⟨B⟩).toFunctor.map eSnd.inv) hew).trans <|
                        Category.assoc _ _ _
                · apply CategoricalPullback.Hom.ext
                  · change (((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu))).fst ≫
                        eFst.inv) ≫ eFst.hom =
                      𝟙 _ ≫ ((t.app ⟨B⟩).toFunctor.map
                        (eqToHom ((congrArg mkT hu).trans hc_snd.symm))).fst
                    rw [Category.assoc, eFst.inv_hom_id, Category.comp_id, Category.id_comp]
                    rfl
                  · change (((t.app ⟨B⟩).toFunctor.map (eqToHom (congrArg mkT hu))).snd ≫
                        eSnd.inv) ≫ eSnd.hom =
                      𝟙 _ ≫ ((t.app ⟨B⟩).toFunctor.map
                        (eqToHom ((congrArg mkT hu).trans hc_snd.symm))).snd
                    rw [Category.assoc, eSnd.inv_hom_id, Category.comp_id, Category.id_comp]
                    rfl⟩ }
          naturality := fun {B B'} v => NatIso.ofComponents (fun x => by
            let z := x.down.as
            let z' := R.isomSpace.map v z
            let x₀ := (equalizer.ι R.toSource R.toBase).app B z
            let x₀' := (equalizer.ι R.toSource R.toBase).app B' z'
            have hu : R.isomToBase.app B' z' = v.unop ≫ R.isomToBase.app B z :=
              R.isomToBase.naturality_apply v z
            have hx' : x₀' = R.space.map v x₀ :=
              (equalizer.ι R.toSource R.toBase).naturality_apply v z
            have eR : (⟨mkT (R.isomToBase.app B' z'), mkT (R.isomToBase.app B' z'), isomOf z'⟩ :
                CategoricalPullback (a.app ⟨B'⟩).toFunctor (b.app ⟨B'⟩).toFunctor) ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj
                  ⟨mkT (R.isomToBase.app B z), mkT (R.isomToBase.app B z), isomOf z⟩ :=
              (hiso_R z').symm ≪≫ eqToIso (congrArg R.objOf hx') ≪≫
                (R.naturality v).app ⟨⟨x₀⟩⟩ ≪≫
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).mapIso (hiso_R z)
            let uB := mkT (R.isomToBase.app B z)
            let uB' := mkT (v.unop ≫ R.isomToBase.app B z)
            let htNat := (Cat.Hom.toNatIso (t.naturality v.toLoc)).app uB
            let eX : ((t.app ⟨B'⟩).toFunctor.obj (mkT (R.isomToBase.app B' z'))).fst ≅
                (X'.toSchPseudofunctor.map v.toLoc).toFunctor.obj
                  ((t.app ⟨B⟩).toFunctor.obj uB).fst :=
              { hom := ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu))).fst ≫
                  htNat.hom.fst
                inv := htNat.inv.fst ≫
                  ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).fst
                hom_inv_id := by
                  erw [Category.assoc, ← Category.assoc htNat.hom.fst,
                    show htNat.hom.fst ≫ htNat.inv.fst = 𝟙 _ from
                      congrArg CategoricalPullback.Hom.fst htNat.hom_inv_id,
                    Category.id_comp]
                  change ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu)) ≫
                    (t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).fst = _
                  rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                    (t.app ⟨B'⟩).toFunctor.map_id]; rfl
                inv_hom_id := by
                  have h1 : ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).fst ≫
                      ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu))).fst = 𝟙 _ := by
                    change ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm)) ≫
                      (t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu))).fst = _
                    rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                      (t.app ⟨B'⟩).toFunctor.map_id]; rfl
                  erw [Category.assoc, ← Category.assoc _ _ htNat.hom.fst, h1, Category.id_comp]
                  exact congrArg CategoricalPullback.Hom.fst htNat.inv_hom_id }
            let eV : ((t.app ⟨B'⟩).toFunctor.obj (mkT (R.isomToBase.app B' z'))).snd ≅
                (V'.toSchPseudofunctor.map v.toLoc).toFunctor.obj
                  ((t.app ⟨B⟩).toFunctor.obj uB).snd :=
              { hom := ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu))).snd ≫
                  htNat.hom.snd
                inv := htNat.inv.snd ≫
                  ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).snd
                hom_inv_id := by
                  erw [Category.assoc, ← Category.assoc htNat.hom.snd,
                    show htNat.hom.snd ≫ htNat.inv.snd = 𝟙 _ from
                      congrArg CategoricalPullback.Hom.snd htNat.hom_inv_id,
                    Category.id_comp]
                  change ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu)) ≫
                    (t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).snd = _
                  rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                    (t.app ⟨B'⟩).toFunctor.map_id]; rfl
                inv_hom_id := by
                  have h1 : ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm))).snd ≫
                      ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu))).snd = 𝟙 _ := by
                    change ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu.symm)) ≫
                      (t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu))).snd = _
                    rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                      (t.app ⟨B'⟩).toFunctor.map_id]; rfl
                  erw [Category.assoc, ← Category.assoc _ _ htNat.hom.snd, h1, Category.id_comp]
                  exact congrArg CategoricalPullback.Hom.snd htNat.inv_hom_id }
            refine CategoricalPullback.mkIso
              (CategoricalPullback.mkIso eX eV ?_)
              (eqToIso (congrArg mkT hu)) ?_
            · have hew := eR.hom.w
              have hf_eR : eR.hom.fst = eqToHom (congrArg mkT hu) := hhom_T.elim _ _
              have hs_eR : eR.hom.snd = eqToHom (congrArg mkT hu) := hhom_T.elim _ _
              rw [hf_eR, hs_eR] at hew
              rw [TauCeti.Stack.twoFiberProduct.map_obj_iso,
                TauCeti.Stack.twoFiberProduct.mapIso_hom] at hew
              have ha_hom : (a.naturality v.toLoc).hom.toNatTrans.app uB =
                  (f'.app ⟨B'⟩).toFunctor.map htNat.hom.fst ≫
                    (f'.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨B⟩).toFunctor.obj uB).fst := by
                have ha1 := Pseudofunctor.StrongTrans.comp_naturality_hom_app t
                  (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} tX_term tV_term ≫ f') v.toLoc uB
                have ha2 := Pseudofunctor.StrongTrans.comp_naturality_hom_app
                  (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} tX_term tV_term) f' v.toLoc
                  ((t.app ⟨B⟩).toFunctor.obj uB)
                rw [ha1, ha2]
                dsimp only [TauCeti.Stack.twoFiberProduct.fst]
                erw [(f'.app ⟨B'⟩).toFunctor.map_id, Category.id_comp]
                rfl
              have hb_inv : (b.naturality v.toLoc).inv.toNatTrans.app uB =
                  (augS'.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨B⟩).toFunctor.obj uB).snd ≫
                    (augS'.app ⟨B'⟩).toFunctor.map htNat.inv.snd := by
                have hb1 := Pseudofunctor.StrongTrans.comp_naturality_inv_app t
                  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} tX_term tV_term ≫ augS') v.toLoc uB
                have hb2 := Pseudofunctor.StrongTrans.comp_naturality_inv_app
                  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} tX_term tV_term) augS' v.toLoc
                  ((t.app ⟨B⟩).toFunctor.obj uB)
                rw [hb1, hb2]
                dsimp only [TauCeti.Stack.twoFiberProduct.snd]
                erw [(augS'.app ⟨B'⟩).toFunctor.map_id, Category.comp_id]
                rfl
              rw [ha_hom, hb_inv] at hew
              change (f'.app ⟨B'⟩).toFunctor.map eX.hom ≫
                  (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f' augS' v
                    ⟨((t.app ⟨B⟩).toFunctor.obj uB).fst,
                      ((t.app ⟨B⟩).toFunctor.obj uB).snd, isomOf z⟩).hom =
                (isomOf z').hom ≫ (augS'.app ⟨B'⟩).toFunctor.map eV.hom
              erw [(f'.app ⟨B'⟩).toFunctor.map_comp, (augS'.app ⟨B'⟩).toFunctor.map_comp,
                TauCeti.Stack.twoFiberProduct.mapIso_hom]
              have hcancel : (augS'.app ⟨B'⟩).toFunctor.map htNat.inv.snd ≫
                  (augS'.app ⟨B'⟩).toFunctor.map htNat.hom.snd = 𝟙 _ := by
                rw [← (augS'.app ⟨B'⟩).toFunctor.map_comp,
                  show htNat.inv.snd ≫ htNat.hom.snd = 𝟙 _ from
                    congrArg CategoricalPullback.Hom.snd htNat.inv_hom_id,
                  (augS'.app ⟨B'⟩).toFunctor.map_id]
              have hassoc : ∀ {C : Type (u + 1)} [Category.{u} C]
                  {X₁ X₂ X₃ X₄ X₅ X₆ X₇ Y : C}
                  (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄) (f₄ : X₄ ⟶ X₅)
                  (f₅ : X₅ ⟶ X₆) (f₆ : X₆ ⟶ X₇) (f₇ : X₇ ⟶ X₆) (g₁ : X₁ ⟶ Y) (g₂ : Y ⟶ X₇),
                  f₁ ≫ (f₂ ≫ f₃) ≫ f₄ ≫ f₅ ≫ f₆ = g₁ ≫ g₂ →
                  f₆ ≫ f₇ = 𝟙 _ →
                  (f₁ ≫ f₂) ≫ f₃ ≫ f₄ ≫ f₅ = g₁ ≫ g₂ ≫ f₇ := by
                intro C _ _ _ _ _ _ _ _ _ f₁ f₂ f₃ f₄ f₅ f₆ f₇ g₁ g₂ h hc
                calc (f₁ ≫ f₂) ≫ f₃ ≫ f₄ ≫ f₅
                    = f₁ ≫ (f₂ ≫ f₃) ≫ f₄ ≫ f₅ ≫ 𝟙 _ := by simp only [Category.assoc, Category.comp_id]
                  _ = f₁ ≫ (f₂ ≫ f₃) ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ := by rw [hc]
                  _ = (f₁ ≫ (f₂ ≫ f₃) ≫ f₄ ≫ f₅ ≫ f₆) ≫ f₇ := by simp only [Category.assoc]
                  _ = (g₁ ≫ g₂) ≫ f₇ := by rw [h]
                  _ = g₁ ≫ g₂ ≫ f₇ := Category.assoc _ _ _
              exact hassoc _ _ _ _ _ _ _ _ _ hew hcancel
            · let wB := (toFibre z).fst
              have hφnat_fst : ((φ.naturality v.toLoc).hom.toNatTrans.app wB).fst = 𝟙 _ :=
                TauCeti.Stack.twoFiberProduct.liftNaturality_hom_app_fst _ _ _ _ _ v.toLoc wB
              have hφnat_snd : ((φ.naturality v.toLoc).hom.toNatTrans.app wB).snd = 𝟙 _ :=
                TauCeti.Stack.twoFiberProduct.liftNaturality_hom_app_snd _ _ _ _ _ v.toLoc wB
              apply CategoricalPullback.Hom.ext
              · change eX.hom ≫ ((φ.naturality v.toLoc).hom.toNatTrans.app wB).fst ≫
                    ((X'.toSchPseudofunctor.map v.toLoc).toFunctor.map (𝟙 _)) ≫ htNat.inv.fst =
                  𝟙 _ ≫ ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu))).fst
                erw [hφnat_fst, (X'.toSchPseudofunctor.map v.toLoc).toFunctor.map_id,
                  Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc,
                  show htNat.hom.fst ≫ htNat.inv.fst = 𝟙 _ from
                    congrArg CategoricalPullback.Hom.fst htNat.hom_inv_id, Category.comp_id]
              · change eV.hom ≫ ((φ.naturality v.toLoc).hom.toNatTrans.app wB).snd ≫
                    ((V'.toSchPseudofunctor.map v.toLoc).toFunctor.map (𝟙 _)) ≫ htNat.inv.snd =
                  𝟙 _ ≫ ((t.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg mkT hu))).snd
                erw [hφnat_snd, (V'.toSchPseudofunctor.map v.toLoc).toFunctor.map_id,
                  Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc,
                  show htNat.hom.snd ≫ htNat.inv.snd = 𝟙 _ from
                    congrArg CategoricalPullback.Hom.snd htNat.hom_inv_id, Category.comp_id])
            (fun _ => (hthin B' _ _).elim _ _) }
      exact ⟨R', hR_unr⟩

/-- Projection comparison for `L ≫ φ ≅ φ` along the product's first projection. -/
noncomputable def twoFibreProductLift_comp_toProduct_fstIso
    (δ : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≫ f ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS ≫ augS) :
    let fstW := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS
    let sndW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS
    let tX := TauCeti.Stack.terminal.lift.{u + 1, u} X.toSchPseudofunctor
    let tV := TauCeti.Stack.terminal.lift.{u + 1, u} V.toSchPseudofunctor
    let δterm := twoFibreProduct_δterm f augS
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f augS fstW sndW δ
    let φ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} tX tV fstW sndW δterm
    let fstProd := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} tX tV
    (L ≫ φ) ≫ fstProd ≅ φ ≫ fstProd := by
  intro fstW sndW tX tV δterm L φ fstProd
  -- φ ≫ fstProd ≅ fstW, L ≫ fstW ≅ fstW
  let e₁φ : φ ≫ fstProd ≅ fstW :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} tX tV fstW sndW δterm
  let e₁L : L ≫ fstW ≅ fstW :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f augS fstW sndW δ
  exact (α_ L φ fstProd) ≪≫ Bicategory.whiskerLeftIso L e₁φ ≪≫ e₁L ≪≫ e₁φ.symm

/-- Projection comparison for `L ≫ φ ≅ φ` along the product's second projection. -/
noncomputable def twoFibreProductLift_comp_toProduct_sndIso
    (δ : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≫ f ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS ≫ augS) :
    let fstW := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS
    let sndW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS
    let tX := TauCeti.Stack.terminal.lift.{u + 1, u} X.toSchPseudofunctor
    let tV := TauCeti.Stack.terminal.lift.{u + 1, u} V.toSchPseudofunctor
    let δterm := twoFibreProduct_δterm f augS
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f augS fstW sndW δ
    let φ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} tX tV fstW sndW δterm
    let sndProd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} tX tV
    (L ≫ φ) ≫ sndProd ≅ φ ≫ sndProd := by
  intro fstW sndW tX tV δterm L φ sndProd
  let e₂φ : φ ≫ sndProd ≅ sndW :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} tX tV fstW sndW δterm
  let e₂L : L ≫ sndW ≅ sndW :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f augS fstW sndW δ
  exact (α_ L φ sndProd) ≪≫ Bicategory.whiskerLeftIso L e₂φ ≪≫ e₂L ≪≫ e₂φ.symm

/-- Over the product `X × V`, the lift of `(fst, snd)` along `δ` satisfies
`L ≫ φ ≅ φ`. -/
noncomputable def twoFibreProductLift_comp_toProduct_iso
    (δ : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≫ f ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS ≫ augS) :
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f augS
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS) δ ≫
        TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
          (TauCeti.Stack.terminal.lift.{u + 1, u} X.toSchPseudofunctor)
          (TauCeti.Stack.terminal.lift.{u + 1, u} V.toSchPseudofunctor)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS)
          (twoFibreProduct_δterm f augS) ≅
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (TauCeti.Stack.terminal.lift.{u + 1, u} X.toSchPseudofunctor)
        (TauCeti.Stack.terminal.lift.{u + 1, u} V.toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS)
        (twoFibreProduct_δterm f augS) := by
  let fstW := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS
  let sndW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS
  let tX := TauCeti.Stack.terminal.lift.{u + 1, u} X.toSchPseudofunctor
  let tV := TauCeti.Stack.terminal.lift.{u + 1, u} V.toSchPseudofunctor
  let δterm := twoFibreProduct_δterm f augS
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f augS fstW sndW δ
  let φ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} tX tV fstW sndW δterm
  let e₁ := twoFibreProductLift_comp_toProduct_fstIso f augS δ
  let e₂ := twoFibreProductLift_comp_toProduct_sndIso f augS δ
  refine TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} tX tV e₁ e₂ ?_
  -- Both sides are modifications between the same pair of maps into the terminal.
  let src : _ ⟶ TauCeti.Stack.terminal.{u + 1, u} := ((L ≫ φ) ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} tX tV) ≫ tX
  let tgt : _ ⟶ TauCeti.Stack.terminal.{u + 1, u} :=
    (φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} tX tV) ≫ tV
  let lhs : src ⟶ tgt :=
    e₁.hom ▷ tX ≫ (α_ _ _ _).hom ≫ φ ◁ (TauCeti.Stack.twoFiberProduct.iso tX tV).hom ≫
      (α_ _ _ _).inv
  let rhs : src ⟶ tgt :=
    (α_ _ _ _).hom ≫ (L ≫ φ) ◁ (TauCeti.Stack.twoFiberProduct.iso tX tV).hom ≫
      (α_ _ _ _).inv ≫ e₂.hom ▷ tV
  exact TauCeti.Stack.terminal.hom_ext src tgt lhs rhs

/-- The lift of the two projections along `δ` is representable unramified:
it lies over `X × V`, and `X ×_S V → X × V` is a base change of the diagonal
of the Deligne–Mumford stack `S`. -/
theorem twoFibreProductLiftFstSnd_unramified (hS : IsDeligneMumford S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (haugS : IsRepresentableWith (HoldsViaSome @Smooth) augS)
    (δ : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≫ f ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS ≫ augS) :
    IsRepresentableWith (HoldsViaSome @Unramified)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f augS
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS) δ) := by
  let fstW := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS
  let sndW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f augS fstW sndW δ
  let φ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    (TauCeti.Stack.terminal.lift.{u + 1, u} X.toSchPseudofunctor)
    (TauCeti.Stack.terminal.lift.{u + 1, u} V.toSchPseudofunctor)
    fstW sndW (twoFibreProduct_δterm f augS)
  have hφUnr : IsRepresentableWith (HoldsViaSome @TauCeti.AlgebraicGeometry.Unramified) φ :=
    isRepresentableWith_unramified_diagonal_base_change.2 f augS hS hf haugS
  have hφ : IsRepresentableWith (fun _ _ _ => True) φ :=
    ⟨hφUnr.1, hφUnr.2.1, fun T t => ⟨(hφUnr.2.2 T t).choose, trivial⟩⟩
  have hLφ : L ≫ φ ≅ φ := twoFibreProductLift_comp_toProduct_iso f augS δ
  have hcomp : IsRepresentableWith (HoldsViaSome @TauCeti.AlgebraicGeometry.Unramified) (L ≫ φ) :=
    isRepresentableWith_of_iso hLφ.symm hφUnr
  -- L representable by postcomp cancel: L ≫ φ ≅ φ with φ representable.
  have hL : IsRepresentableWith (fun _ _ _ => True) L :=
    isRepresentableWith_of_postcomp L φ φ hLφ hφ hφ
  exact isRepresentableWith_unramified_diagonal_base_change.1 L φ hL hφ hcomp

/-- An endomorphism of a `2`-fibre product given by a lift of its two
projections along an arbitrary invertible comparison of the composites to
the common target is representable étale: it is a map over both factors
between objects smooth over `X` of equal relative dimension, and it is
unramified because the diagonal of the Deligne–Mumford target is
unramified. This is used for the lift in
`cotangentEtaleAugmentationSquareCartesianLift_etale` at an arbitrary
comparison cell, after transport along the canonical-cell equivalence. -/
@[blueprint "two_fibre_product_lift_fst_snd_etale"]
theorem twoFibreProductLiftFstSnd_etale (hS : IsDeligneMumford S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (haugS : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) augS)
    (δ : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS ≫ f ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS ≫ augS) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f augS
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS) δ) := by
  let fstW := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f augS
  let sndW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f augS
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f augS fstW sndW δ
  -- (1) L lies over both projections (hence over X).
  have hOverFst : L ≫ fstW ≅ fstW :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f augS fstW sndW δ
  have _hOverSnd : L ≫ sndW ≅ sndW :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f augS fstW sndW δ
  -- (2) L is unramified via DM diagonal base change + cancellation.
  have hUnr : IsRepresentableWith (HoldsViaSome @TauCeti.AlgebraicGeometry.Unramified) L :=
    twoFibreProductLiftFstSnd_unramified f augS hS hf haugS δ
  -- (4) unramified + smooth over X preserving both projections ⇒ étale.
  exact isRepresentableWith_etale_of_unramified_over_smooth
    f augS L haugS hOverFst _hOverSnd hUnr

end HodgeAtoms.Stack
