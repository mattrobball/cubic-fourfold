module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.schemePresheafTwoFibrePresheaf
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatTwoFibreProduct

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Naturality of the comparison object `cOf`: restricting along `v` commutes with
applying the two-fibre-product restriction functor. Auxiliary step for
`finite_inertia_slice_quotient_stack_representable_triples`. -/
private theorem cOfMapAux {U' T X : Scheme.{u}}
    {W0 : StackInGroupoids.{u}} {a0 : StackInGroupoids.Hom (schemeStack U') W0}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor}
    {f : X ⟶ T} {x : X ⟶ U'}
    (ξ : (a0.app ⟨op X⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
      (t.app ⟨op X⟩).toFunctor.obj (ULift.up (Discrete.mk f)))
    (ξrestr : ∀ {B : Scheme.{u}} (w : B ⟶ X),
      (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ x))) ≅
        (t.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ f))))
    (hξ_def : ∀ {B : Scheme.{u}} (w : B ⟶ X), ξrestr w =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t w.op).obj
        (⟨ULift.up (Discrete.mk x), ULift.up (Discrete.mk f), ξ⟩ :
          CategoricalPullback (a0.app ⟨op X⟩).toFunctor (t.app ⟨op X⟩).toFunctor)).iso)
    (hξ_hom_map : ∀ {B B' : Scheme.{u}} (φ : B' ⟶ B) (w : B ⟶ X),
      (a0.naturality φ.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (w ≫ x))) ≫
        (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map (ξrestr w).hom ≫
        (t.naturality φ.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk (w ≫ f))) =
      (ξrestr (φ ≫ w)).hom)
    (pt : Scheme.{u}ᵒᵖ ⥤ Type u)
    (P : ∀ (b : Scheme.{u}ᵒᵖ), pt.obj b →
      (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b)
    (Wv : ∀ (b : Scheme.{u}ᵒᵖ), pt.obj b → (b.unop ⟶ X))
    (hP_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (z : pt.obj b),
      P b' (pt.map v z) =
        (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).map v (P b z))
    (hW_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (z : pt.obj b),
      Wv b' (pt.map v z) = v.unop ≫ Wv b z)
    (hs_of : ∀ (b : Scheme.{u}ᵒᵖ) (z : pt.obj b), (P b z).snd.as = Wv b z ≫ f) :
    ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (z : pt.obj b),
      (⟨ULift.up (Discrete.mk ((P b' (pt.map v z)).fst.as)),
        ULift.up (Discrete.mk (Wv b' (pt.map v z) ≫ x)),
        (P b' (pt.map v z)).iso ≪≫
          eqToIso (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b' (pt.map v z)))) ≪≫
          (ξrestr (Wv b' (pt.map v z))).symm⟩ :
        CategoricalPullback (a0.app ⟨b'⟩).toFunctor (a0.app ⟨b'⟩).toFunctor) =
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v).obj
        (⟨ULift.up (Discrete.mk ((P b z).fst.as)),
          ULift.up (Discrete.mk (Wv b z ≫ x)),
          (P b z).iso ≪≫
            eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b z))) ≪≫
            (ξrestr (Wv b z)).symm⟩ :
          CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor) := by
  let toP : ∀ {b : Scheme.{u}ᵒᵖ},
      (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b →
        CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun p => ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
  let cOf : ∀ (b : Scheme.{u}ᵒᵖ), pt.obj b →
      CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor :=
    fun b z => ⟨ULift.up (Discrete.mk ((P b z).fst.as)),
      ULift.up (Discrete.mk (Wv b z ≫ x)),
      (P b z).iso ≪≫
        eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b z))) ≪≫
        (ξrestr (Wv b z)).symm⟩
  intro b b' v z
  show cOf b' (pt.map v z) = (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v).obj (cOf b z)
  have hnat_p : P b' (pt.map v z) = (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).map v (P b z) :=
    hP_map v z
  have hnat_w : Wv b' (pt.map v z) = v.unop ≫ (Wv b z) :=
    hW_map v z
  have hs : (P b z).snd.as = (Wv b z) ≫ f := hs_of b z
  have hs' : (P b' (pt.map v z)).snd.as =
      (Wv b' (pt.map v z)) ≫ f := hs_of b' _
  have fst_eq : (cOf b' (pt.map v z)).fst =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v).obj (cOf b z)).fst :=
    congrArg (fun t : (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b' => ULift.up (Discrete.mk t.fst.as)) hnat_p
  have snd_eq : (cOf b' (pt.map v z)).snd =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v).obj (cOf b z)).snd :=
    congrArg (fun u : b'.unop ⟶ X => ULift.up (Discrete.mk (u ≫ x))) hnat_w
  have hsnd_eq' : (P b' (pt.map v z)).snd.as =
      v.unop ≫ (P b z).snd.as :=
    congrArg (fun t : (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b' => t.snd.as) hnat_p
  have hcOf_hom : (cOf b z).iso.hom = (P b z).iso.hom ≫
      eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
        (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs)) ≫
      (ξrestr (Wv b z)).inv := rfl
  have hcOf'_hom : (cOf b' (pt.map v z)).iso.hom =
      (P b' (pt.map v z)).iso.hom ≫
      eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
        (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')) ≫
      (ξrestr (Wv b' (pt.map v z))).inv := rfl
  have hw_sfst : eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj fst_eq) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
          (toP (P b z))).iso.hom =
      (P b' (pt.map v z)).iso.hom ≫
      eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
        (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hsnd_eq')) := by
    have hnat_pCP : toP (P b' (pt.map v z)) =
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
          (toP (P b z)) := congrArg toP hnat_p
    have hwraw := (eqToHom hnat_pCP).w
    erw [Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_fst,
      Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_snd,
      CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map] at hwraw
    exact hwraw
  have ht_inv_square : (t.naturality v.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk ((P b z).snd.as))) ≫
      eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
        (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
          (congrArg (fun u : b.unop ⟶ T => v.unop ≫ u) hs))) =
      (W0.toSchPseudofunctor.map v.toLoc).toFunctor.map
        (eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs))) ≫
      (t.naturality v.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk ((Wv b z) ≫ f))) := by
    have hnat_t := (t.naturality v.toLoc).inv.toNatTrans.naturality
      (eqToHom (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs))
    have c1 : (((t.app ⟨b⟩).toFunctor ⋙
          (W0.toSchPseudofunctor.map v.toLoc).toFunctor).map
        (eqToHom (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs))) =
        (W0.toSchPseudofunctor.map v.toLoc).toFunctor.map
          ((t.app ⟨b⟩).toFunctor.map
            (eqToHom (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs))) :=
      CategoryTheory.Functor.comp_map _ _ _
    have e3 : (t.app ⟨b⟩).toFunctor.map
          (eqToHom (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs)) =
        eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs)) :=
      CategoryTheory.eqToHom_map _ _
    have c2 : ((((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor ⋙
          (t.app ⟨b'⟩).toFunctor).map
        (eqToHom (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs))) =
        (t.app ⟨b'⟩).toFunctor.map
          (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.map
            (eqToHom (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs))) :=
      CategoryTheory.Functor.comp_map _ _ _
    have e1 : ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.map
          (eqToHom (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs)) =
        eqToHom (congrArg ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs)) :=
      CategoryTheory.eqToHom_map _ _
    have e2 : (t.app ⟨b'⟩).toFunctor.map
          (eqToHom (congrArg ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs))) =
        eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
          (congrArg ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj
            (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs))) :=
      CategoryTheory.eqToHom_map _ _
    erw [c1, e3, c2, e1, e2] at hnat_t
    exact hnat_t.symm
  have hξw'_hom : eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj
        (congrArg (fun u : b'.unop ⟶ U' => ULift.up (Discrete.mk u))
          (congrArg (fun u : b'.unop ⟶ X => u ≫ x) hnat_w))) ≫
      (ξrestr (v.unop ≫ (Wv b z))).hom =
      (ξrestr (Wv b' (pt.map v z))).hom ≫
      eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
        (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
          (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w))) := by
    have hCPξw : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t
          (Wv b' (pt.map v z)).op).obj
        (⟨ULift.up (Discrete.mk (x)), ULift.up (Discrete.mk (f)), ξ⟩ :
          CategoricalPullback (a0.app ⟨op (X)⟩).toFunctor
            (t.app ⟨op (X)⟩).toFunctor)) =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t
          (v.unop ≫ (Wv b z)).op).obj
        (⟨ULift.up (Discrete.mk (x)), ULift.up (Discrete.mk (f)), ξ⟩ :
          CategoricalPullback (a0.app ⟨op (X)⟩).toFunctor
            (t.app ⟨op (X)⟩).toFunctor)) :=
      congrArg (fun u : b'.unop ⟶ X =>
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u.op).obj
        (⟨ULift.up (Discrete.mk (x)), ULift.up (Discrete.mk (f)), ξ⟩ :
          CategoricalPullback (a0.app ⟨op (X)⟩).toFunctor
            (t.app ⟨op (X)⟩).toFunctor)) hnat_w
    have hwraw := (eqToHom hCPξw).w
    erw [Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_fst,
      Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_snd,
      CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map] at hwraw
    rw [hξ_def (v.unop ≫ Wv b z), hξ_def (Wv b' (pt.map v z))]
    exact hwraw
  have hξw'_hom' : (ξrestr (Wv b' (pt.map v z))).hom =
      eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj
        (congrArg (fun u : b'.unop ⟶ U' => ULift.up (Discrete.mk u))
          (congrArg (fun u : b'.unop ⟶ X => u ≫ x) hnat_w))) ≫
      (ξrestr (v.unop ≫ (Wv b z))).hom ≫
      eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
        (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
          (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)).symm) := by
    calc (ξrestr (Wv b' (pt.map v z))).hom
        = ((ξrestr (Wv b' (pt.map v z))).hom ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)))) ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)).symm) := by
          rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = (eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ U' => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ x) hnat_w))) ≫
          (ξrestr (v.unop ≫ (Wv b z))).hom) ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)).symm) :=
        congrArg (· ≫ _) hξw'_hom.symm
      _ = eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ U' => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ x) hnat_w))) ≫
          (ξrestr (v.unop ≫ (Wv b z))).hom ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)).symm) :=
        Category.assoc _ _ _
  have hξw'_inv : (ξrestr (Wv b' (pt.map v z))).inv =
      eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
        (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
          (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w))) ≫
      (ξrestr (v.unop ≫ (Wv b z))).inv ≫
      eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj
        (congrArg (fun u : b'.unop ⟶ U' => ULift.up (Discrete.mk u))
          (congrArg (fun u : b'.unop ⟶ X => u ≫ x) hnat_w)).symm) := by
    have hIso : ξrestr (Wv b' (pt.map v z)) =
        eqToIso (congrArg (a0.app ⟨b'⟩).toFunctor.obj
          (congrArg (fun u : b'.unop ⟶ U' => ULift.up (Discrete.mk u))
            (congrArg (fun u : b'.unop ⟶ X => u ≫ x) hnat_w))) ≪≫
        ξrestr (v.unop ≫ (Wv b z)) ≪≫
        eqToIso (congrArg (t.app ⟨b'⟩).toFunctor.obj
          (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
            (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)).symm) :=
      Iso.ext hξw'_hom'
    rw [hIso]
    simp [Iso.trans_inv]
  have hξφw_inv : (ξrestr (v.unop ≫ (Wv b z))).inv =
      (t.naturality v.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk ((Wv b z) ≫ f))) ≫
      (W0.toSchPseudofunctor.map v.toLoc).toFunctor.map
        (ξrestr (Wv b z)).inv ≫
      (a0.naturality v.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk ((Wv b z) ≫ x))) := by
    have hIso : ξrestr (v.unop ≫ (Wv b z)) =
        TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a0 t v
          (⟨ULift.up (Discrete.mk ((Wv b z) ≫ x)),
            ULift.up (Discrete.mk ((Wv b z) ≫ f)),
            ξrestr (Wv b z)⟩ :
            CategoricalPullback (a0.app ⟨b⟩).toFunctor
              (t.app ⟨b⟩).toFunctor) :=
      Iso.ext (hξ_hom_map v.unop (Wv b z)).symm
    rw [hIso]
    simp [TauCeti.Stack.twoFiberProduct.mapIso, Iso.trans_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
    rfl
  have hhm_t_wf : (t.naturality v.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk ((Wv b z) ≫ f))) ≫
      (t.naturality v.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk ((Wv b z) ≫ f))) = 𝟙 _ :=
    ((Cat.Hom.toNatIso (t.naturality v.toLoc)).app _).inv_hom_id
  have hhm_t_wf' : ∀ {Z : W0.toSchPseudofunctor.obj ⟨b'⟩}
      (h : (W0.toSchPseudofunctor.map v.toLoc).toFunctor.obj
        ((t.app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((Wv b z) ≫ f)))) ⟶ Z),
      (t.naturality v.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((Wv b z) ≫ f))) ≫
        (t.naturality v.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((Wv b z) ≫ f))) ≫ h = h := by
    intro Z h
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) hhm_t_wf)).trans
      (Category.id_comp h)
  have ht_inv_square' : ∀ {Z : W0.toSchPseudofunctor.obj ⟨b'⟩}
      (h : (t.app ⟨b'⟩).toFunctor.obj
        (ULift.up (Discrete.mk (v.unop ≫ ((Wv b z) ≫ f)))) ⟶ Z),
      (t.naturality v.toLoc).inv.toNatTrans.app
          (toP (P b z)).snd ≫
        eqToHom ((congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (hsnd_eq'.symm.trans hs'))).trans
          (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)))) ≫ h =
        ((W0.toSchPseudofunctor.map v.toLoc).toFunctor.map
          (eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
            (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs))) ≫
        (t.naturality v.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((Wv b z) ≫ f)))) ≫ h := by
    intro Z h
    have e : eqToHom ((congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (hsnd_eq'.symm.trans hs'))).trans
          (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)))) =
        eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
          (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
            (congrArg (fun u : b.unop ⟶ T => v.unop ≫ u) hs))) := rfl
    calc (t.naturality v.toLoc).inv.toNatTrans.app
          (toP (P b z)).snd ≫
        eqToHom ((congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (hsnd_eq'.symm.trans hs'))).trans
          (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)))) ≫ h
        = ((t.naturality v.toLoc).inv.toNatTrans.app
            (toP (P b z)).snd ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b.unop ⟶ T => v.unop ≫ u) hs)))) ≫ h :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h)
          (congrArg (fun g => (t.naturality v.toLoc).inv.toNatTrans.app
            (toP (P b z)).snd ≫ g) e))
      _ = ((W0.toSchPseudofunctor.map v.toLoc).toFunctor.map
            (eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs))) ≫
          (t.naturality v.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((Wv b z) ≫ f)))) ≫ h :=
        congrArg (· ≫ h) ht_inv_square
  have hw_sfst' : ∀ {Z : W0.toSchPseudofunctor.obj ⟨b'⟩}
      (h : (t.app ⟨b'⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((Wv b' (pt.map v z)) ≫ f))) ⟶ Z),
      (P b' (pt.map v z)).iso.hom ≫
        eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
          (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')) ≫ h =
        (eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj fst_eq) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
            (toP (P b z))).iso.hom) ≫
        eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
          (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
            (hsnd_eq'.symm.trans hs'))) ≫ h := by
    intro Z h
    calc (P b' (pt.map v z)).iso.hom ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')) ≫ h
        = ((P b' (pt.map v z)).iso.hom ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hsnd_eq'))) ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hsnd_eq').symm) ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')) ≫ h := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = (eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj fst_eq) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
            (toP (P b z))).iso.hom) ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hsnd_eq').symm) ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')) ≫ h :=
        congrArg (· ≫ _) hw_sfst.symm
      _ = (eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj fst_eq) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
            (toP (P b z))).iso.hom) ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (hsnd_eq'.symm.trans hs'))) ≫ h := by
          simp only [eqToHom_trans_assoc]
  have hw_sfst'' : ∀ {Z : W0.toSchPseudofunctor.obj ⟨b'⟩}
      (h : (t.app ⟨b'⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((v.unop ≫ (Wv b z)) ≫ f))) ⟶ Z),
      (P b' (pt.map v z)).iso.hom ≫
        eqToHom ((congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')).trans
          (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)))) ≫ h =
        (eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj fst_eq) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
            (toP (P b z))).iso.hom) ≫
        eqToHom ((congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (hsnd_eq'.symm.trans hs'))).trans
          (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)))) ≫ h := by
    intro Z h
    have e : eqToHom ((congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')).trans
          (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)))) =
        eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')) ≫
        eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w))) :=
      (eqToHom_trans _ _).symm
    calc (P b' (pt.map v z)).iso.hom ≫
          eqToHom ((congrArg (t.app ⟨b'⟩).toFunctor.obj
              (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')).trans
            (congrArg (t.app ⟨b'⟩).toFunctor.obj
              (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
                (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)))) ≫ h
        = (P b' (pt.map v z)).iso.hom ≫
          (eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
              (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')) ≫
            eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
              (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
                (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)))) ≫ h :=
        congrArg (fun g => (P b' (pt.map v z)).iso.hom ≫ g ≫ h) e
      _ = (P b' (pt.map v z)).iso.hom ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u)) hs')) ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w))) ≫ h := by
          simp only [Category.assoc]
      _ = (eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj fst_eq) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
            (toP (P b z))).iso.hom) ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (hsnd_eq'.symm.trans hs'))) ≫
          eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj
            (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
              (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w))) ≫ h :=
        hw_sfst' _
      _ = (eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj fst_eq) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
            (toP (P b z))).iso.hom) ≫
          eqToHom ((congrArg (t.app ⟨b'⟩).toFunctor.obj
              (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
                (hsnd_eq'.symm.trans hs'))).trans
            (congrArg (t.app ⟨b'⟩).toFunctor.obj
              (congrArg (fun u : b'.unop ⟶ T => ULift.up (Discrete.mk u))
                (congrArg (fun u : b'.unop ⟶ X => u ≫ f) hnat_w)))) ≫ h := by
          simp only [eqToHom_trans_assoc]
  have cancel_wx : eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj
        (congrArg (fun u : b'.unop ⟶ U' => ULift.up (Discrete.mk u))
          (congrArg (fun u : b'.unop ⟶ X => u ≫ x) hnat_w)).symm) ≫
      eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj snd_eq) = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have stepR : (cOf b' (pt.map v z)).iso.hom ≫
        eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj snd_eq) =
      eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj fst_eq) ≫
      (a0.naturality v.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk ((P b z).fst.as))) ≫
      (W0.toSchPseudofunctor.map v.toLoc).toFunctor.map
        ((P b z).iso.hom ≫
          eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
            (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) hs)) ≫
          (ξrestr (Wv b z)).inv) ≫
      (a0.naturality v.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk ((Wv b z) ≫ x))) := by
    erw [hcOf'_hom, hξw'_inv, hξφw_inv]
    repeat erw [Category.assoc]
    repeat erw [eqToHom_trans_assoc]
    simp only [hw_sfst'', TauCeti.Stack.twoFiberProduct.map_obj_iso,
      TauCeti.Stack.twoFiberProduct.mapIso_hom]
    repeat erw [Category.assoc]
    erw [ht_inv_square']
    repeat erw [Category.assoc]
    erw [hhm_t_wf']
    repeat erw [Category.assoc]
    erw [cancel_wx, Category.comp_id]
    repeat erw [← Category.assoc]
    repeat erw [← CategoryTheory.Functor.map_comp]
    repeat erw [CategoryTheory.Functor.map_comp]
    repeat erw [Category.assoc]
    rfl
  have hw : (a0.app ⟨b'⟩).toFunctor.map (eqToHom fst_eq) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v).obj
          (cOf b z)).iso.hom =
      (cOf b' (pt.map v z)).iso.hom ≫
        (a0.app ⟨b'⟩).toFunctor.map (eqToHom snd_eq) :=
    (congrArg (· ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v).obj
      (cOf b z)).iso.hom) (CategoryTheory.eqToHom_map _ _)).trans
      (stepR.symm.trans
        (congrArg (fun g => (cOf b' (pt.map v z)).iso.hom ≫ g)
          (CategoryTheory.eqToHom_map _ _)).symm)
  exact categoricalPullbackULift_eq_of_hom ⟨eqToHom fst_eq, eqToHom snd_eq, hw⟩

/-- An arrow `p` of the representing scheme is determined by `isoP p` together with
its source and target: if `isoP p` and `isoP p'` agree after the identifications of
source and target, then `p = p'`. Auxiliary step for
`finite_inertia_slice_quotient_stack_representable_triples`. -/
private theorem isoPInjAux {U' P : Scheme.{u}} {src tgt : P ⟶ U'}
    {W0 : StackInGroupoids.{u}} {a0 : StackInGroupoids.Hom (schemeStack U') W0}
    {R0rep : SpaceRep a0 a0} {ε : yoneda.obj P ≅ R0rep.space}
    (isoP : ∀ {B : Scheme.{u}} (p : B ⟶ P),
      (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (p ≫ src))) ≅
        (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (p ≫ tgt))))
    (hisoP : ∀ {B : Scheme.{u}} (p : B ⟶ P),
      R0rep.objOf (ε.hom.app (op B) p) =
        (⟨ULift.up (Discrete.mk (p ≫ src)), ULift.up (Discrete.mk (p ≫ tgt)), isoP p⟩ :
          CategoricalPullback (a0.app ⟨op B⟩).toFunctor (a0.app ⟨op B⟩).toFunctor))
    {B : Scheme.{u}} {p p' : B ⟶ P} {u : B ⟶ U'} {w : B ⟶ U'}
    (hs : p ≫ src = u) (hs' : p' ≫ src = u) (ht : p ≫ tgt = w) (ht' : p' ≫ tgt = w)
    (hw : (a0.app ⟨op B⟩).toFunctor.map
        (eqToHom (congrArg (fun q : B ⟶ U' => ULift.up (Discrete.mk q)) (hs.trans hs'.symm))) ≫
        (isoP p').hom =
      (isoP p).hom ≫ (a0.app ⟨op B⟩).toFunctor.map
        (eqToHom (congrArg (fun q : B ⟶ U' => ULift.up (Discrete.mk q)) (ht.trans ht'.symm)))) :
    p = p' := by
  have hCP : (⟨ULift.up (Discrete.mk (p ≫ src)), ULift.up (Discrete.mk (p ≫ tgt)), isoP p⟩ :
        CategoricalPullback (a0.app ⟨op B⟩).toFunctor (a0.app ⟨op B⟩).toFunctor) =
      ⟨ULift.up (Discrete.mk (p' ≫ src)), ULift.up (Discrete.mk (p' ≫ tgt)), isoP p'⟩ :=
    categoricalPullbackULift_eq_of_hom
      ⟨eqToHom (congrArg (fun q : B ⟶ U' => ULift.up (Discrete.mk q)) (hs.trans hs'.symm)),
        eqToHom (congrArg (fun q : B ⟶ U' => ULift.up (Discrete.mk q)) (ht.trans ht'.symm)), hw⟩
  have hobj : R0rep.objOf (ε.hom.app (op B) p) = R0rep.objOf (ε.hom.app (op B) p') :=
    (hisoP p).trans (hCP.trans (hisoP p').symm)
  have hpt : ε.hom.app (op B) p = ε.hom.app (op B) p' := by
    have h := congrArg R0rep.pointOf hobj
    rwa [R0rep.pointOf_objOf, R0rep.pointOf_objOf] at h
  have h1 : ε.inv.app (op B) (ε.hom.app (op B) p) = p :=
    congrArg (fun φ : yoneda.obj P ⟶ yoneda.obj P => φ.app (op B) p) ε.hom_inv_id
  have h2 : ε.inv.app (op B) (ε.hom.app (op B) p') = p' :=
    congrArg (fun φ : yoneda.obj P ⟶ yoneda.obj P => φ.app (op B) p') ε.hom_inv_id
  exact h1.symm.trans ((congrArg (ε.inv.app (op B)) hpt).trans h2)

/-- Naturality of the triple assignment built from `isoT`: restricting the triple of
`v.unop ≫ pp` equals restricting the triple of `pp` along `v`, for the presheaf of
triples. Auxiliary step for `finite_inertia_slice_quotient_stack_representable_triples`. -/
private theorem aiotaNaturalityAux {U' P T X : Scheme.{u}} {src tgt : P ⟶ U'}
    {W0 : StackInGroupoids.{u}} {a0 : StackInGroupoids.Hom (schemeStack U') W0}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor}
    {f : X ⟶ T} {x : X ⟶ U'}
    (isoP : ∀ {B : Scheme.{u}} (p : B ⟶ P),
      (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (p ≫ src))) ≅
        (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (p ≫ tgt))))
    (ξrestr : ∀ {B : Scheme.{u}} (w : B ⟶ X),
      (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ x))) ≅
        (t.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ f))))
    (targetQ : ∀ {B : Scheme.{u}} (pp : B ⟶ pullback tgt x),
      ((pp ≫ pullback.fst tgt x) ≫ tgt) = ((pp ≫ pullback.snd tgt x) ≫ x))
    (isoT : ∀ {B : Scheme.{u}} (pp : B ⟶ pullback tgt x),
      (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt x) ≫ src))) ≅
        (t.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt x) ≫ f))))
    (hisoT_hom : ∀ {B : Scheme.{u}} (pp : B ⟶ pullback tgt x), (isoT pp).hom =
      (isoP (pp ≫ pullback.fst tgt x)).hom ≫
        eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
          (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (targetQ pp))) ≫
        (ξrestr (pp ≫ pullback.snd tgt x)).hom)
    (hisoP_hom_map : ∀ {B B' : Scheme.{u}} (φ : B' ⟶ B) (p : B ⟶ P),
      (a0.naturality φ.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (p ≫ src))) ≫
        (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map (isoP p).hom ≫
        (a0.naturality φ.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk (p ≫ tgt))) =
      (isoP (φ ≫ p)).hom)
    (hA2 : ∀ {B B' : Scheme.{u}} (φ : B' ⟶ B) (pp : B ⟶ pullback tgt x),
      (a0.naturality φ.op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt x) ≫ tgt))) ≫
        (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map
          (eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
            (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (targetQ pp)))) ≫
        (a0.naturality φ.op.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt x) ≫ x))) =
      eqToHom (congrArg (a0.app ⟨op B'⟩).toFunctor.obj
        (congrArg (fun u : B' ⟶ U' => ULift.up (Discrete.mk u)) (targetQ (φ ≫ pp)))))
    (hξ_hom_map : ∀ {B B' : Scheme.{u}} (φ : B' ⟶ B) (w : B ⟶ X),
      (a0.naturality φ.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (w ≫ x))) ≫
        (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map (ξrestr w).hom ≫
        (t.naturality φ.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk (w ≫ f))) =
      (ξrestr (φ ≫ w)).hom) :
    ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (pp : b.unop ⟶ pullback tgt x),
      (⟨Discrete.mk (((v.unop ≫ pp) ≫ pullback.fst tgt x) ≫ src),
        Discrete.mk (((v.unop ≫ pp) ≫ pullback.snd tgt x) ≫ f), isoT (v.unop ≫ pp)⟩ :
        (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b') =
      (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).map v
        ⟨Discrete.mk (((pp ≫ pullback.fst tgt x) ≫ src)),
          Discrete.mk (((pp ≫ pullback.snd tgt x) ≫ f)), isoT pp⟩ := by
  let toP : ∀ {b : Scheme.{u}ᵒᵖ},
      (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b →
        CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun p => ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
  let ofP : ∀ {b : Scheme.{u}ᵒᵖ},
      CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor →
        (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b :=
    fun c => ⟨c.fst.down, c.snd.down, c.iso⟩
  intro b b' v pp
  obtain ⟨B⟩ := b
  obtain ⟨B'⟩ := b'
  have hfst_eq : ULift.up (Discrete.mk
        (((v.unop ≫ pp) ≫ pullback.fst tgt (x)) ≫ src)) =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
        ⟨ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ src)),
          ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f)),
          isoT pp⟩).fst := rfl
  have hsnd_eq : ULift.up (Discrete.mk
        (((v.unop ≫ pp) ≫ pullback.snd tgt (x)) ≫ f)) =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
        ⟨ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ src)),
          ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f)),
          isoT pp⟩).snd := rfl
  have hb1 := hisoP_hom_map v.unop (pp ≫ pullback.fst tgt (x))
  have hb2 := hA2 v.unop pp
  have hb3 := hξ_hom_map v.unop (pp ≫ pullback.snd tgt (x))
  have hhm_pt : (a0.naturality (v.unop).op.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ tgt))) ≫
      (a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ tgt))) =
      𝟙 _ :=
    ((Cat.Hom.toNatIso (a0.naturality (v.unop).op.toLoc)).app _).inv_hom_id
  have hhm_pt' : ∀ {Z : W0.toSchPseudofunctor.obj ⟨op B'⟩}
      (h : (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.obj
        ((a0.app ⟨op B⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ tgt)))) ⟶ Z),
      (a0.naturality (v.unop).op.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ tgt))) ≫
        (a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ tgt))) ≫ h =
        h := by
    intro Z h
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) hhm_pt)).trans
      (Category.id_comp h)
  have hhm_wx : (a0.naturality (v.unop).op.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x))) ≫
      (a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x))) =
      𝟙 _ :=
    ((Cat.Hom.toNatIso (a0.naturality (v.unop).op.toLoc)).app _).inv_hom_id
  have hhm_wx' : ∀ {Z : W0.toSchPseudofunctor.obj ⟨op B'⟩}
      (h : (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.obj
        ((a0.app ⟨op B⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x)))) ⟶ Z),
      (a0.naturality (v.unop).op.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x))) ≫
        (a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x))) ≫ h =
        h := by
    intro Z h
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) hhm_wx)).trans
      (Category.id_comp h)
  have hw : (a0.app ⟨op B'⟩).toFunctor.map (eqToHom hfst_eq) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
          ⟨ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ src)),
            ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f)),
            isoT pp⟩).iso.hom =
      (isoT (v.unop ≫ pp)).hom ≫
        (t.app ⟨op B'⟩).toFunctor.map (eqToHom hsnd_eq) := by
    have e_fst : (a0.app ⟨op B'⟩).toFunctor.map (eqToHom hfst_eq) = 𝟙 _ :=
      (CategoryTheory.eqToHom_map _ _).trans (eqToHom_refl _ _)
    have e_snd : (t.app ⟨op B'⟩).toFunctor.map (eqToHom hsnd_eq) = 𝟙 _ :=
      (CategoryTheory.eqToHom_map _ _).trans (eqToHom_refl _ _)
    erw [e_fst, e_snd, Category.id_comp, Category.comp_id]
    have step1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
          ⟨ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ src)),
            ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f)),
            isoT pp⟩).iso.hom =
        ((a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ src))) ≫
          (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.map
            (isoP (pp ≫ pullback.fst tgt (x))).hom ≫
          (a0.naturality (v.unop).op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ tgt)))) ≫
        ((a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ tgt))) ≫
          (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.map
            (eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
              (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (targetQ pp)))) ≫
          (a0.naturality (v.unop).op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x)))) ≫
        ((a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x))) ≫
          (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.map
            (ξrestr (pp ≫ pullback.snd tgt (x))).hom ≫
          (t.naturality (v.unop).op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f)))) := by
      show (a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ src))) ≫
          (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.map (isoT pp).hom ≫
          (t.naturality (v.unop).op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f))) =
        _
      simp only [hisoT_hom, CategoryTheory.Functor.map_comp, Category.assoc, hhm_pt', hhm_wx']
    have step2 : ((a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ src))) ≫
          (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.map
            (isoP (pp ≫ pullback.fst tgt (x))).hom ≫
          (a0.naturality (v.unop).op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ tgt)))) ≫
        ((a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ tgt))) ≫
          (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.map
            (eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
              (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (targetQ pp)))) ≫
          (a0.naturality (v.unop).op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x)))) ≫
        ((a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x))) ≫
          (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.map
            (ξrestr (pp ≫ pullback.snd tgt (x))).hom ≫
          (t.naturality (v.unop).op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f)))) =
        (isoT (v.unop ≫ pp)).hom := by
      have c1 := congrArg
        (fun g => g ≫
          ((a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ tgt))) ≫
            (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.map
              (eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
                (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (targetQ pp)))) ≫
            (a0.naturality (v.unop).op.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x)))) ≫
          ((a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x))) ≫
            (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.map
              (ξrestr (pp ≫ pullback.snd tgt (x))).hom ≫
            (t.naturality (v.unop).op.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f))))) hb1
      have c2 := congrArg
        (fun g => (isoP (v.unop ≫ (pp ≫ pullback.fst tgt (x)))).hom ≫ g ≫
          ((a0.naturality (v.unop).op.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ x))) ≫
            (W0.toSchPseudofunctor.map (v.unop).op.toLoc).toFunctor.map
              (ξrestr (pp ≫ pullback.snd tgt (x))).hom ≫
            (t.naturality (v.unop).op.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f))))) hb2
      have c3 := congrArg
        (fun g => (isoP (v.unop ≫ (pp ≫ pullback.fst tgt (x)))).hom ≫
          eqToHom (congrArg (a0.app ⟨op B'⟩).toFunctor.obj
            (congrArg (fun u : B' ⟶ U' => ULift.up (Discrete.mk u))
              (targetQ (v.unop ≫ pp)))) ≫ g) hb3
      exact c1.trans (c2.trans (c3.trans (hisoT_hom (v.unop ≫ pp)).symm))
    exact step1.trans step2
  have hmorph : (⟨ULift.up (Discrete.mk
          (((v.unop ≫ pp) ≫ pullback.fst tgt (x)) ≫ src)),
        ULift.up (Discrete.mk
          (((v.unop ≫ pp) ≫ pullback.snd tgt (x)) ≫ f)),
        isoT (v.unop ≫ pp)⟩ :
      CategoricalPullback (a0.app ⟨op B'⟩).toFunctor (t.app ⟨op B'⟩).toFunctor) ⟶
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
        ⟨ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ src)),
          ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f)),
          isoT pp⟩ :=
    ⟨eqToHom hfst_eq, eqToHom hsnd_eq, hw⟩
  have hCP : (⟨ULift.up (Discrete.mk
          (((v.unop ≫ pp) ≫ pullback.fst tgt (x)) ≫ src)),
        ULift.up (Discrete.mk
          (((v.unop ≫ pp) ≫ pullback.snd tgt (x)) ≫ f)),
        isoT (v.unop ≫ pp)⟩ :
      CategoricalPullback (a0.app ⟨op B'⟩).toFunctor (t.app ⟨op B'⟩).toFunctor) =
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj
        ⟨ULift.up (Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ src)),
          ULift.up (Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f)),
          isoT pp⟩ :=
    categoricalPullbackULift_eq_of_hom hmorph
  have hfin : toP (⟨Discrete.mk
          (((v.unop ≫ pp) ≫ pullback.fst tgt (x)) ≫ src),
        Discrete.mk (((v.unop ≫ pp) ≫ pullback.snd tgt (x)) ≫ f),
        isoT (v.unop ≫ pp)⟩ : (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj (op B')) =
      toP ((schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).map v ⟨Discrete.mk ((pp ≫ pullback.fst tgt (x)) ≫ src),
        Discrete.mk ((pp ≫ pullback.snd tgt (x)) ≫ f), isoT pp⟩) := hCP
  exact congrArg ofP hfin

/-- The point of the pullback `pullback tgt x` representing a cone point maps under
the triple assignment to the cone's triple: the first component is checked by the
source projection of the representing point, the second by the cone condition, and
the isomorphism by `hkey`. Auxiliary step for
`finite_inertia_slice_quotient_stack_representable_triples`. -/
private theorem aiotaLiftAux {U' P T X : Scheme.{u}} {src tgt : P ⟶ U'}
    {W0 : StackInGroupoids.{u}} {a0 : StackInGroupoids.Hom (schemeStack U') W0}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor}
    {f : X ⟶ T} {x : X ⟶ U'}
    {R0rep : SpaceRep a0 a0} {ε : yoneda.obj P ≅ R0rep.space}
    (ξ : (a0.app ⟨op X⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
      (t.app ⟨op X⟩).toFunctor.obj (ULift.up (Discrete.mk f)))
    (ξrestr : ∀ {B : Scheme.{u}} (w : B ⟶ X),
      (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ x))) ≅
        (t.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ f))))
    (hξ_def : ∀ {B : Scheme.{u}} (w : B ⟶ X), ξrestr w =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t w.op).obj
        (⟨ULift.up (Discrete.mk x), ULift.up (Discrete.mk f), ξ⟩ :
          CategoricalPullback (a0.app ⟨op X⟩).toFunctor (t.app ⟨op X⟩).toFunctor)).iso)
    (isoP : ∀ {B : Scheme.{u}} (p : B ⟶ P),
      (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (p ≫ src))) ≅
        (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (p ≫ tgt))))
    (hisoP : ∀ {B : Scheme.{u}} (p : B ⟶ P),
      R0rep.objOf (ε.hom.app (op B) p) =
        (⟨ULift.up (Discrete.mk (p ≫ src)), ULift.up (Discrete.mk (p ≫ tgt)), isoP p⟩ :
          CategoricalPullback (a0.app ⟨op B⟩).toFunctor (a0.app ⟨op B⟩).toFunctor))
    (pt : Scheme.{u}ᵒᵖ ⥤ Type u)
    (τ : ∀ (b : Scheme.{u}ᵒᵖ), pt.obj b →
      (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b)
    (Wv : ∀ (b : Scheme.{u}ᵒᵖ), pt.obj b → (b.unop ⟶ X))
    (P0 : ∀ (b : Scheme.{u}ᵒᵖ), pt.obj b → (b.unop ⟶ P))
    (hs_of : ∀ (b : Scheme.{u}ᵒᵖ) (z : pt.obj b), (τ b z).snd.as = Wv b z ≫ f)
    (hsrc : ∀ (b : Scheme.{u}ᵒᵖ) (z : pt.obj b), P0 b z ≫ src = (τ b z).fst.as)
    (htgt : ∀ (b : Scheme.{u}ᵒᵖ) (z : pt.obj b), P0 b z ≫ tgt = Wv b z ≫ x)
    (hkey : ∀ (b : Scheme.{u}ᵒᵖ) (z : pt.obj b),
      R0rep.objOf (ε.hom.app b (P0 b z)) =
        (⟨ULift.up (Discrete.mk ((τ b z).fst.as)), ULift.up (Discrete.mk (Wv b z ≫ x)),
          (τ b z).iso ≪≫
            eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b z))) ≪≫
            (ξrestr (Wv b z)).symm⟩ :
          CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor)) :
    ∀ (b : Scheme.{u}ᵒᵖ) (z : pt.obj b),
      (⟨Discrete.mk (((pullback.lift (P0 b z) (Wv b z) (htgt b z) ≫ pullback.fst tgt x) ≫ src)),
        Discrete.mk (((pullback.lift (P0 b z) (Wv b z) (htgt b z) ≫ pullback.snd tgt x) ≫ f)),
        isoP (pullback.lift (P0 b z) (Wv b z) (htgt b z) ≫ pullback.fst tgt x) ≪≫
          eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj
            (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
              (show ((pullback.lift (P0 b z) (Wv b z) (htgt b z) ≫ pullback.fst tgt x) ≫ tgt) =
                ((pullback.lift (P0 b z) (Wv b z) (htgt b z) ≫ pullback.snd tgt x) ≫ x) from by
                rw [Category.assoc, Category.assoc, pullback.condition]))) ≪≫
          ξrestr (pullback.lift (P0 b z) (Wv b z) (htgt b z) ≫ pullback.snd tgt x)⟩ :
        (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b) = τ b z := by
  intro b z
  set L : b.unop ⟶ pullback tgt x := pullback.lift (P0 b z) (Wv b z) (htgt b z) with hL
  let toP : ∀ {b : Scheme.{u}ᵒᵖ},
      (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b →
        CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun p => ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
  let ofP : ∀ {b : Scheme.{u}ᵒᵖ},
      CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor →
        (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b :=
    fun c => ⟨c.fst.down, c.snd.down, c.iso⟩
  have hfst_lift : L ≫ pullback.fst tgt x = P0 b z := pullback.lift_fst _ _ _
  have hsnd_lift : L ≫ pullback.snd tgt x = Wv b z := pullback.lift_snd _ _ _
  have hfsteq_morph : ((L ≫ pullback.fst tgt x) ≫ src) = (τ b z).fst.as := by
    rw [hfst_lift]; exact hsrc b z
  have hsndeq_morph : ((L ≫ pullback.snd tgt x) ≫ f) = (τ b z).snd.as := by
    rw [hsnd_lift]; exact (hs_of b z).symm
  have hfsteq : ULift.up (Discrete.mk ((L ≫ pullback.fst tgt x) ≫ src)) =
      ULift.up (Discrete.mk ((τ b z).fst.as)) :=
    congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q)) hfsteq_morph
  have hsndeq : ULift.up (Discrete.mk ((L ≫ pullback.snd tgt x) ≫ f)) =
      ULift.up (Discrete.mk ((τ b z).snd.as)) :=
    congrArg (fun q : b.unop ⟶ T => ULift.up (Discrete.mk q)) hsndeq_morph
  have hkey' : R0rep.objOf (ε.hom.app b (L ≫ pullback.fst tgt x)) =
      (⟨ULift.up (Discrete.mk ((τ b z).fst.as)), ULift.up (Discrete.mk (Wv b z ≫ x)),
        (τ b z).iso ≪≫ eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b z))) ≪≫
          (ξrestr (Wv b z)).symm⟩ :
        CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor) :=
    (congrArg (fun p : b.unop ⟶ P => R0rep.objOf (ε.hom.app b p)) hfst_lift).trans (hkey b z)
  have hCPeq : (⟨ULift.up (Discrete.mk ((τ b z).fst.as)), ULift.up (Discrete.mk (Wv b z ≫ x)),
        (τ b z).iso ≪≫ eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b z))) ≪≫
          (ξrestr (Wv b z)).symm⟩ :
        CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor) =
      (⟨ULift.up (Discrete.mk ((L ≫ pullback.fst tgt x) ≫ src)),
        ULift.up (Discrete.mk ((L ≫ pullback.fst tgt x) ≫ tgt)),
        isoP (L ≫ pullback.fst tgt x)⟩ :
        CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor) :=
    hkey'.symm.trans (hisoP _)
  have hwkey : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj hfsteq.symm) ≫
        (isoP (L ≫ pullback.fst tgt x)).hom =
      ((τ b z).iso ≪≫ eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b z))) ≪≫
          (ξrestr (Wv b z)).symm).hom ≫
        eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
          (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
            ((htgt b z).symm.trans (congrArg (fun q : b.unop ⟶ P => q ≫ tgt) hfst_lift.symm)))) := by
    have hwraw := (eqToHom hCPeq).w
    erw [Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_fst,
      Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_snd,
      CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map] at hwraw
    have e1 : (congrArg CategoricalPullback.fst hCPeq) = hfsteq.symm := proof_irrel _ _
    have e2 : (congrArg CategoricalPullback.snd hCPeq) =
        congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
          ((htgt b z).symm.trans (congrArg (fun q : b.unop ⟶ P => q ≫ tgt) hfst_lift.symm)) :=
      proof_irrel _ _
    rw [e1, e2] at hwraw
    exact hwraw
  have hξw : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
        (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
          (congrArg (fun q : b.unop ⟶ X => q ≫ x) hsnd_lift.symm))) ≫
        (ξrestr (L ≫ pullback.snd tgt x)).hom =
      (ξrestr (Wv b z)).hom ≫ eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
        (congrArg (fun q : b.unop ⟶ T => ULift.up (Discrete.mk q))
          (congrArg (fun q : b.unop ⟶ X => q ≫ f) hsnd_lift.symm))) := by
    have hCPξw : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t (Wv b z).op).obj
          (⟨ULift.up (Discrete.mk x), ULift.up (Discrete.mk f), ξ⟩ :
            CategoricalPullback (a0.app ⟨op X⟩).toFunctor (t.app ⟨op X⟩).toFunctor)) =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t (L ≫ pullback.snd tgt x).op).obj
          (⟨ULift.up (Discrete.mk x), ULift.up (Discrete.mk f), ξ⟩ :
            CategoricalPullback (a0.app ⟨op X⟩).toFunctor (t.app ⟨op X⟩).toFunctor)) :=
      congrArg (fun u : b.unop ⟶ X => (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u.op).obj
        (⟨ULift.up (Discrete.mk x), ULift.up (Discrete.mk f), ξ⟩ :
          CategoricalPullback (a0.app ⟨op X⟩).toFunctor (t.app ⟨op X⟩).toFunctor)) hsnd_lift.symm
    have hwraw := (eqToHom hCPξw).w
    erw [Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_fst,
      Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_snd,
      CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map] at hwraw
    have e1 : (congrArg CategoricalPullback.fst hCPξw) =
        congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
          (congrArg (fun q : b.unop ⟶ X => q ≫ x) hsnd_lift.symm) := proof_irrel _ _
    have e2 : (congrArg CategoricalPullback.snd hCPξw) =
        congrArg (fun q : b.unop ⟶ T => ULift.up (Discrete.mk q))
          (congrArg (fun q : b.unop ⟶ X => q ≫ f) hsnd_lift.symm) := proof_irrel _ _
    rw [e1, e2] at hwraw
    rw [hξ_def (L ≫ pullback.snd tgt x), hξ_def (Wv b z)]
    exact hwraw
  have hcOf_hom : ((τ b z).iso ≪≫ eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
        (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b z))) ≪≫
        (ξrestr (Wv b z)).symm).hom =
      (τ b z).iso.hom ≫ eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
        (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b z))) ≫
        (ξrestr (Wv b z)).inv := rfl
  have hisoP_eq : (isoP (L ≫ pullback.fst tgt x)).hom =
      eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj hfsteq) ≫
        ((τ b z).iso.hom ≫ eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b z))) ≫
          (ξrestr (Wv b z)).inv) ≫
        eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
          (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
            ((htgt b z).symm.trans (congrArg (fun q : b.unop ⟶ P => q ≫ tgt) hfst_lift.symm)))) := by
    have h := congrArg (fun φ => eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj hfsteq) ≫ φ) hwkey
    rw [hcOf_hom] at h
    have e : (congrArg (a0.app ⟨b⟩).toFunctor.obj hfsteq).trans
        (congrArg (a0.app ⟨b⟩).toFunctor.obj hfsteq.symm) = Eq.refl _ := proof_irrel _ _
    have h2 : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj hfsteq) ≫
        (eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj hfsteq.symm) ≫
          (isoP (L ≫ pullback.fst tgt x)).hom) =
        (isoP (L ≫ pullback.fst tgt x)).hom := by
      rw [← Category.assoc, eqToHom_trans, e, eqToHom_refl, Category.id_comp]
    rw [h2] at h
    exact h
  have hmid0 : (ξrestr (Wv b z)).inv ≫
        eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
          (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
            ((htgt b z).symm.trans (congrArg (fun q : b.unop ⟶ P => q ≫ tgt) hfst_lift.symm)))) ≫
        eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
            (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
              rw [Category.assoc, Category.assoc, pullback.condition]))) ≫
        (ξrestr (L ≫ pullback.snd tgt x)).hom =
      eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
        (congrArg (fun q : b.unop ⟶ T => ULift.up (Discrete.mk q))
          (congrArg (fun q : b.unop ⟶ X => q ≫ f) hsnd_lift.symm))) := by
    have eA : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
          (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
            ((htgt b z).symm.trans (congrArg (fun q : b.unop ⟶ P => q ≫ tgt) hfst_lift.symm)))) ≫
        eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
            (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
              rw [Category.assoc, Category.assoc, pullback.condition]))) =
        eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
          (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
            (congrArg (fun q : b.unop ⟶ X => q ≫ x) hsnd_lift.symm))) := by
      rw [eqToHom_trans]
    calc (ξrestr (Wv b z)).inv ≫
          eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
            (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
              ((htgt b z).symm.trans (congrArg (fun q : b.unop ⟶ P => q ≫ tgt) hfst_lift.symm)))) ≫
          eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
            (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
              (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
                rw [Category.assoc, Category.assoc, pullback.condition]))) ≫
          (ξrestr (L ≫ pullback.snd tgt x)).hom
        = (ξrestr (Wv b z)).inv ≫ ((eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
            (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
              ((htgt b z).symm.trans (congrArg (fun q : b.unop ⟶ P => q ≫ tgt) hfst_lift.symm)))) ≫
            eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
                  rw [Category.assoc, Category.assoc, pullback.condition])))) ≫
            (ξrestr (L ≫ pullback.snd tgt x)).hom) :=
          congrArg ((ξrestr (Wv b z)).inv ≫ ·) (Category.assoc _ _ _).symm
      _ = (ξrestr (Wv b z)).inv ≫
            (eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
                (congrArg (fun q : b.unop ⟶ X => q ≫ x) hsnd_lift.symm))) ≫
              (ξrestr (L ≫ pullback.snd tgt x)).hom) :=
          congrArg ((ξrestr (Wv b z)).inv ≫ ·) (congrArg (· ≫ (ξrestr (L ≫ pullback.snd tgt x)).hom) eA)
      _ = (ξrestr (Wv b z)).inv ≫ ((ξrestr (Wv b z)).hom ≫
            eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
              (congrArg (fun q : b.unop ⟶ T => ULift.up (Discrete.mk q))
                (congrArg (fun q : b.unop ⟶ X => q ≫ f) hsnd_lift.symm)))) :=
          congrArg ((ξrestr (Wv b z)).inv ≫ ·) hξw
      _ = eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
            (congrArg (fun q : b.unop ⟶ T => ULift.up (Discrete.mk q))
              (congrArg (fun q : b.unop ⟶ X => q ≫ f) hsnd_lift.symm))) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hmid : ∀ {Z : W0.toSchPseudofunctor.obj ⟨b⟩}
      (h : (t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((L ≫ pullback.snd tgt x) ≫ f))) ⟶ Z),
      (ξrestr (Wv b z)).inv ≫
        eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
          (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
            ((htgt b z).symm.trans (congrArg (fun q : b.unop ⟶ P => q ≫ tgt) hfst_lift.symm)))) ≫
        eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
            (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
              rw [Category.assoc, Category.assoc, pullback.condition]))) ≫
        (ξrestr (L ≫ pullback.snd tgt x)).hom ≫ h =
      eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
        (congrArg (fun q : b.unop ⟶ T => ULift.up (Discrete.mk q))
          (congrArg (fun q : b.unop ⟶ X => q ≫ f) hsnd_lift.symm))) ≫ h := by
    intro Z h
    calc (ξrestr (Wv b z)).inv ≫
          eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
            (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
              ((htgt b z).symm.trans (congrArg (fun q : b.unop ⟶ P => q ≫ tgt) hfst_lift.symm)))) ≫
          eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
            (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
              (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
                rw [Category.assoc, Category.assoc, pullback.condition]))) ≫
          (ξrestr (L ≫ pullback.snd tgt x)).hom ≫ h
        = ((ξrestr (Wv b z)).inv ≫
            eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun q : b.unop ⟶ U' => ULift.up (Discrete.mk q))
                ((htgt b z).symm.trans (congrArg (fun q : b.unop ⟶ P => q ≫ tgt) hfst_lift.symm)))) ≫
            eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
                  rw [Category.assoc, Category.assoc, pullback.condition]))) ≫
            (ξrestr (L ≫ pullback.snd tgt x)).hom) ≫ h := by
          simp only [Category.assoc]
      _ = eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
            (congrArg (fun q : b.unop ⟶ T => ULift.up (Discrete.mk q))
              (congrArg (fun q : b.unop ⟶ X => q ≫ f) hsnd_lift.symm))) ≫ h :=
          congrArg (· ≫ h) hmid0
  have eT : eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
        (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of b z))) ≫
      eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
        (congrArg (fun q : b.unop ⟶ T => ULift.up (Discrete.mk q))
          (congrArg (fun q : b.unop ⟶ X => q ≫ f) hsnd_lift.symm))) ≫
      eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj hsndeq) = 𝟙 _ := by
    rw [eqToHom_trans, eqToHom_trans]; exact eqToHom_refl _ _
  have hw : (a0.app ⟨b⟩).toFunctor.map (eqToHom hfsteq) ≫ (τ b z).iso.hom =
      (isoP (L ≫ pullback.fst tgt x) ≪≫
        eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj
          (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
            (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
              rw [Category.assoc, Category.assoc, pullback.condition]))) ≪≫
        ξrestr (L ≫ pullback.snd tgt x)).hom ≫
        (t.app ⟨b⟩).toFunctor.map (eqToHom hsndeq) := by
    have hisoT_hom : (isoP (L ≫ pullback.fst tgt x) ≪≫
          eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj
            (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
              (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
                rw [Category.assoc, Category.assoc, pullback.condition]))) ≪≫
          ξrestr (L ≫ pullback.snd tgt x)).hom =
        (isoP (L ≫ pullback.fst tgt x)).hom ≫
          eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
            (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
              (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
                rw [Category.assoc, Category.assoc, pullback.condition]))) ≫
          (ξrestr (L ≫ pullback.snd tgt x)).hom := rfl
    calc (a0.app ⟨b⟩).toFunctor.map (eqToHom hfsteq) ≫ (τ b z).iso.hom
        = eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj hfsteq) ≫ (τ b z).iso.hom :=
          congrArg (· ≫ _) (CategoryTheory.eqToHom_map _ _)
      _ = (isoP (L ≫ pullback.fst tgt x) ≪≫
            eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
                  rw [Category.assoc, Category.assoc, pullback.condition]))) ≪≫
            ξrestr (L ≫ pullback.snd tgt x)).hom ≫
            (t.app ⟨b⟩).toFunctor.map (eqToHom hsndeq) := by
          rw [hisoT_hom, hisoP_eq]
          simp only [Category.assoc]
          rw [hmid]
          have hmap_t : (t.app ⟨b⟩).toFunctor.map (eqToHom hsndeq) =
              eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj hsndeq) :=
            CategoryTheory.eqToHom_map _ _
          rw [hmap_t, eT]
          exact congrArg (fun φ => eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj hfsteq) ≫ φ)
            (Category.comp_id (τ b z).iso.hom).symm
  have hCP : toP (⟨Discrete.mk ((L ≫ pullback.fst tgt x) ≫ src),
        Discrete.mk ((L ≫ pullback.snd tgt x) ≫ f),
        isoP (L ≫ pullback.fst tgt x) ≪≫
          eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj
            (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
              (show ((L ≫ pullback.fst tgt x) ≫ tgt) = ((L ≫ pullback.snd tgt x) ≫ x) from by
                rw [Category.assoc, Category.assoc, pullback.condition]))) ≪≫
          ξrestr (L ≫ pullback.snd tgt x)⟩ :
        (schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t).obj b) =
      toP (τ b z) :=
    categoricalPullbackULift_eq_of_hom ⟨eqToHom hfsteq, eqToHom hsndeq, hw⟩
  exact congrArg ofP hCP

/-- Over a trivialising fppf cover, the pullback of the projection from the presheaf
of triples along each member of the cover is represented by the base change of `P`
along `GP.target`, which is flat and locally of finite presentation over the member
and has a section. Auxiliary step for
`finite_inertia_slice_quotient_stack_representable_triples`. -/
private theorem triplesCoverAux (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (hGPtflat : Flat GP.target) (hGPtlfp : LocallyOfFinitePresentation GP.target)
    (W0 : StackInGroupoids.{u}) (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hsource : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (htarget : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (hlocalT : ∃ (ι : Type u) (Xι : ι → Scheme.{u}) (fι : ∀ i, Xι i ⟶ T),
      Sieve.ofArrows Xι fι ∈ Scheme.fppfTopology T ∧
      ∀ i, ∃ (x : Xι i ⟶ U'), Nonempty
        ((a0.app ⟨op (Xι i)⟩).toFunctor.obj ⟨⟨x⟩⟩ ≅
          (t.app ⟨op (Xι i)⟩).toFunctor.obj ⟨⟨fι i⟩⟩)) :
    ∃ (ι : Type u) (Xι : ι → Scheme.{u}) (fι : ∀ i, Xι i ⟶ T),
      Sieve.ofArrows Xι fι ∈ Scheme.fppfTopology T ∧
      ∀ i, ∃ (Q : Scheme.{u}) (r : Q ⟶ Xι i)
        (a : yoneda.obj Q ⟶ schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t),
        IsPullback a (yoneda.map r)
          { app _ := TypeCat.ofHom fun x => x.snd.as, naturality _ _ _ := rfl }
          (yoneda.map (fι i)) ∧ Flat r ∧ LocallyOfFinitePresentation r ∧
          ∃ sec : Xι i ⟶ Q, sec ≫ r = 𝟙 (Xι i) := by
  let S : SchemePresheaf.{u} :=
    schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t
  let q : S ⟶ yoneda.obj T :=
    { app _ := TypeCat.ofHom fun x => x.snd.as
      naturality _ _ _ := rfl }
  let toP : ∀ {b : Scheme.{u}ᵒᵖ}, S.obj b →
      CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun p => ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
  let ofP : ∀ {b : Scheme.{u}ᵒᵖ},
      CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor → S.obj b :=
    fun c => ⟨c.fst.down, c.snd.down, c.iso⟩
  have hsub : ∀ {A : Type u} {x y : ULift.{u + 1} (Discrete A)} (a b : x ⟶ y), a = b :=
    fun a b => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) a b
  · obtain ⟨ι, Xι, fι, hcover, htriv⟩ := hlocalT
    choose xι hxι using htriv
    let ξι : ∀ i, (a0.app ⟨op (Xι i)⟩).toFunctor.obj (ULift.up (Discrete.mk (xι i))) ≅
      (t.app ⟨op (Xι i)⟩).toFunctor.obj (ULift.up (Discrete.mk (fι i))) :=
      fun i => Classical.choice (hxι i)
    have hobjOf_point : ∀ {b : Scheme.{u}ᵒᵖ}
        (c : CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor),
        R0rep.objOf (R0rep.pointOf c) = c := by
      intro b c
      obtain ⟨e⟩ := (R0rep.pointOf_eq_iff).1 (R0rep.pointOf_objOf (R0rep.pointOf c)).symm
      exact (categoricalPullbackULift_eq_of_hom e.hom).symm
    have htoBase_point : ∀ {b : Scheme.{u}ᵒᵖ}
        (c : CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor),
        R0rep.toBase.app b (R0rep.pointOf c) = c.snd.down.as := by
      intro b c
      rw [SpaceRep.toBase_app, hobjOf_point c]; rfl
    have htoSource_point : ∀ {b : Scheme.{u}ᵒᵖ}
        (c : CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor),
        R0rep.toSource.app b (R0rep.pointOf c) = c.fst.down.as := by
      intro b c
      have h : (R0rep.equiv b).obj
          (show ULift.{u + 1} (Discrete (R0rep.space.obj b)) from ⟨⟨R0rep.pointOf c⟩⟩) = c :=
        hobjOf_point c
      rw [SpaceRep.toSource_app, h]; rfl
    have hfstε : ∀ {B : Scheme.{u}} (p : B ⟶ P),
        (R0rep.objOf (ε.hom.app (op B) p)).fst =
          ULift.up (Discrete.mk (p ≫ GP.source)) := by
      intro B p
      have hdown : (R0rep.objOf (ε.hom.app (op B) p)).fst.down.as = p ≫ GP.source := by
        have h1 : R0rep.toSource.app (op B) (ε.hom.app (op B) p) = p ≫ GP.source :=
          congrArg (fun φ : yoneda.obj P ⟶ yoneda.obj U' => φ.app (op B) p) hsource
        have h2 : R0rep.toSource.app (op B) (ε.hom.app (op B) p) =
            (R0rep.objOf (ε.hom.app (op B) p)).fst.down.as := by
          rw [SpaceRep.toSource_app]; rfl
        exact h2.symm.trans h1
      exact congrArg ULift.up (Discrete.ext hdown)
    have hsndε : ∀ {B : Scheme.{u}} (p : B ⟶ P),
        (R0rep.objOf (ε.hom.app (op B) p)).snd =
          ULift.up (Discrete.mk (p ≫ GP.target)) := by
      intro B p
      have hdown : (R0rep.objOf (ε.hom.app (op B) p)).snd.down.as = p ≫ GP.target := by
        have h1 : R0rep.toBase.app (op B) (ε.hom.app (op B) p) = p ≫ GP.target :=
          congrArg (fun φ : yoneda.obj P ⟶ yoneda.obj U' => φ.app (op B) p) htarget
        have h2 : R0rep.toBase.app (op B) (ε.hom.app (op B) p) =
            (R0rep.objOf (ε.hom.app (op B) p)).snd.down.as := by
          rw [SpaceRep.toBase_app]; rfl
        exact h2.symm.trans h1
      exact congrArg ULift.up (Discrete.ext hdown)
    let isoP : ∀ {B : Scheme.{u}} (p : B ⟶ P),
        (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (p ≫ GP.source))) ≅
          (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (p ≫ GP.target))) :=
      fun {B} p =>
        eqToIso (congrArg (a0.app ⟨op B⟩).toFunctor.obj (hfstε p).symm) ≪≫
          (R0rep.objOf (ε.hom.app (op B) p)).iso ≪≫
          eqToIso (congrArg (a0.app ⟨op B⟩).toFunctor.obj (hsndε p))
    have hCPε : ∀ {B : Scheme.{u}} (p : B ⟶ P),
        R0rep.objOf (ε.hom.app (op B) p) =
          (⟨ULift.up (Discrete.mk (p ≫ GP.source)),
            ULift.up (Discrete.mk (p ≫ GP.target)), isoP p⟩ :
            CategoricalPullback (a0.app ⟨op B⟩).toFunctor (a0.app ⟨op B⟩).toFunctor) := by
      intro B p
      apply categoricalPullbackULift_eq_of_hom
      refine ⟨eqToHom (hfstε p), eqToHom (hsndε p), ?_⟩
      have e1 : (a0.app ⟨op B⟩).toFunctor.map (eqToHom (hfstε p)) =
          eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj (hfstε p)) :=
        CategoryTheory.eqToHom_map _ _
      have e2 : (a0.app ⟨op B⟩).toFunctor.map (eqToHom (hsndε p)) =
          eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj (hsndε p)) :=
        CategoryTheory.eqToHom_map _ _
      calc (a0.app ⟨op B⟩).toFunctor.map (eqToHom (hfstε p)) ≫ (isoP p).hom
          = eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj (hfstε p)) ≫
            eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj (hfstε p).symm) ≫
            (R0rep.objOf (ε.hom.app (op B) p)).iso.hom ≫
            eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj (hsndε p)) :=
          congrArg (· ≫ (isoP p).hom) e1
        _ = (R0rep.objOf (ε.hom.app (op B) p)).iso.hom ≫
            eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj (hsndε p)) := by
          rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        _ = (R0rep.objOf (ε.hom.app (op B) p)).iso.hom ≫
            (a0.app ⟨op B⟩).toFunctor.map (eqToHom (hsndε p)) :=
          congrArg ((R0rep.objOf (ε.hom.app (op B) p)).iso.hom ≫ ·) e2.symm
    have hobjOf_ε_restrict : ∀ {B B' : Scheme.{u}} (φ : B' ⟶ B) (p : B ⟶ P),
        R0rep.objOf (ε.hom.app (op B') (φ ≫ p)) =
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 φ.op).obj
            (R0rep.objOf (ε.hom.app (op B) p)) := by
      intro B B' φ p
      have hpoint : R0rep.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 φ.op).obj
          (R0rep.objOf (ε.hom.app (op B) p))) = ε.hom.app (op B') (φ ≫ p) := by
        rw [SpaceRep.pointOf_restrict, SpaceRep.pointOf_objOf]
        exact (NatTrans.naturality_apply ε.hom φ.op p).symm
      have h := hobjOf_point ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 φ.op).obj
        (R0rep.objOf (ε.hom.app (op B) p)))
      rw [hpoint] at h
      exact h
    have hisoP_map : ∀ {B B' : Scheme.{u}} (φ : B' ⟶ B) (p : B ⟶ P),
        (⟨ULift.up (Discrete.mk ((φ ≫ p) ≫ GP.source)),
          ULift.up (Discrete.mk ((φ ≫ p) ≫ GP.target)), isoP (φ ≫ p)⟩ :
          CategoricalPullback (a0.app ⟨op B'⟩).toFunctor (a0.app ⟨op B'⟩).toFunctor) =
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 φ.op).obj
            ⟨ULift.up (Discrete.mk (p ≫ GP.source)),
              ULift.up (Discrete.mk (p ≫ GP.target)), isoP p⟩ := by
      intro B B' φ p
      calc _ = R0rep.objOf (ε.hom.app (op B') (φ ≫ p)) := (hCPε (φ ≫ p)).symm
        _ = (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 φ.op).obj
            (R0rep.objOf (ε.hom.app (op B) p)) := hobjOf_ε_restrict φ p
        _ = (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 φ.op).obj
            ⟨ULift.up (Discrete.mk (p ≫ GP.source)),
              ULift.up (Discrete.mk (p ≫ GP.target)), isoP p⟩ :=
          congrArg _ (hCPε p)
    have hisoP_hom_map : ∀ {B B' : Scheme.{u}} (φ : B' ⟶ B) (p : B ⟶ P),
        (a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (p ≫ GP.source))) ≫
          (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map (isoP p).hom ≫
          (a0.naturality φ.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk (p ≫ GP.target))) =
          (isoP (φ ≫ p)).hom := by
      intro B B' φ p
      have hw := (eqToHom (hisoP_map φ p)).w
      have hf1 : (eqToHom (hisoP_map φ p)).fst = 𝟙 _ := hsub _ _
      have hf2 : (eqToHom (hisoP_map φ p)).snd = 𝟙 _ := hsub _ _
      erw [hf1, hf2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id] at hw
      exact hw
    refine ⟨ι, Xι, fι, hcover, fun i => ?_⟩
    let ξrestr : ∀ {B : Scheme.{u}} (w : B ⟶ Xι i),
        (a0.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ xι i))) ≅
          (t.app ⟨op B⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ fι i))) :=
      fun {B} w => ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t w.op).obj
        (⟨ULift.up (Discrete.mk (xι i)), ULift.up (Discrete.mk (fι i)), ξι i⟩ :
          CategoricalPullback (a0.app ⟨op (Xι i)⟩).toFunctor
            (t.app ⟨op (Xι i)⟩).toFunctor)).iso
    have htargetQ : ∀ {B : Scheme.{u}} (pp : B ⟶ pullback GP.target (xι i)),
        (pp ≫ pullback.fst GP.target (xι i)) ≫ GP.target =
          (pp ≫ pullback.snd GP.target (xι i)) ≫ xι i := by
      intro B pp
      rw [Category.assoc, Category.assoc, pullback.condition]
    have hξ_map : ∀ {B B' : Scheme.{u}} (φ : B' ⟶ B) (w : B ⟶ Xι i),
        (⟨ULift.up (Discrete.mk ((φ ≫ w) ≫ xι i)),
          ULift.up (Discrete.mk ((φ ≫ w) ≫ fι i)), ξrestr (φ ≫ w)⟩ :
          CategoricalPullback (a0.app ⟨op B'⟩).toFunctor (t.app ⟨op B'⟩).toFunctor) =
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t φ.op).obj
            ⟨ULift.up (Discrete.mk (w ≫ xι i)),
              ULift.up (Discrete.mk (w ≫ fι i)), ξrestr w⟩ := by
      intro B B' φ w
      exact categoricalPullbackULift_eq_of_hom
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} a0 t w.op φ.op
          (φ ≫ w).op rfl).hom.app
          (⟨ULift.up (Discrete.mk (xι i)), ULift.up (Discrete.mk (fι i)), ξι i⟩ :
            CategoricalPullback (a0.app ⟨op (Xι i)⟩).toFunctor
              (t.app ⟨op (Xι i)⟩).toFunctor))
    have hξ_hom_map : ∀ {B B' : Scheme.{u}} (φ : B' ⟶ B) (w : B ⟶ Xι i),
        (a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (w ≫ xι i))) ≫
          (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map (ξrestr w).hom ≫
          (t.naturality φ.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk (w ≫ fι i))) =
          (ξrestr (φ ≫ w)).hom := by
      intro B B' φ w
      have hw := (eqToHom (hξ_map φ w)).w
      have hf1 : (eqToHom (hξ_map φ w)).fst = 𝟙 _ := hsub _ _
      have hf2 : (eqToHom (hξ_map φ w)).snd = 𝟙 _ := hsub _ _
      erw [hf1, hf2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id] at hw
      exact hw
    have hA2 : ∀ {B B' : Scheme.{u}} (φ : B' ⟶ B)
        (pp : B ⟶ pullback GP.target (xι i)),
        (a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.target))) ≫
          (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map
            (eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
              (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp)))) ≫
          (a0.naturality φ.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i))) =
          eqToHom (congrArg (a0.app ⟨op B'⟩).toFunctor.obj
            (congrArg (fun u : B' ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ (φ ≫ pp)))) := by
      intro B B' φ pp
      have hnat := (a0.naturality φ.op.toLoc).hom.toNatTrans.naturality
        (eqToHom (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp)))
      have c1 : (((schemeStack U').toSchPseudofunctor.map φ.op.toLoc).toFunctor ⋙
            (a0.app ⟨op B'⟩).toFunctor).map
          (eqToHom (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) =
          (a0.app ⟨op B'⟩).toFunctor.map
            (((schemeStack U').toSchPseudofunctor.map φ.op.toLoc).toFunctor.map
              (eqToHom (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u))
                (htargetQ pp)))) :=
        CategoryTheory.Functor.comp_map _ _ _
      have e1 : ((schemeStack U').toSchPseudofunctor.map φ.op.toLoc).toFunctor.map
            (eqToHom (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) =
          eqToHom (congrArg ((schemeStack U').toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
            (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) :=
        CategoryTheory.eqToHom_map _ _
      have e2 : (a0.app ⟨op B'⟩).toFunctor.map
            (eqToHom (congrArg ((schemeStack U').toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
              (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp)))) =
          eqToHom (congrArg (a0.app ⟨op B'⟩).toFunctor.obj
            (congrArg ((schemeStack U').toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
              (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp)))) :=
        CategoryTheory.eqToHom_map _ _
      have c2 : ((a0.app ⟨op B⟩).toFunctor ⋙
            (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor).map
          (eqToHom (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) =
          (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map
            ((a0.app ⟨op B⟩).toFunctor.map
              (eqToHom (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u))
                (htargetQ pp)))) :=
        CategoryTheory.Functor.comp_map _ _ _
      have e3 : (a0.app ⟨op B⟩).toFunctor.map
            (eqToHom (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) =
          eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
            (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) :=
        CategoryTheory.eqToHom_map _ _
      erw [c1, e1, e2, c2, e3] at hnat
      have h1 : (a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.target))) ≫
          (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map
            (eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
              (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp)))) =
          eqToHom (congrArg (a0.app ⟨op B'⟩).toFunctor.obj
            (congrArg (fun u : B' ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ (φ ≫ pp)))) ≫
          (a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i))) :=
        hnat.symm
      have hhm : (a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i))) ≫
          (a0.naturality φ.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i))) =
          𝟙 _ :=
        ((Cat.Hom.toNatIso (a0.naturality φ.op.toLoc)).app _).hom_inv_id
      have s0 : (a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.target))) ≫
          (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map
            (eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
              (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp)))) ≫
          (a0.naturality φ.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i))) =
          ((a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.target))) ≫
          (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map
            (eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
              (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))))) ≫
          (a0.naturality φ.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i))) :=
        (Category.assoc _ _ _).symm
      have s1 : ((a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.target))) ≫
          (W0.toSchPseudofunctor.map φ.op.toLoc).toFunctor.map
            (eqToHom (congrArg (a0.app ⟨op B⟩).toFunctor.obj
              (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))))) ≫
          (a0.naturality φ.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i))) =
          (eqToHom (congrArg (a0.app ⟨op B'⟩).toFunctor.obj
            (congrArg (fun u : B' ⟶ U' => ULift.up (Discrete.mk u))
              (htargetQ (φ ≫ pp)))) ≫
          (a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i)))) ≫
          (a0.naturality φ.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i))) :=
        congrArg (· ≫ _) h1
      have s2 : (eqToHom (congrArg (a0.app ⟨op B'⟩).toFunctor.obj
            (congrArg (fun u : B' ⟶ U' => ULift.up (Discrete.mk u))
              (htargetQ (φ ≫ pp)))) ≫
          (a0.naturality φ.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i)))) ≫
          (a0.naturality φ.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ xι i))) =
          eqToHom (congrArg (a0.app ⟨op B'⟩).toFunctor.obj
            (congrArg (fun u : B' ⟶ U' => ULift.up (Discrete.mk u))
              (htargetQ (φ ≫ pp)))) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hhm).trans (Category.comp_id _))
      exact s0.trans (s1.trans s2)
    let isoT : ∀ {B : Scheme.{u}} (pp : B ⟶ pullback GP.target (xι i)),
        (a0.app ⟨op B⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.source))) ≅
          (t.app ⟨op B⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ fι i))) :=
      fun {B} pp =>
        isoP (pp ≫ pullback.fst GP.target (xι i)) ≪≫
          eqToIso (congrArg (a0.app ⟨op B⟩).toFunctor.obj
            (congrArg (fun u : B ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) ≪≫
          ξrestr (pp ≫ pullback.snd GP.target (xι i))
    let aι : yoneda.obj (pullback GP.target (xι i)) ⟶ S :=
      { app b := TypeCat.ofHom fun pp =>
          (⟨Discrete.mk ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.source),
            Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ fι i), isoT pp⟩ : S.obj b)
        naturality := by
          intro b b' v
          obtain ⟨B⟩ := b
          obtain ⟨B'⟩ := b'
          ext pp
          exact aiotaNaturalityAux isoP ξrestr htargetQ isoT (fun pp => rfl) hisoP_hom_map hA2
            hξ_hom_map v pp }
    have hs_of : ∀ (s : PullbackCone q (yoneda.map (fι i))) (b : Scheme.{u}ᵒᵖ)
        (z : s.pt.obj b), (s.fst.app b z).snd.as = (s.snd.app b z) ≫ fι i :=
      fun s b z => congrArg (fun φ : s.pt ⟶ yoneda.obj T => φ.app b z) s.condition
    let cOf : ∀ (s : PullbackCone q (yoneda.map (fι i))) (b : Scheme.{u}ᵒᵖ),
        s.pt.obj b → CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor :=
      fun s b z =>
        ⟨ULift.up (Discrete.mk ((s.fst.app b z).fst.as)),
          ULift.up (Discrete.mk ((s.snd.app b z) ≫ xι i)),
          (s.fst.app b z).iso ≪≫
            eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u)) (hs_of s b z))) ≪≫
            (ξrestr (s.snd.app b z)).symm⟩
    have hyε : ∀ (s : PullbackCone q (yoneda.map (fι i))) (b : Scheme.{u}ᵒᵖ)
        (z : s.pt.obj b),
        ε.hom.app b (ε.inv.app b (R0rep.pointOf (cOf s b z))) =
          R0rep.pointOf (cOf s b z) :=
      fun s b z => congrArg
        (fun φ : R0rep.space ⟶ R0rep.space => φ.app b (R0rep.pointOf (cOf s b z)))
        ε.inv_hom_id
    have hpp_target : ∀ (s : PullbackCone q (yoneda.map (fι i))) (b : Scheme.{u}ᵒᵖ)
        (z : s.pt.obj b),
        (ε.inv.app b (R0rep.pointOf (cOf s b z))) ≫ GP.target =
          (s.snd.app b z) ≫ xι i := by
      intro s b z
      have h1 : R0rep.toBase.app b
            (ε.hom.app b (ε.inv.app b (R0rep.pointOf (cOf s b z)))) =
          (ε.inv.app b (R0rep.pointOf (cOf s b z))) ≫ GP.target :=
        congrArg (fun φ : yoneda.obj P ⟶ yoneda.obj U' =>
          φ.app b (ε.inv.app b (R0rep.pointOf (cOf s b z)))) htarget
      have h2 : R0rep.toBase.app b
            (ε.hom.app b (ε.inv.app b (R0rep.pointOf (cOf s b z)))) =
          (s.snd.app b z) ≫ xι i :=
        (congrArg (fun y => R0rep.toBase.app b y) (hyε s b z)).trans
          (htoBase_point (cOf s b z))
      exact h1.symm.trans h2
    have hpp_source : ∀ (s : PullbackCone q (yoneda.map (fι i))) (b : Scheme.{u}ᵒᵖ)
        (z : s.pt.obj b),
        (ε.inv.app b (R0rep.pointOf (cOf s b z))) ≫ GP.source =
          (s.fst.app b z).fst.as := by
      intro s b z
      have h1 : R0rep.toSource.app b
            (ε.hom.app b (ε.inv.app b (R0rep.pointOf (cOf s b z)))) =
          (ε.inv.app b (R0rep.pointOf (cOf s b z))) ≫ GP.source :=
        congrArg (fun φ : yoneda.obj P ⟶ yoneda.obj U' =>
          φ.app b (ε.inv.app b (R0rep.pointOf (cOf s b z)))) hsource
      have h2 : R0rep.toSource.app b
            (ε.hom.app b (ε.inv.app b (R0rep.pointOf (cOf s b z)))) =
          (s.fst.app b z).fst.as :=
        (congrArg (fun y => R0rep.toSource.app b y) (hyε s b z)).trans
          (htoSource_point (cOf s b z))
      exact h1.symm.trans h2
    have hcOf_map : ∀ (s : PullbackCone q (yoneda.map (fι i))) {b b' : Scheme.{u}ᵒᵖ}
        (v : b ⟶ b') (z : s.pt.obj b),
        cOf s b' (s.pt.map v z) =
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v).obj (cOf s b z) :=
      fun s => cOfMapAux (ξι i) ξrestr (fun w => rfl) hξ_hom_map s.pt
        (fun b z => s.fst.app b z) (fun b z => s.snd.app b z)
        (fun v z => NatTrans.naturality_apply s.fst v z)
        (fun v z => NatTrans.naturality_apply s.snd v z)
        (fun b z => hs_of s b z)
    let liftObj : ∀ (s : PullbackCone q (yoneda.map (fι i))) (b : Scheme.{u}ᵒᵖ),
        s.pt.obj b → (yoneda.obj (pullback GP.target (xι i))).obj b :=
      fun s b z => pullback.lift (ε.inv.app b (R0rep.pointOf (cOf s b z)))
        (s.snd.app b z) (hpp_target s b z)
    let liftNT : ∀ s : PullbackCone q (yoneda.map (fι i)),
        s.pt ⟶ yoneda.obj (pullback GP.target (xι i)) :=
      fun s =>
        { app b := TypeCat.ofHom (liftObj s b)
          naturality := by
            intro b b' v
            obtain ⟨B⟩ := b
            obtain ⟨B'⟩ := b'
            ext z
            show pullback.lift (ε.inv.app (op B') (R0rep.pointOf (cOf s (op B') (s.pt.map v z))))
                  (s.snd.app (op B') (s.pt.map v z)) (hpp_target s (op B') (s.pt.map v z)) =
                v.unop ≫ pullback.lift (ε.inv.app (op B) (R0rep.pointOf (cOf s (op B) z)))
                  (s.snd.app (op B) z) (hpp_target s (op B) z)
            apply pullback.hom_ext
            · simp only [pullback.lift_fst, Category.assoc]
              have key : ε.hom.app (op B')
                  (ε.inv.app (op B') (R0rep.pointOf (cOf s (op B') (s.pt.map v z)))) =
                  ε.hom.app (op B')
                    (v.unop ≫ ε.inv.app (op B) (R0rep.pointOf (cOf s (op B) z))) := by
                have hstep : ε.hom.app (op B')
                    (ε.inv.app (op B') (R0rep.pointOf (cOf s (op B') (s.pt.map v z)))) =
                    R0rep.space.map v
                      (ε.hom.app (op B) (ε.inv.app (op B) (R0rep.pointOf (cOf s (op B) z)))) := by
                  rw [hyε, hcOf_map s v z, SpaceRep.pointOf_restrict, hyε]
                exact hstep.trans (NatTrans.naturality_apply ε.hom v
                  (ε.inv.app (op B) (R0rep.pointOf (cOf s (op B) z)))).symm
              exact (congrArg (fun φ : yoneda.obj P ⟶ yoneda.obj P =>
                  φ.app (op B') (ε.inv.app (op B') (R0rep.pointOf (cOf s (op B') (s.pt.map v z)))))
                ε.hom_inv_id).symm.trans
                ((congrArg (ε.inv.app (op B')) key).trans
                  (congrArg (fun φ : yoneda.obj P ⟶ yoneda.obj P =>
                    φ.app (op B') (v.unop ≫ ε.inv.app (op B) (R0rep.pointOf (cOf s (op B) z))))
                    ε.hom_inv_id))
            · simp only [pullback.lift_snd, Category.assoc]
              exact NatTrans.naturality_apply s.snd v z }

    refine ⟨pullback GP.target (xι i), pullback.snd GP.target (xι i), aι, ?_, ?_, ?_, ?_⟩
    · refine IsPullback.mk' ?_ ?_ ?_
      · ext bb pp
        rfl
      · intro W φ φ' h1 h2
        ext b z
        set pp := φ.app b z with hpp_def
        set pp' := φ'.app b z with hpp'_def
        have h2app : pp ≫ pullback.snd GP.target (xι i) =
            pp' ≫ pullback.snd GP.target (xι i) :=
          congrArg (fun ψ => ψ.app b z) h2
        have h1app : aι.app b pp = aι.app b pp' := congrArg (fun ψ => ψ.app b z) h1
        have hs_eq : ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.source) =
            ((pp' ≫ pullback.fst GP.target (xι i)) ≫ GP.source) :=
          congrArg (fun τ : S.obj b => τ.fst.as) h1app
        have ht_eq : ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.target) =
            ((pp' ≫ pullback.fst GP.target (xι i)) ≫ GP.target) :=
          (htargetQ pp).trans
            ((congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app).trans (htargetQ pp').symm)
        have hξw : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app))) ≫
              (ξrestr (pp' ≫ pullback.snd GP.target (xι i))).hom =
            (ξrestr (pp ≫ pullback.snd GP.target (xι i))).hom ≫
              eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app))) := by
          have hCPξw : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t
                (pp ≫ pullback.snd GP.target (xι i)).op).obj
                (⟨ULift.up (Discrete.mk (xι i)), ULift.up (Discrete.mk (fι i)), ξι i⟩ :
                  CategoricalPullback (a0.app ⟨op (Xι i)⟩).toFunctor
                    (t.app ⟨op (Xι i)⟩).toFunctor)) =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t
                (pp' ≫ pullback.snd GP.target (xι i)).op).obj
                (⟨ULift.up (Discrete.mk (xι i)), ULift.up (Discrete.mk (fι i)), ξι i⟩ :
                  CategoricalPullback (a0.app ⟨op (Xι i)⟩).toFunctor
                    (t.app ⟨op (Xι i)⟩).toFunctor)) :=
            congrArg (fun u : b.unop ⟶ Xι i =>
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u.op).obj
                (⟨ULift.up (Discrete.mk (xι i)), ULift.up (Discrete.mk (fι i)), ξι i⟩ :
                  CategoricalPullback (a0.app ⟨op (Xι i)⟩).toFunctor
                    (t.app ⟨op (Xι i)⟩).toFunctor)) h2app
          have hwraw := (eqToHom hCPξw).w
          erw [Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_fst,
            Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_snd,
            CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map] at hwraw
          have e1 : (congrArg CategoricalPullback.fst hCPξw) =
              congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app) := proof_irrel _ _
          have e2 : (congrArg CategoricalPullback.snd hCPξw) =
              congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app) := proof_irrel _ _
          rw [e1, e2] at hwraw
          exact hwraw
        have hξhom' : (ξrestr (pp' ≫ pullback.snd GP.target (xι i))).hom =
            eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app.symm))) ≫
              (ξrestr (pp ≫ pullback.snd GP.target (xι i))).hom ≫
              eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app))) := by
          have h := congrArg (fun φ => eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app.symm))) ≫ φ) hξw
          have eAA : (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app.symm))).trans
              (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app))) = Eq.refl _ :=
            proof_irrel _ _
          rw [← Category.assoc, eqToHom_trans, eAA, eqToHom_refl, Category.id_comp] at h
          exact h
        have hisoTpp : (isoT pp).hom =
            (isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) ≫
              (ξrestr (pp ≫ pullback.snd GP.target (xι i))).hom := rfl
        have hisoTpp' : (isoT pp').hom =
            (isoP (pp' ≫ pullback.fst GP.target (xι i))).hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp'))) ≫
              (ξrestr (pp' ≫ pullback.snd GP.target (xι i))).hom := rfl
        have hCPeq : toP (aι.app b pp) = toP (aι.app b pp') := congrArg toP h1app
        have hwraw2 : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) hs_eq)) ≫
              (isoP (pp' ≫ pullback.fst GP.target (xι i))).hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp'))) ≫
              (ξrestr (pp' ≫ pullback.snd GP.target (xι i))).hom =
            ((isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) ≫
              (ξrestr (pp ≫ pullback.snd GP.target (xι i))).hom) ≫
              eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app))) := by
          have hr := (eqToHom hCPeq).w
          erw [Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_fst,
            Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_snd,
            CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map] at hr
          have e1 : (congrArg CategoricalPullback.fst hCPeq) =
              congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) hs_eq :=
            proof_irrel _ _
          have e2 : (congrArg CategoricalPullback.snd hCPeq) =
              congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app) := proof_irrel _ _
          rw [e1, e2] at hr
          erw [hisoTpp, hisoTpp'] at hr
          exact hr
        have hw3 : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) hs_eq)) ≫
              (isoP (pp' ≫ pullback.fst GP.target (xι i))).hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp'))) ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app.symm))) ≫
              (ξrestr (pp ≫ pullback.snd GP.target (xι i))).hom ≫
              eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app))) =
            ((isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) ≫
              (ξrestr (pp ≫ pullback.snd GP.target (xι i))).hom) ≫
              eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app))) := by
          rw [hξhom'] at hwraw2
          exact hwraw2
        have eTg : ∀ {Z : W0.toSchPseudofunctor.obj ⟨b⟩}
            (h : (t.app ⟨b⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((pp ≫ pullback.snd GP.target (xι i)) ≫ fι i))) ⟶ Z),
            eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app))) ≫
              eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app.symm))) ≫ h = h := by
          intro Z h
          have e : (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app))).trans
              (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app.symm))) = Eq.refl _ :=
            proof_irrel _ _
          rw [← Category.assoc, eqToHom_trans, e, eqToHom_refl, Category.id_comp]
        have hw4 : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) hs_eq)) ≫
              (isoP (pp' ≫ pullback.fst GP.target (xι i))).hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp'))) ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app.symm))) =
            (isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) := by
          calc eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) hs_eq)) ≫
                (isoP (pp' ≫ pullback.fst GP.target (xι i))).hom ≫
                eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                  (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp'))) ≫
                eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                  (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                    (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app.symm)))
              = (eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) hs_eq)) ≫
                  (isoP (pp' ≫ pullback.fst GP.target (xι i))).hom ≫
                  eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp'))) ≫
                  eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                      (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app.symm))) ≫
                  (ξrestr (pp ≫ pullback.snd GP.target (xι i))).hom ≫
                  eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                      (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app)))) ≫
                  eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                      (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app.symm))) ≫
                  (ξrestr (pp ≫ pullback.snd GP.target (xι i))).inv := by
                simp only [Category.assoc]
                rw [eTg, Iso.hom_inv_id, Category.comp_id]
            _ = (((isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫
                  eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) ≫
                  (ξrestr (pp ≫ pullback.snd GP.target (xι i))).hom) ≫
                  eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                      (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app)))) ≫
                  eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                      (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app.symm))) ≫
                  (ξrestr (pp ≫ pullback.snd GP.target (xι i))).inv :=
                congrArg (fun φ => φ ≫
                  eqToHom (congrArg (t.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ T => ULift.up (Discrete.mk u))
                      (congrArg (fun u : b.unop ⟶ Xι i => u ≫ fι i) h2app.symm))) ≫
                  (ξrestr (pp ≫ pullback.snd GP.target (xι i))).inv) hw3
            _ = (isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫
                  eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) := by
                simp only [Category.assoc]
                rw [eTg, Iso.hom_inv_id, Category.comp_id]
        have hw : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
              (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) hs_eq)) ≫
              (isoP (pp' ≫ pullback.fst GP.target (xι i))).hom =
            (isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) ht_eq)) := by
          have eIns : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp'))) ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app.symm))) ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  ((congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app).trans
                    (htargetQ pp').symm))) = 𝟙 _ := by
            have e1 : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                  (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                    (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app.symm))) ≫
                eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                  (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                    ((congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app).trans
                      (htargetQ pp').symm))) =
                eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                  (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                    (htargetQ pp').symm)) := by
              rw [eqToHom_trans]
            rw [e1, eqToHom_trans]; exact eqToHom_refl _ _
          have eES : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp))) ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  ((congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app).trans
                    (htargetQ pp').symm))) =
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) ht_eq)) := by
            rw [eqToHom_trans]
          calc eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) hs_eq)) ≫
                (isoP (pp' ≫ pullback.fst GP.target (xι i))).hom
              = (eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) hs_eq)) ≫
                  (isoP (pp' ≫ pullback.fst GP.target (xι i))).hom ≫
                  eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp'))) ≫
                  eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                      (congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app.symm)))) ≫
                  eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                      ((congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app).trans
                        (htargetQ pp').symm))) := by
                simp only [Category.assoc, eIns, Category.comp_id]
            _ = ((isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫
                  eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) (htargetQ pp)))) ≫
                  eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                      ((congrArg (fun u : b.unop ⟶ Xι i => u ≫ xι i) h2app).trans
                        (htargetQ pp').symm))) :=
                congrArg (· ≫ _) hw4
            _ = (isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫
                  eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj
                    (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u)) ht_eq)) :=
                (Category.assoc _ _ _).trans
                  (congrArg ((isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫ ·) eES)
        have hw' : (a0.app ⟨op b.unop⟩).toFunctor.map
              (eqToHom (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                ((Eq.refl ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.source)).trans
                  hs_eq.symm.symm))) ≫
              (isoP (pp' ≫ pullback.fst GP.target (xι i))).hom =
            (isoP (pp ≫ pullback.fst GP.target (xι i))).hom ≫
              (a0.app ⟨op b.unop⟩).toFunctor.map
                (eqToHom (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  ((htargetQ pp).trans
                    ((htargetQ pp').trans (congrArg (· ≫ xι i) h2app.symm)).symm))) := by
          have em1 : (a0.app ⟨op b.unop⟩).toFunctor.map
                (eqToHom (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  ((Eq.refl ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.source)).trans
                    hs_eq.symm.symm))) =
              eqToHom (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  ((Eq.refl ((pp ≫ pullback.fst GP.target (xι i)) ≫ GP.source)).trans
                    hs_eq.symm.symm))) :=
            CategoryTheory.eqToHom_map _ _
          have em2 : (a0.app ⟨op b.unop⟩).toFunctor.map
                (eqToHom (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  ((htargetQ pp).trans
                    ((htargetQ pp').trans (congrArg (· ≫ xι i) h2app.symm)).symm))) =
              eqToHom (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj
                (congrArg (fun u : b.unop ⟶ U' => ULift.up (Discrete.mk u))
                  ((htargetQ pp).trans
                    ((htargetQ pp').trans (congrArg (· ≫ xι i) h2app.symm)).symm))) :=
            CategoryTheory.eqToHom_map _ _
          rw [em1, em2]
          exact hw
        apply pullback.hom_ext
        · exact isoPInjAux isoP hCPε rfl hs_eq.symm (htargetQ pp)
            ((htargetQ pp').trans (congrArg (· ≫ xι i) h2app.symm)) hw'
        · exact h2app
      · intro W a b hab
        let s : PullbackCone q (yoneda.map (fι i)) := PullbackCone.mk a b hab
        refine ⟨liftNT s, ?_, ?_⟩
        · ext bb z
          show aι.app bb (liftObj s bb z) = a.app bb z
          exact aiotaLiftAux (ξι i) ξrestr (fun w => rfl) isoP hCPε s.pt
            (fun bb z => s.fst.app bb z) (fun bb z => s.snd.app bb z)
            (fun bb z => ε.inv.app bb (R0rep.pointOf (cOf s bb z)))
            (fun bb z => hs_of s bb z) (fun bb z => hpp_source s bb z)
            (fun bb z => hpp_target s bb z)
            (fun bb z => (congrArg R0rep.objOf (hyε s bb z)).trans
              (hobjOf_point (cOf s bb z))) bb z
        · ext bb z
          show liftObj s bb z ≫ pullback.snd GP.target (xι i) = b.app bb z
          exact pullback.lift_snd _ _ _
    · haveI := hGPtflat
      infer_instance
    · haveI := hGPtlfp
      infer_instance
    · exact ⟨pullback.lift (xι i ≫ GP.unit) (𝟙 (Xι i))
        (by simp [Category.assoc, GP.unit_target]), pullback.lift_snd _ _ _⟩
/-- Step of `finite_inertia_slice_quotient_stack_representable`: for every scheme `T` and
every object `t` of `W0` over `T`, the presheaf of triples `u`, `s`, and an isomorphism
`a0(u) ≅ t(s)` in `W0` carries the comparison equivalence to the categorical pullback of
`a0` and `t` (with its compatibility under restriction, but without the algebraic-space
property), is an fppf sheaf, and its pullbacks along the covering family trivialising
`t` are represented by the schemes obtained from `P` by base change along the target of
`GP`, which are flat and locally of finite presentation over the members of the cover
and have sections (the unit of `GP`). -/
@[blueprint "finite_inertia_slice_quotient_stack_representable_triples"]
theorem finiteInertia_sliceQuotientStackRepresentableTriples (U' P : Scheme.{u})
    (GP : AffineSchemeGroupoid U' P)
    (hGPsflat : Flat GP.source) (hGPtflat : Flat GP.target)
    (hGPslfp : LocallyOfFinitePresentation GP.source)
    (hGPtlfp : LocallyOfFinitePresentation GP.target)
    (W0 : StackInGroupoids.{u}) (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hsource : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (htarget : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (hmatch : SpaceRepGroupoidMatch R0rep ε GP)
    (hlocal : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor),
      ∃ (ι : Type u) (Xι : ι → Scheme.{u}) (fι : ∀ i, Xι i ⟶ T),
        Sieve.ofArrows Xι fι ∈ Scheme.fppfTopology T ∧
        ∀ i, ∃ (x : Xι i ⟶ U'), Nonempty
          ((a0.app ⟨op (Xι i)⟩).toFunctor.obj ⟨⟨x⟩⟩ ≅
            (t.app ⟨op (Xι i)⟩).toFunctor.obj ⟨⟨fι i⟩⟩)) :
    ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor),
      ∃ (S : SchemePresheaf.{u})
        (equiv : ∀ b : Scheme.{u}ᵒᵖ,
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S).obj ⟨b⟩ ⥤
            CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
        (isEquiv : ∀ b, (equiv b).IsEquivalence)
        (nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S).map v.toLoc).toFunctor ⋙
              equiv b' ≅
            equiv b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v)
        (q : S ⟶ yoneda.obj T),
        (∀ (b : Scheme.{u}ᵒᵖ) (x : S.obj b),
          q.app b x = CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj T) b
            ((equiv b).obj (show ULift.{u + 1} (Discrete (S.obj b)) from ⟨⟨x⟩⟩)).snd) ∧
        Presheaf.IsSheaf Scheme.fppfTopology S ∧
        ∃ (ι : Type u) (Xι : ι → Scheme.{u}) (fι : ∀ i, Xι i ⟶ T),
          Sieve.ofArrows Xι fι ∈ Scheme.fppfTopology T ∧
          ∀ i, ∃ (Q : Scheme.{u}) (r : Q ⟶ Xι i) (a : yoneda.obj Q ⟶ S),
            IsPullback a (yoneda.map r) q (yoneda.map (fι i)) ∧ Flat r ∧
              LocallyOfFinitePresentation r ∧
              ∃ sec : Xι i ⟶ Q, sec ≫ r = 𝟙 (Xι i) := by
  intro T t
  have hsub : ∀ {A : Type u} {x y : ULift.{u + 1} (Discrete A)} (a b : x ⟶ y), a = b :=
    fun a b => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) a b
  let S : SchemePresheaf.{u} :=
    schemePresheafTwoFibrePresheaf (yoneda.obj U') (yoneda.obj T) a0 t
  let toP : ∀ {b : Scheme.{u}ᵒᵖ}, S.obj b →
      CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun p => ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
  let ofP : ∀ {b : Scheme.{u}ᵒᵖ},
      CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor → S.obj b :=
    fun c => ⟨c.fst.down, c.snd.down, c.iso⟩
  have eq_of_hom : ∀ {b : Scheme.{u}ᵒᵖ}
      {c d : CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor},
      (c ⟶ d) → c = d :=
    fun k => categoricalPullbackULift_eq_of_hom k
  have toP_ofP : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      toP (ofP c) = c := fun c => by cases c; rfl
  have hmap : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : S.obj b),
      toP (S.map v x) = (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v).obj (toP x) :=
    fun v x => toP_ofP _
  have hmap' : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : S.obj b),
      toP (S.map v x) =
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).map v.toLoc).toFunctor.obj (toP x) :=
    fun v x => toP_ofP _
  let equiv : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S).obj ⟨b⟩ ⥤
        CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun b =>
      { obj p := ⟨ULift.up p.down.as.fst, ULift.up p.down.as.snd, p.down.as.iso⟩
        map {X Y} k := eqToHom (by
          have h : X.down.as = Y.down.as := hom_eq S k
          exact congrArg
            (fun x : S.obj b => (⟨ULift.up x.fst, ULift.up x.snd, x.iso⟩ :
              CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) h)
        map_id _ := by apply CategoricalPullback.hom_ext <;> exact hsub _ _
        map_comp _ _ := by apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
  have isEquiv : ∀ b, (equiv b).IsEquivalence := by
    intro b
    let invF : CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S).obj ⟨b⟩ :=
      { obj c := ULift.up (Discrete.mk (ofP c))
        map {c d} k := homOfEq S (by cases eq_of_hom k; rfl)
        map_id _ := hsub _ _
        map_comp _ _ := hsub _ _ }
    refine Functor.IsEquivalence.mk' invF ?_ ?_
    · exact NatIso.ofComponents
        (fun p => eqToIso (by
          cases p with | up d => cases d with | mk x => rfl))
        (fun {X Y} f => hsub _ _)
    · exact NatIso.ofComponents
        (fun c => eqToIso (by cases c; rfl))
        (fun {X Y} f => by apply CategoricalPullback.hom_ext <;> exact hsub _ _)
  have nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S).map v.toLoc).toFunctor ⋙
          equiv b' ≅
        equiv b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t v :=
    fun {b b'} v => NatIso.ofComponents
      (fun p => eqToIso (by
        cases p with | up d => cases d with | mk x => exact hmap v x))
      (fun {X Y} f => by apply CategoricalPullback.hom_ext <;> exact hsub _ _)
  let q : S ⟶ yoneda.obj T :=
    { app _ := TypeCat.ofHom fun x => x.snd.as
      naturality _ _ _ := rfl }
  refine ⟨S, equiv, isEquiv, nat, q, fun b x => rfl, ?_, ?_⟩
  · have : (schemeStack U').toSchPseudofunctor.IsStack Scheme.fppfTopology :=
      (schemeStack U').isStack
    have : W0.toSchPseudofunctor.IsStack Scheme.fppfTopology := W0.isStack
    have : (schemeStack T).toSchPseudofunctor.IsStack Scheme.fppfTopology :=
      (schemeStack T).isStack
    have : (TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).IsStack Scheme.fppfTopology :=
      twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology a0 t
    rw [isSheaf_iff_isSheaf_of_type]
    intro U R hR x hx
    have hEq : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).toDescentData
        (fun f : R.arrows.category => f.obj.hom)).IsEquivalence :=
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).isStackFor' R hR).isEquivalence
    let D : (TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).DescentData
        (fun f : R.arrows.category => f.obj.hom) :=
      { obj i := toP (x i.obj.hom i.property)
        hom Y _ i₁ i₂ f₁ f₂ hf₁ hf₂ := eqToHom (by
          have hc : S.map f₁.op (x i₁.obj.hom i₁.property) =
              S.map f₂.op (x i₂.obj.hom i₂.property) :=
            hx f₁ f₂ i₁.property i₂.property (hf₁.trans hf₂.symm)
          exact (hmap' f₁.op _).symm.trans ((congrArg toP hc).trans (hmap' f₂.op _)))
        pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
          apply CategoricalPullback.hom_ext <;> exact hsub _ _
        hom_self := fun _ _ _ _ _ => by
          apply CategoricalPullback.hom_ext <;> exact hsub _ _
        hom_comp := fun _ _ _ _ _ _ _ _ _ _ _ => by
          apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
    let c := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).toDescentData
      (fun f : R.arrows.category => f.obj.hom)).objPreimage D
    let α := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).toDescentData
      (fun f : R.arrows.category => f.obj.hom)).objObjPreimageIso D
    refine ⟨ofP c, ?_, ?_⟩
    · intro V f hf
      have hk := α.hom.hom (R.arrows.categoryMk f hf)
      have heq : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).map f.op.toLoc).toFunctor.obj c =
          toP (x f hf) := eq_of_hom hk
      have h1 : toP (S.map f.op (ofP c)) = toP (x f hf) := by
        erw [hmap', toP_ofP]
        exact heq
      exact congrArg ofP h1
    · intro t' ht'
      let φ : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).toDescentData
          (fun f : R.arrows.category => f.obj.hom)).obj (toP t') ⟶
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).toDescentData
          (fun f : R.arrows.category => f.obj.hom)).obj c :=
        { hom i := eqToHom (by
            have h1 : S.map i.obj.hom.op t' = x i.obj.hom i.property :=
              ht' i.obj.hom i.property
            have h2 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).map
                i.obj.hom.op.toLoc).toFunctor.obj c =
                toP (x i.obj.hom i.property) := eq_of_hom (α.hom.hom i)
            exact ((hmap' i.obj.hom.op t').symm.trans (congrArg toP h1)).trans h2.symm)
          comm := fun _ _ _ _ _ _ _ _ => by
            apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
      have hpre := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} a0 t).toDescentData
        (fun f : R.arrows.category => f.obj.hom)).preimage φ
      have heq : toP t' = c := eq_of_hom hpre
      exact congrArg ofP heq

  obtain ⟨ι, Xι, fι, hcover, hcov⟩ := triplesCoverAux U' P GP hGPtflat hGPtlfp W0 a0 R0rep ε
    hsource htarget T t (hlocal T t)
  exact ⟨ι, Xι, fι, hcover, hcov⟩

end HodgeAtoms.Stack
