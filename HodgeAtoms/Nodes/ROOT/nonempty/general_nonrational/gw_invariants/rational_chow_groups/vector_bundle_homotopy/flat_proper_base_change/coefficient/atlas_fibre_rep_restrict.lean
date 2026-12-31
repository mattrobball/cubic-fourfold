module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

private theorem fibreNatComp {U H : Scheme.{u}} (i : H ⟶ U)
    {W V : StackInGroupoids.{u}}
    (aU : StackInGroupoids.Hom (schemeStack U) W) (q : StackInGroupoids.Hom W V) :
    ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (hobj : (schemeStack H).toSchPseudofunctor.obj ⟨b⟩)
      (Y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩)
      (hsObj : ((HodgeAtoms.schemeStackMap i).app ⟨b⟩).toFunctor.obj hobj = Y),
      ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).naturality u.toLoc).hom.toNatTrans.app
          hobj =
        eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
          ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
              (Category.assoc u.unop hobj.down.as i)).trans
            (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
              hsObj))) ≫
          (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app Y) ≫
          eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
            (congrArg (((aU.vcomp q).app ⟨b⟩).toFunctor.obj) hsObj)).symm
 := by
  intro b b' u hobj Y hsObj
  have thinU : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) (α β : x ⟶ y), α = β :=
    fun b x y α β => by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  have htrans : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
      {F G : C ⥤ D} (α : F ⟶ G) {X Y : C} (h : X = Y),
      α.app X = F.map (eqToHom h) ≫ α.app Y ≫ eqToHom (congrArg G.obj h).symm := by
    intro C D _ _ F G α X Y h
    have hsq := α.naturality (eqToHom h)
    have hG : G.map (eqToHom h) = eqToHom (congrArg G.obj h) := eqToHom_map _ _
    rw [hG] at hsq
    calc α.app X = α.app X ≫ eqToHom (congrArg G.obj h) ≫
            eqToHom (congrArg G.obj h).symm := by
          simp
      _ = F.map (eqToHom h) ≫ α.app Y ≫ eqToHom (congrArg G.obj h).symm := by
          rw [← Category.assoc, ← hsq, Category.assoc]
  have hSSM : ((HodgeAtoms.schemeStackMap i).naturality u.toLoc).hom.toNatTrans.app hobj =
      eqToHom (congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
        (Category.assoc u.unop hobj.down.as i)) := thinU b' _ _ _ _
  have hsObj2 : (aU.app ⟨b⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap i).app ⟨b⟩).toFunctor.obj hobj) =
      (aU.app ⟨b⟩).toFunctor.obj Y := congrArg _ hsObj
  have c1 : ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).naturality
        u.toLoc).hom.toNatTrans.app hobj =
      (q.app ⟨b'⟩).toFunctor.map
          ((((HodgeAtoms.schemeStackMap i).vcomp aU).naturality
            u.toLoc).hom.toNatTrans.app hobj) ≫
        ((q.naturality u.toLoc).hom.toNatTrans.app
          ((((HodgeAtoms.schemeStackMap i).vcomp aU).app ⟨b⟩).toFunctor.obj hobj)) :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app
      ((HodgeAtoms.schemeStackMap i).vcomp aU) q u.toLoc hobj
  have c2 : (((HodgeAtoms.schemeStackMap i).vcomp aU).naturality
        u.toLoc).hom.toNatTrans.app hobj =
      (aU.app ⟨b'⟩).toFunctor.map
          (((HodgeAtoms.schemeStackMap i).naturality u.toLoc).hom.toNatTrans.app hobj) ≫
        ((aU.naturality u.toLoc).hom.toNatTrans.app
          (((HodgeAtoms.schemeStackMap i).app ⟨b⟩).toFunctor.obj hobj)) :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (HodgeAtoms.schemeStackMap i) aU u.toLoc hobj
  have c3 : ((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app Y =
      (q.app ⟨b'⟩).toFunctor.map ((aU.naturality u.toLoc).hom.toNatTrans.app Y) ≫
        ((q.naturality u.toLoc).hom.toNatTrans.app ((aU.app ⟨b⟩).toFunctor.obj Y)) :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app aU q u.toLoc Y
  have htA : (aU.naturality u.toLoc).hom.toNatTrans.app
        (((HodgeAtoms.schemeStackMap i).app ⟨b⟩).toFunctor.obj hobj) =
      (aU.app ⟨b'⟩).toFunctor.map
          ((((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor).map
            (eqToHom hsObj)) ≫
        (aU.naturality u.toLoc).hom.toNatTrans.app Y ≫
        eqToHom (congrArg ((W.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
          hsObj2).symm :=
    htrans ((aU.naturality u.toLoc).hom.toNatTrans) hsObj
  have htQ : (q.naturality u.toLoc).hom.toNatTrans.app
        ((aU.app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap i).app ⟨b⟩).toFunctor.obj hobj)) =
      (q.app ⟨b'⟩).toFunctor.map
          (((W.toSchPseudofunctor.map u.toLoc).toFunctor).map (eqToHom hsObj2)) ≫
        (q.naturality u.toLoc).hom.toNatTrans.app ((aU.app ⟨b⟩).toFunctor.obj Y) ≫
        eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
          (congrArg ((q.app ⟨b⟩).toFunctor.obj) hsObj2)).symm :=
    htrans ((q.naturality u.toLoc).hom.toNatTrans) hsObj2
  have eA1 : (q.app ⟨b'⟩).toFunctor.map
        ((aU.app ⟨b'⟩).toFunctor.map
          (eqToHom (congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
            (Category.assoc u.unop hobj.down.as i)))) =
      eqToHom (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((aU.app ⟨b'⟩).toFunctor.obj)
          (congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
            (Category.assoc u.unop hobj.down.as i)))) :=
    (congrArg _ (eqToHom_map _ _)).trans (eqToHom_map _ _)
  have eAmap : (q.app ⟨b'⟩).toFunctor.map
        ((aU.app ⟨b'⟩).toFunctor.map
          ((((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor).map
            (eqToHom hsObj))) =
      eqToHom (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((aU.app ⟨b'⟩).toFunctor.obj)
          (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
            hsObj))) :=
    ((congrArg (fun t => (q.app ⟨b'⟩).toFunctor.map
          ((aU.app ⟨b'⟩).toFunctor.map t)) (eqToHom_map _ _)).trans
      (congrArg (fun t => (q.app ⟨b'⟩).toFunctor.map t) (eqToHom_map _ _))).trans
      (eqToHom_map _ _)
  have eA4 : (q.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg ((W.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
          hsObj2).symm) =
      eqToHom (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((W.toSchPseudofunctor.map u.toLoc).toFunctor.obj) hsObj2).symm) :=
    eqToHom_map _ _
  have eQ1 : (q.app ⟨b'⟩).toFunctor.map
        (((W.toSchPseudofunctor.map u.toLoc).toFunctor).map (eqToHom hsObj2)) =
      eqToHom (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((W.toSchPseudofunctor.map u.toLoc).toFunctor.obj) hsObj2)) :=
    (congrArg _ (eqToHom_map _ _)).trans (eqToHom_map _ _)
  have s1 : (q.app ⟨b'⟩).toFunctor.map
        ((aU.app ⟨b'⟩).toFunctor.map
            (eqToHom (congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
              (Category.assoc u.unop hobj.down.as i))) ≫
          (aU.app ⟨b'⟩).toFunctor.map
            ((((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor).map
              (eqToHom hsObj)) ≫
          (aU.naturality u.toLoc).hom.toNatTrans.app Y ≫
          eqToHom (congrArg ((W.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
            hsObj2).symm) =
      (q.app ⟨b'⟩).toFunctor.map
          ((aU.app ⟨b'⟩).toFunctor.map
            (eqToHom (congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
              (Category.assoc u.unop hobj.down.as i)))) ≫
        (q.app ⟨b'⟩).toFunctor.map
          ((aU.app ⟨b'⟩).toFunctor.map
            ((((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor).map
              (eqToHom hsObj))) ≫
        (q.app ⟨b'⟩).toFunctor.map
          ((aU.naturality u.toLoc).hom.toNatTrans.app Y) ≫
        (q.app ⟨b'⟩).toFunctor.map
          (eqToHom (congrArg ((W.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
            hsObj2).symm) := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  have hprf : (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((aU.app ⟨b'⟩).toFunctor.obj)
          (congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
            (Category.assoc u.unop hobj.down.as i)))).trans
      (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((aU.app ⟨b'⟩).toFunctor.obj)
          (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
            hsObj))) =
      congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
        ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
            (Category.assoc u.unop hobj.down.as i)).trans
          (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
            hsObj)) := rfl
  have hE2 : eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
          (congrArg ((q.app ⟨b⟩).toFunctor.obj) hsObj2)).symm =
      eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
        (congrArg (((aU.vcomp q).app ⟨b⟩).toFunctor.obj) hsObj)).symm := rfl
  refine c1.trans ?_
  refine (congrArg (fun t => (q.app ⟨b'⟩).toFunctor.map t ≫ _) c2).trans ?_
  refine (congrArg (fun t => (q.app ⟨b'⟩).toFunctor.map
    ((aU.app ⟨b'⟩).toFunctor.map t ≫ _) ≫ _) hSSM).trans ?_
  refine (congrArg (fun t => (q.app ⟨b'⟩).toFunctor.map (_ ≫ t) ≫ _) htA).trans ?_
  refine (congrArg (fun t => _ ≫ t) htQ).trans ?_
  refine (congrArg (fun t => t ≫ _) s1).trans ?_
  refine (congrArg (fun t => (t ≫
      (q.app ⟨b'⟩).toFunctor.map
        ((aU.app ⟨b'⟩).toFunctor.map
          ((((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor).map
            (eqToHom hsObj))) ≫
      (q.app ⟨b'⟩).toFunctor.map ((aU.naturality u.toLoc).hom.toNatTrans.app Y) ≫
      (q.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg ((W.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
          hsObj2).symm)) ≫
      (q.app ⟨b'⟩).toFunctor.map
        (((W.toSchPseudofunctor.map u.toLoc).toFunctor).map (eqToHom hsObj2)) ≫
      (q.naturality u.toLoc).hom.toNatTrans.app ((aU.app ⟨b⟩).toFunctor.obj Y) ≫
      eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
        (congrArg ((q.app ⟨b⟩).toFunctor.obj) hsObj2)).symm) eA1).trans ?_
  refine (congrArg (fun t => (
      eqToHom (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((aU.app ⟨b'⟩).toFunctor.obj)
          (congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
            (Category.assoc u.unop hobj.down.as i)))) ≫ t ≫
      (q.app ⟨b'⟩).toFunctor.map ((aU.naturality u.toLoc).hom.toNatTrans.app Y) ≫
      (q.app ⟨b'⟩).toFunctor.map
        (eqToHom (congrArg ((W.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
          hsObj2).symm)) ≫
      (q.app ⟨b'⟩).toFunctor.map
        (((W.toSchPseudofunctor.map u.toLoc).toFunctor).map (eqToHom hsObj2)) ≫
      (q.naturality u.toLoc).hom.toNatTrans.app ((aU.app ⟨b⟩).toFunctor.obj Y) ≫
      eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
        (congrArg ((q.app ⟨b⟩).toFunctor.obj) hsObj2)).symm) eAmap).trans ?_
  refine (congrArg (fun t => (
      eqToHom (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((aU.app ⟨b'⟩).toFunctor.obj)
          (congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
            (Category.assoc u.unop hobj.down.as i)))) ≫
      eqToHom (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((aU.app ⟨b'⟩).toFunctor.obj)
          (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
            hsObj))) ≫
      (q.app ⟨b'⟩).toFunctor.map ((aU.naturality u.toLoc).hom.toNatTrans.app Y) ≫ t) ≫
      (q.app ⟨b'⟩).toFunctor.map
        (((W.toSchPseudofunctor.map u.toLoc).toFunctor).map (eqToHom hsObj2)) ≫
      (q.naturality u.toLoc).hom.toNatTrans.app ((aU.app ⟨b⟩).toFunctor.obj Y) ≫
      eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
        (congrArg ((q.app ⟨b⟩).toFunctor.obj) hsObj2)).symm) eA4).trans ?_
  refine (congrArg (fun t => (
      eqToHom (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((aU.app ⟨b'⟩).toFunctor.obj)
          (congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
            (Category.assoc u.unop hobj.down.as i)))) ≫
      eqToHom (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((aU.app ⟨b'⟩).toFunctor.obj)
          (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
            hsObj))) ≫
      (q.app ⟨b'⟩).toFunctor.map ((aU.naturality u.toLoc).hom.toNatTrans.app Y) ≫
      eqToHom (congrArg ((q.app ⟨b'⟩).toFunctor.obj)
        (congrArg ((W.toSchPseudofunctor.map u.toLoc).toFunctor.obj) hsObj2).symm)) ≫
      t ≫
      (q.naturality u.toLoc).hom.toNatTrans.app ((aU.app ⟨b⟩).toFunctor.obj Y) ≫
      eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
        (congrArg ((q.app ⟨b⟩).toFunctor.obj) hsObj2)).symm) eQ1).trans ?_
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [c3]
  refine (congrArg (· ≫ _) (congrArg eqToHom hprf)).trans ?_
  refine (congrArg (fun t => _ ≫ t) (Category.assoc _ _ _).symm).trans ?_
  exact congrArg (fun t => _ ≫ _ ≫ t) hE2

/-- A finite scheme representation of a fibre survives restricting the source
chart along an open immersion through which the representing scheme's source
projection factors, and the finite map from that scheme to `Spec F` is the
same morphism. Step of `atlas_fibre_rep_restrict`. -/
@[blueprint "atlas_fibre_rep_restrict_same_base"]
theorem atlasFibreRepRestrict_sameBase {F : Type u} [Field F]
    {U H : Scheme.{u}} (i : H ⟶ U) [IsOpenImmersion i]
    {W V : StackInGroupoids.{u}}
    (aU : StackInGroupoids.Hom (schemeStack U) W)
    (q : StackInGroupoids.Hom W V)
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V)
    (R : SpaceRep (aU.vcomp q) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space)
    (hfin : IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (τH : T ⟶ H) (hτ : τH ≫ i = yoneda.preimage (e.hom ≫ R.toSource)) :
    ∃ (R' : SpaceRep (((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q) rV)
      (e' : yoneda.obj T ≅ R'.space),
      IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) ∧
        e'.hom ≫ R'.toBase = e.hom ≫ R.toBase := by
  have hsrc : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      (R.objOf x).fst.down.as = (e.inv.app b x) ≫ τH ≫ i := by
    intro b x
    have hx : e.hom.app b (e.inv.app b x) = x :=
      CategoryTheory.Iso.inv_hom_id_app_apply e b x
    have h1 : R.toSource.app b x = (e.inv.app b x) ≫ τH ≫ i := by
      have h2 : (e.hom ≫ R.toSource).app b (e.inv.app b x) =
          (e.inv.app b x) ≫ τH ≫ i := by
        rw [← yoneda.map_preimage (e.hom ≫ R.toSource), ← hτ]
        exact (Category.assoc (e.inv.app b x) τH i).symm
      have h3 : (e.hom ≫ R.toSource).app b (e.inv.app b x) = R.toSource.app b x := by
        simp only [NatTrans.comp_app]
        exact congrArg (R.toSource.app b) hx
      exact h3.symm.trans h2
    rw [SpaceRep.toSource_app] at h1
    exact h1
  have hs : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      ((HodgeAtoms.schemeStackMap i).app ⟨b⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((e.inv.app b x) ≫ τH)) :
          (schemeStack H).toSchPseudofunctor.obj ⟨b⟩) = (R.objOf x).fst := by
    intro b x
    show ULift.up (Discrete.mk (((e.inv.app b x) ≫ τH) ≫ i)) = (R.objOf x).fst
    exact congrArg (fun m : b.unop ⟶ U => ULift.up (Discrete.mk m)) (hsrc b x).symm
  have hobjEq : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((e.inv.app b x) ≫ τH)) :
          (schemeStack H).toSchPseudofunctor.obj ⟨b⟩) =
        ((aU.vcomp q).app ⟨b⟩).toFunctor.obj (R.objOf x).fst := by
    intro b x
    change ((q.app ⟨b⟩).toFunctor.obj ((aU.app ⟨b⟩).toFunctor.obj
      (((HodgeAtoms.schemeStackMap i).app ⟨b⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((e.inv.app b x) ≫ τH)) :
          (schemeStack H).toSchPseudofunctor.obj ⟨b⟩)))) =
      ((q.app ⟨b⟩).toFunctor.obj ((aU.app ⟨b⟩).toFunctor.obj (R.objOf x).fst))
    rw [hs b x]
  let objOf' : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      CategoricalPullback
        ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b⟩).toFunctor
          (rV.app ⟨b⟩).toFunctor := fun b x =>
    ⟨ULift.up (Discrete.mk ((e.inv.app b x) ≫ τH)), (R.objOf x).snd,
      eqToIso (hobjEq b x) ≪≫ (R.objOf x).iso⟩
  have hobjOf'_fst : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      (objOf' b x).fst = (ULift.up (Discrete.mk ((e.inv.app b x) ≫ τH)) :
        (schemeStack H).toSchPseudofunctor.obj ⟨b⟩) := fun b x => rfl
  have hobjOf'_snd : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      (objOf' b x).snd = (R.objOf x).snd := fun b x => rfl
  have hobjOf'_iso : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      (objOf' b x).iso.hom = eqToHom (hobjEq b x) ≫ (R.objOf x).iso.hom :=
    fun b x => rfl
  have thinH : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : (schemeStack H).toSchPseudofunctor.obj ⟨b⟩) (α β : x ⟶ y), α = β :=
    fun b x y α β => by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj H).obj b)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj H).obj b)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  have thinSpec : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.obj ⟨b⟩)
      (α β : x ⟶ y), α = β :=
    fun b x y α β => by
      let x' : ULift.{u + 1}
          (Discrete ((yoneda.obj (Spec (CommRingCat.of F))).obj b)) := x
      let y' : ULift.{u + 1}
          (Discrete ((yoneda.obj (Spec (CommRingCat.of F))).obj b)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  have thinU : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) (α β : x ⟶ y), α = β :=
    fun b x y α β => by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  let equiv' : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ ⥤
        CategoricalPullback
          ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b⟩).toFunctor
            (rV.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun X => objOf' b X.down.as
      map := fun {X Y} k => by
        obtain rfl : X = Y := by
          rcases X with ⟨⟨x⟩⟩; rcases Y with ⟨⟨y⟩⟩
          exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k)
        exact 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun {X Y Z} k l => by
        obtain rfl : X = Y := by
          rcases X with ⟨⟨x⟩⟩; rcases Y with ⟨⟨y⟩⟩
          exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k)
        obtain rfl : X = Z := by
          rcases X with ⟨⟨x⟩⟩; rcases Z with ⟨⟨z⟩⟩
          exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom l)
        simp }
  have hequiv'_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (X : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩),
      (equiv' b).obj X = objOf' b X.down.as := fun b X => rfl
  have hfull : ∀ b : Scheme.{u}ᵒᵖ, (equiv' b).Full := by
    intro b
    refine ⟨fun {X Y} k => ?_⟩
    have hfst_morph : (e.inv.app b X.down.as) ≫ τH = (e.inv.app b Y.down.as) ≫ τH := by
      have h1 := hom_eq (yoneda.obj H) k.fst
      rw [hequiv'_obj b X, hequiv'_obj b Y, hobjOf'_fst, hobjOf'_fst] at h1
      exact h1
    have hsnd_morph : (R.objOf X.down.as).snd.down.as =
        (R.objOf Y.down.as).snd.down.as := by
      have h1 := hom_eq (yoneda.obj (Spec (CommRingCat.of F))) k.snd
      rw [hequiv'_obj b X, hequiv'_obj b Y, hobjOf'_snd, hobjOf'_snd] at h1
      exact h1
    have hfstObj : (R.objOf X.down.as).fst = (R.objOf Y.down.as).fst := by
      have hmorph : (R.objOf X.down.as).fst.down.as =
          (R.objOf Y.down.as).fst.down.as := by
        rw [hsrc b X.down.as, hsrc b Y.down.as]
        exact congrArg (· ≫ i) hfst_morph
      exact congrArg (fun m : b.unop ⟶ U => ULift.up (Discrete.mk m)) hmorph
    have hsndObj : (R.objOf X.down.as).snd = (R.objOf Y.down.as).snd :=
      congrArg (fun m : b.unop ⟶ Spec (CommRingCat.of F) =>
        ULift.up (Discrete.mk m)) hsnd_morph
    have hfst'Obj : (objOf' b X.down.as).fst = (objOf' b Y.down.as).fst :=
      (hobjOf'_fst b X.down.as).trans
        ((congrArg (fun m : b.unop ⟶ H => ULift.up (Discrete.mk m)) hfst_morph).trans
          (hobjOf'_fst b Y.down.as).symm)
    have hsnd'Obj : (objOf' b X.down.as).snd = (objOf' b Y.down.as).snd :=
      (hobjOf'_snd b X.down.as).trans (hsndObj.trans (hobjOf'_snd b Y.down.as).symm)
    let κ : (R.objOf X.down.as) ⟶ (R.objOf Y.down.as) :=
      ⟨eqToHom hfstObj, eqToHom hsndObj, by
        have hkfst : k.fst = eqToHom hfst'Obj := thinH b _ _ k.fst (eqToHom hfst'Obj)
        have hksnd : k.snd = eqToHom hsnd'Obj := thinSpec b _ _ k.snd (eqToHom hsnd'Obj)
        have kw := k.w
        rw [hkfst, hksnd, hobjOf'_iso, hobjOf'_iso] at kw
        apply (cancel_epi (eqToHom (hobjEq b X.down.as))).mp
        simp only [eqToHom_map, eqToHom_trans_assoc, Category.assoc] at kw ⊢
        exact kw⟩
    have hxy : X = Y := by
      have hpoint : R.pointOf (R.objOf X.down.as) = R.pointOf (R.objOf Y.down.as) := by
        rw [R.pointOf_eq_iff]
        have : IsGroupoid ((schemeStack U).toSchPseudofunctor.obj ⟨b⟩) :=
          (schemeStack U).isGroupoid b.unop
        have : IsGroupoid
            ((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.obj ⟨b⟩) :=
          (schemeStack (Spec (CommRingCat.of F))).isGroupoid b.unop
        have : IsGroupoid (V.toSchPseudofunctor.obj ⟨b⟩) := V.isGroupoid b.unop
        exact ⟨asIso κ⟩
      rw [R.pointOf_objOf, R.pointOf_objOf] at hpoint
      rcases X with ⟨⟨x'⟩⟩; rcases Y with ⟨⟨y'⟩⟩
      exact congrArg (fun z => ULift.up (Discrete.mk z)) hpoint
    obtain rfl : X = Y := hxy
    refine ⟨𝟙 X, ?_⟩
    rw [(equiv' b).map_id X]
    apply CategoricalPullback.hom_ext
    · exact thinH b _ _ _ _
    · exact thinSpec b _ _ _ _
  have hess : ∀ b : Scheme.{u}ᵒᵖ, (equiv' b).EssSurj := by
    intro b
    refine ⟨fun d' => ?_⟩
    let d : CategoricalPullback ((aU.vcomp q).app ⟨b⟩).toFunctor
        (rV.app ⟨b⟩).toFunctor :=
      ⟨((HodgeAtoms.schemeStackMap i).app ⟨b⟩).toFunctor.obj d'.fst, d'.snd, d'.iso⟩
    have hEqv : (R.equiv b).IsEquivalence := R.isEquivalence b
    have hEss : (R.equiv b).EssSurj := Functor.IsEquivalence.essSurj
    obtain ⟨X, ⟨δ⟩⟩ := Functor.EssSurj.mem_essImage (R.equiv b) d
    have hδfst : (R.objOf X.down.as).fst.down.as = d'.fst.down.as ≫ i := by
      have h1 := hom_eq (yoneda.obj U) δ.hom.fst
      exact h1
    have hfst_morph' : (e.inv.app b X.down.as) ≫ τH = d'.fst.down.as := by
      have h : ((e.inv.app b X.down.as) ≫ τH) ≫ i = d'.fst.down.as ≫ i :=
        (hsrc b X.down.as).symm.trans hδfst
      exact (cancel_mono i).1 h
    have hsnd_morph' : (R.objOf X.down.as).snd.down.as = d'.snd.down.as := by
      have h1 := hom_eq (yoneda.obj (Spec (CommRingCat.of F))) δ.hom.snd
      exact h1
    have hfst'Obj : (objOf' b X.down.as).fst = d'.fst :=
      (hobjOf'_fst b X.down.as).trans
        (congrArg (fun m : b.unop ⟶ H => ULift.up (Discrete.mk m)) hfst_morph')
    have hsnd'Obj : (objOf' b X.down.as).snd = d'.snd :=
      (hobjOf'_snd b X.down.as).trans
        (congrArg (fun m : b.unop ⟶ Spec (CommRingCat.of F) =>
          ULift.up (Discrete.mk m)) hsnd_morph')
    have hfstObjδ : (R.objOf X.down.as).fst = d.fst :=
      congrArg (fun m : b.unop ⟶ U => ULift.up (Discrete.mk m)) hδfst
    have hsndObjδ : (R.objOf X.down.as).snd = d.snd :=
      congrArg (fun m : b.unop ⟶ Spec (CommRingCat.of F) =>
        ULift.up (Discrete.mk m)) hsnd_morph'
    set Fq := ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b⟩).toFunctor with hFq
    set Ff := ((aU.vcomp q).app ⟨b⟩).toFunctor with hFf
    set Gg := (rV.app ⟨b⟩).toFunctor with hGg
    refine ⟨X, ⟨CategoricalPullback.mkIso (eqToIso hfst'Obj) (eqToIso hsnd'Obj) ?_⟩⟩
    have hδfst_eq : δ.hom.fst = eqToHom hfstObjδ := thinU b _ _ _ _
    have hδsnd_eq : δ.hom.snd = eqToHom hsndObjδ := thinSpec b _ _ _ _
    have hδw := δ.hom.w
    rw [hδfst_eq, hδsnd_eq] at hδw
    have e1 : Fq.map (eqToHom hfst'Obj) =
        eqToHom (congrArg Fq.obj hfst'Obj) := eqToHom_map _ _
    have e2 : Ff.map (eqToHom hfstObjδ) =
        eqToHom (congrArg Ff.obj hfstObjδ) := eqToHom_map _ _
    have e3 : congrArg Fq.obj hfst'Obj =
        (hobjEq b X.down.as).trans (congrArg Ff.obj hfstObjδ) := rfl
    have hmapF : Fq.map (eqToIso hfst'Obj).hom =
        eqToHom (hobjEq b X.down.as) ≫ Ff.map (eqToHom hfstObjδ) :=
      e1.trans ((congrArg eqToHom e3).trans
        ((eqToHom_trans (hobjEq b X.down.as) (congrArg Ff.obj hfstObjδ)).symm.trans
          (congrArg (fun t => eqToHom (hobjEq b X.down.as) ≫ t) e2.symm)))
    have hmapG : Gg.map (eqToIso hsnd'Obj).hom =
        Gg.map (eqToHom hsndObjδ) := rfl
    rw [hobjOf'_iso, hmapF, hmapG]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun t => eqToHom (hobjEq b X.down.as) ≫ t) hδw).trans
        (Category.assoc _ _ _).symm)
  have hisEquiv : ∀ b : Scheme.{u}ᵒᵖ, (equiv' b).IsEquivalence := by
    intro b
    have : (equiv' b).Faithful := ⟨fun _ => Discrete.hom_eq⟩
    have : (equiv' b).Full := hfull b
    have : (equiv' b).EssSurj := hess b
    exact {}
  have hnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor ⋙
          equiv' b' ≅
        equiv' b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q) rV u := by
    intro b b' u
    have hfstEq : ∀ (X : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩),
        (objOf' b' (R.space.map u X.down.as)).fst =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
            (((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q) rV u).obj
              (objOf' b X.down.as)).fst := by
      intro X
      have hinv : e.inv.app b' (R.space.map u X.down.as) =
          u.unop ≫ e.inv.app b X.down.as :=
        NatTrans.naturality_apply e.inv u X.down.as
      exact congrArg (fun m : b'.unop ⟶ H => ULift.up (Discrete.mk m)) (by
        show (e.inv.app b' (R.space.map u X.down.as)) ≫ τH =
          u.unop ≫ ((e.inv.app b X.down.as) ≫ τH)
        rw [hinv, Category.assoc])
    have hsndm : ∀ (X : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩),
        (R.objOf (R.space.map u X.down.as)).snd.down.as =
          u.unop ≫ (R.objOf X.down.as).snd.down.as :=
      fun X => hom_eq (yoneda.obj (Spec (CommRingCat.of F)))
        ((R.naturality u).hom.app X).snd
    have hsndEq : ∀ (X : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩),
        (objOf' b' (R.space.map u X.down.as)).snd =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
            (((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q) rV u).obj
              (objOf' b X.down.as)).snd :=
      fun X => congrArg
        (fun m : b'.unop ⟶ Spec (CommRingCat.of F) => ULift.up (Discrete.mk m)) (hsndm X)
    refine NatIso.ofComponents (fun X => asIso
      ⟨eqToHom (hfstEq X), eqToHom (hsndEq X), by
        have hsObj : ((HodgeAtoms.schemeStackMap i).app ⟨b⟩).toFunctor.obj
              (objOf' b X.down.as).fst = (R.objOf X.down.as).fst :=
          hs b X.down.as
        have hfstm : (R.objOf (R.space.map u X.down.as)).fst.down.as =
            u.unop ≫ (R.objOf X.down.as).fst.down.as :=
          hom_eq (yoneda.obj U) ((R.naturality u).hom.app X).fst
        have hδfstObj : (R.objOf (R.space.map u X.down.as)).fst =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (aU.vcomp q) rV u).obj
              (R.objOf X.down.as)).fst :=
          congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m)) hfstm
        have hδsndObj : (R.objOf (R.space.map u X.down.as)).snd =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (aU.vcomp q) rV u).obj
              (R.objOf X.down.as)).snd :=
          congrArg (fun m : b'.unop ⟶ Spec (CommRingCat.of F) =>
            ULift.up (Discrete.mk m)) (hsndm X)
        have hδfst_eq : ((R.naturality u).hom.app X).fst = eqToHom hδfstObj :=
          thinU b' _ _ _ _
        have hδsnd_eq : ((R.naturality u).hom.app X).snd = eqToHom hδsndObj :=
          thinSpec b' _ _ _ _
        have hmapIsoFR : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
              (aU.vcomp q) rV u).obj (R.objOf X.down.as)).iso).hom =
            (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
              (R.objOf X.down.as).fst) ≫
              ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (R.objOf X.down.as).iso.hom) ≫
              ((rV.naturality u.toLoc).inv.toNatTrans.app (R.objOf X.down.as).snd) :=
          TauCeti.Stack.twoFiberProduct.mapIso_hom (aU.vcomp q) rV u (R.objOf X.down.as)
        have hδW : ((aU.vcomp q).app ⟨b'⟩).toFunctor.map (eqToHom hδfstObj) ≫
              (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
                (R.objOf X.down.as).fst) ≫
              ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (R.objOf X.down.as).iso.hom) ≫
              ((rV.naturality u.toLoc).inv.toNatTrans.app (R.objOf X.down.as).snd) =
            (R.objOf (R.space.map u X.down.as)).iso.hom ≫
              (rV.app ⟨b'⟩).toFunctor.map (eqToHom hδsndObj) := by
          have h := ((R.naturality u).hom.app X).w
          rw [hδfst_eq, hδsnd_eq] at h
          exact (congrArg
            (fun t => ((aU.vcomp q).app ⟨b'⟩).toFunctor.map (eqToHom hδfstObj) ≫ t)
            hmapIsoFR).symm.trans h
        have hmapIso' : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
              (((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q) rV u).obj
                (objOf' b X.down.as)).iso).hom =
            (((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).naturality
                u.toLoc).hom.toNatTrans.app (objOf' b X.down.as).fst) ≫
              ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (objOf' b X.down.as).iso.hom) ≫
              ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd) :=
          TauCeti.Stack.twoFiberProduct.mapIso_hom _ _ _ _
        have hGmap : (rV.app ⟨b'⟩).toFunctor.map (eqToHom (hsndEq X)) =
            (rV.app ⟨b'⟩).toFunctor.map (eqToHom hδsndObj) := rfl
        have eA0 : ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b'⟩).toFunctor.map
              (eqToHom (hfstEq X)) =
            eqToHom (congrArg
              ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b'⟩).toFunctor.obj
                (hfstEq X)) := eqToHom_map _ _
        have cancel3 : eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
              (congrArg (((aU.vcomp q).app ⟨b⟩).toFunctor.obj) hsObj)).symm ≫
            eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
              (hobjEq b X.down.as)) = 𝟙 _ := by
          rw [eqToHom_trans]
          exact eqToHom_refl _ _
        have hprf2 : (congrArg
              ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b'⟩).toFunctor.obj
                (hfstEq X)).trans
            (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
              ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
                  (Category.assoc u.unop (objOf' b X.down.as).fst.down.as i)).trans
                (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                  hsObj))) =
            (hobjEq b' (R.space.map u X.down.as)).trans
              (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj) hδfstObj) := rfl
        have combo5 : eqToHom (congrArg
              ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b'⟩).toFunctor.obj
                (hfstEq X)) ≫
            eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
              ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
                  (Category.assoc u.unop (objOf' b X.down.as).fst.down.as i)).trans
                (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                  hsObj))) =
            eqToHom (hobjEq b' (R.space.map u X.down.as)) ≫
              eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj) hδfstObj) :=
          (eqToHom_trans _ _).trans
            ((congrArg eqToHom hprf2).trans (eqToHom_trans _ _).symm)
        have eFR : eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj) hδfstObj) =
            ((aU.vcomp q).app ⟨b'⟩).toFunctor.map (eqToHom hδfstObj) :=
          (eqToHom_map _ _).symm
        have hRinv : ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd) =
            ((rV.naturality u.toLoc).inv.toNatTrans.app (R.objOf X.down.as).snd) := rfl
        show ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b'⟩).toFunctor.map
              (eqToHom (hfstEq X)) ≫
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
                (((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q) rV u).obj
                  (objOf' b X.down.as)).iso.hom) =
            (objOf' b' (R.space.map u X.down.as)).iso.hom ≫
              (rV.app ⟨b'⟩).toFunctor.map (eqToHom (hsndEq X))
        rw [hmapIso', fibreNatComp i aU q u (objOf' b X.down.as).fst (R.objOf X.down.as).fst hsObj,
          hobjOf'_iso b X.down.as, hobjOf'_iso b' (R.space.map u X.down.as), hGmap]
        refine (congrArg (fun t =>
            ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b'⟩).toFunctor.map
                (eqToHom (hfstEq X)) ≫
              (eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
                ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
                    (Category.assoc u.unop (objOf' b X.down.as).fst.down.as i)).trans
                  (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                    hsObj))) ≫
              (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
                (R.objOf X.down.as).fst) ≫
              eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                (congrArg (((aU.vcomp q).app ⟨b⟩).toFunctor.obj) hsObj)).symm) ≫ t ≫
              ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd))
          (Functor.map_comp _ _ _)).trans ?_
        refine (congrArg (fun t =>
            ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b'⟩).toFunctor.map
                (eqToHom (hfstEq X)) ≫
              (eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
                ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
                    (Category.assoc u.unop (objOf' b X.down.as).fst.down.as i)).trans
                  (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                    hsObj))) ≫
              (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
                (R.objOf X.down.as).fst) ≫
              eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                (congrArg (((aU.vcomp q).app ⟨b⟩).toFunctor.obj) hsObj)).symm) ≫ (t ≫
              ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (R.objOf X.down.as).iso.hom)) ≫
              ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd))
          (eqToHom_map _ _)).trans ?_
        refine (congrArg (fun t =>
            ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b'⟩).toFunctor.map
                (eqToHom (hfstEq X)) ≫ t)
          (show (eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
                  ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
                      (Category.assoc u.unop (objOf' b X.down.as).fst.down.as i)).trans
                    (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                      hsObj))) ≫
                (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
                  (R.objOf X.down.as).fst) ≫
                eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                  (congrArg (((aU.vcomp q).app ⟨b⟩).toFunctor.obj) hsObj)).symm) ≫
              ((eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                  (hobjEq b X.down.as)) ≫
                ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (R.objOf X.down.as).iso.hom)) ≫
              ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd)) =
              eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
                  ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
                      (Category.assoc u.unop (objOf' b X.down.as).fst.down.as i)).trans
                    (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                      hsObj))) ≫
                (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
                  (R.objOf X.down.as).fst) ≫
                ((eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                    (congrArg (((aU.vcomp q).app ⟨b⟩).toFunctor.obj) hsObj)).symm ≫
                  eqToHom (congrArg ((V.toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                    (hobjEq b X.down.as))) ≫
                ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (R.objOf X.down.as).iso.hom)) ≫
              ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd) by
            simp only [Category.assoc])).trans ?_
        refine (congrArg (fun t =>
            ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b'⟩).toFunctor.map
                (eqToHom (hfstEq X)) ≫
              (eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
                ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
                    (Category.assoc u.unop (objOf' b X.down.as).fst.down.as i)).trans
                  (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                    hsObj))) ≫
              (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
                (R.objOf X.down.as).fst) ≫ (t ≫
                ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (R.objOf X.down.as).iso.hom)) ≫
              ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd)))
          cancel3).trans ?_
        refine (congrArg (fun t =>
            ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q).app ⟨b'⟩).toFunctor.map
                (eqToHom (hfstEq X)) ≫
              (eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
                ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
                    (Category.assoc u.unop (objOf' b X.down.as).fst.down.as i)).trans
                  (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                    hsObj))) ≫
              (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
                (R.objOf X.down.as).fst) ≫ t ≫
              ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd)))
          (Category.id_comp _)).trans ?_
        refine (congrArg (fun t => t ≫
            eqToHom (congrArg (((aU.vcomp q).app ⟨b'⟩).toFunctor.obj)
              ((congrArg (fun m : b'.unop ⟶ U => ULift.up (Discrete.mk m))
                  (Category.assoc u.unop (objOf' b X.down.as).fst.down.as i)).trans
                (congrArg (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj)
                  hsObj))) ≫
            (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
              (R.objOf X.down.as).fst) ≫
            ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
              (R.objOf X.down.as).iso.hom) ≫
            ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd))
          eA0).trans ?_
        refine ((Category.assoc _ _ _).symm.trans
          (congrArg (fun t => t ≫
            (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
              (R.objOf X.down.as).fst) ≫
            ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
              (R.objOf X.down.as).iso.hom) ≫
            ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd))
            combo5)).trans ?_
        refine ((Category.assoc _ _ _).trans
          (congrArg (fun t =>
            eqToHom (hobjEq b' (R.space.map u X.down.as)) ≫ t ≫
              (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
                (R.objOf X.down.as).fst) ≫
              ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (R.objOf X.down.as).iso.hom) ≫
              ((rV.naturality u.toLoc).inv.toNatTrans.app (objOf' b X.down.as).snd))
            eFR)).trans ?_
        refine (congrArg (fun t =>
            eqToHom (hobjEq b' (R.space.map u X.down.as)) ≫
              (((aU.vcomp q).app ⟨b'⟩).toFunctor.map (eqToHom hδfstObj)) ≫
              (((aU.vcomp q).naturality u.toLoc).hom.toNatTrans.app
                (R.objOf X.down.as).fst) ≫
              ((V.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (R.objOf X.down.as).iso.hom) ≫ t) hRinv).trans ?_
        exact (congrArg (fun t => eqToHom (hobjEq b' (R.space.map u X.down.as)) ≫ t)
          hδW).trans (Category.assoc _ _ _).symm⟩)
      (fun {X Y} k => ?_)
    apply CategoricalPullback.hom_ext
    · exact thinH b' _ _ _ _
    · exact thinSpec b' _ _ _ _
  let R' : SpaceRep (((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q) rV :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := equiv'
      isEquivalence := hisEquiv
      naturality := hnat }
  have hbase : R'.toBase = R.toBase := by
    ext b x
    show R'.toBase.app b x = R.toBase.app b x
    rw [SpaceRep.toBase_app, SpaceRep.toBase_app]
    rfl
  refine ⟨R', e, ?_, ?_⟩
  · rw [hbase]
    exact hfin
  · rw [hbase]

/-- A finite scheme representation of a fibre survives restricting the source
chart along an open immersion through which the representing scheme's source
projection (`SpaceRep.toSource`, the first projection of the space
representation `R` of the 2-fibre product) factors: the representing space of
the restricted fibre is the pullback of the original representing space along
the open immersion (`spaceRep_vcomp_of_representable`), and that pullback is
the representing scheme itself since its source projection lands in the open.
Finiteness is `AlgebraicGeometry.IsFinite` of the base projection
`SpaceRep.toBase` to `Spec F`, the same base map. Here `SpaceRep` is the
representation of a 2-fibre product by an algebraic space. Step of
`atlasOverCoarseOpen_exists`. -/
@[blueprint "atlas_fibre_rep_restrict"]
theorem atlasFibreRepRestrict {F : Type u} [Field F]
    {U H : Scheme.{u}} (i : H ⟶ U) [IsOpenImmersion i]
    {W V : StackInGroupoids.{u}}
    (aU : StackInGroupoids.Hom (schemeStack U) W)
    (q : StackInGroupoids.Hom W V)
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V)
    (R : SpaceRep (aU.vcomp q) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space)
    (hfin : IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (τH : T ⟶ H) (hτ : τH ≫ i = yoneda.preimage (e.hom ≫ R.toSource)) :
    ∃ (R' : SpaceRep (((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q) rV)
      (e' : yoneda.obj T ≅ R'.space),
      IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) := by
  obtain ⟨R', e', hfin, _⟩ :=
    atlasFibreRepRestrict_sameBase i aU q rV R T e hfin τH hτ
  exact ⟨R', e', hfin⟩

end HodgeAtoms.Stack
