module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Naturality step for the restricted representation: given the comparison isomorphisms
`θ` between `a` followed by `ι` and `o` followed by `a0`, natural in the scheme-stack
fibre and compatible with restriction along scheme morphisms, the isomorphisms `βOf`
coming from the representation `R0rep`, and the resulting isomorphisms `αOf` in `W`
whose image under `ι` is `θ ≪≫ βOf ≪≫ θ.symm`, restriction of `αOf` along `v` agrees
with `αOf` at the restricted point, modulo the associativity identifications of the
scheme-stack points. -/
@[blueprint "finite_inertia_slice_restricted_space_rep_nat"]
theorem finiteInertia_sliceRestrictedSpaceRep_nat (W0 W : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (U : Scheme.{u}) (o : U ⟶ U0)
    (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
    (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
    (hs : ε.hom ≫ R0rep.toSource = yoneda.map s)
    (ht : ε.hom ≫ R0rep.toBase = yoneda.map t)
    (ι : StackInGroupoids.Hom W W0)
    (a : StackInGroupoids.Hom (schemeStack U) W)
    (hff : ∀ T : Scheme.{u}, Nonempty (((ι.app ⟨op T⟩).toFunctor).FullyFaithful))
    (R : Scheme.{u}) (ρ : R ⟶ R0) (s' t' : R ⟶ U)
    (hρs : ρ ≫ s = s' ≫ o) (hρt : ρ ≫ t = t' ≫ o)
    (θ : ∀ (T : Scheme.{u}) (w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      ((ι.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj w)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj w)
    (hθnat : ∀ {T : Scheme.{u}} {w₁ w₂ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩}
        (φ : w₁ ⟶ w₂),
        ((a.vcomp ι).app ⟨op T⟩).toFunctor.map φ ≫ (θ T w₂).hom =
          (θ T w₁).hom ≫
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
              ⟨op T⟩).toFunctor.map φ)
    (Θiso : (𝟭 ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)) ⟶
          W0.toSchPseudofunctor)).obj (a.vcomp ι) ≅
      (𝟭 ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)) ⟶
          W0.toSchPseudofunctor)).obj
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0))
    (hθdef : ∀ (T : Scheme.{u}) (w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      θ T w = (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Θiso ⟨op T⟩)).app w)
    (hθrestr : ∀ {T T' : Scheme.{u}} (v : T' ⟶ T)
        (w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
        (Bicategory.whiskerLeft ((schemeStack U).toSchPseudofunctor.map v.op.toLoc)
            (Θiso.inv.as.app ⟨op T'⟩) ≫
          (((a.vcomp ι).naturality v.op.toLoc).hom)).toNatTrans.app w =
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).naturality
            v.op.toLoc).hom ≫
          Bicategory.whiskerRight (Θiso.inv.as.app ⟨op T⟩)
            (W0.toSchPseudofunctor.map v.op.toLoc)).toNatTrans.app w)
    (βOf : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      (a0.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk ((x ≫ s') ≫ o))) ≅
        (a0.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk ((x ≫ t') ≫ o))))
    (hβ : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      ∃ (e1 : (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from x ≫ ρ))).fst =
          ULift.up (Discrete.mk ((x ≫ s') ≫ o)))
        (e2 : (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from x ≫ ρ))).snd =
          ULift.up (Discrete.mk ((x ≫ t') ≫ o))),
        βOf T x =
          (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1)).symm ≪≫
            (R0rep.objOf (ε.hom.app (op T)
              (show (yoneda.obj R0).obj (op T) from x ≫ ρ))).iso ≪≫
            (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2)))
    (αOf : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      (a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (x ≫ s'))) ≅
        (a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (x ≫ t'))))
    (hα : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      ((ι.app ⟨op T⟩).toFunctor.mapIso (αOf T x)) =
        (θ T (ULift.up (Discrete.mk (x ≫ s')))) ≪≫ βOf T x ≪≫
          (θ T (ULift.up (Discrete.mk (x ≫ t')))).symm) :
    ∀ {T T' : Scheme.{u}} (v : T' ⟶ T) (m : T ⟶ R),
      (a.app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
            (Category.assoc v m s').symm)) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a a v.op
          ⟨ULift.up (Discrete.mk (m ≫ s')), ULift.up (Discrete.mk (m ≫ t')),
            αOf T m⟩).hom =
      (αOf T' (v ≫ m)).hom ≫
        (a.app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
            (Category.assoc v m t').symm)) := by
  intro T T' v m
  have hβnat :
      (a0.app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
            ((Category.assoc v (m ≫ s') o).symm.trans
              (congrArg (· ≫ o) (Category.assoc v m s').symm)))) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a0 a0 v.op
          ⟨ULift.up (Discrete.mk ((m ≫ s') ≫ o)), ULift.up (Discrete.mk ((m ≫ t') ≫ o)),
            βOf T m⟩).hom =
      (βOf T' (v ≫ m)).hom ≫
        (a0.app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
            ((Category.assoc v (m ≫ t') o).symm.trans
              (congrArg (· ≫ o) (Category.assoc v m t').symm)))) := by
    obtain ⟨e1, e2, hβT⟩ := hβ T m
    obtain ⟨e1', e2', hβT'⟩ := hβ T' (v ≫ m)
    have hpt : R0rep.space.map v.op
        (ε.hom.app (op T) (show (yoneda.obj R0).obj (op T) from m ≫ ρ)) =
        ε.hom.app (op T') (show (yoneda.obj R0).obj (op T') from (v ≫ m) ≫ ρ) := by
      have h := (ε.hom.naturality_apply v.op
        (show (yoneda.obj R0).obj (op T) from m ≫ ρ)).symm
      exact h
    let cT : CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor :=
      R0rep.objOf (ε.hom.app (op T) (show (yoneda.obj R0).obj (op T) from m ≫ ρ))
    let cT' : CategoricalPullback (a0.app ⟨op T'⟩).toFunctor (a0.app ⟨op T'⟩).toFunctor :=
      R0rep.objOf (ε.hom.app (op T') (show (yoneda.obj R0).obj (op T') from (v ≫ m) ≫ ρ))
    let cR : CategoricalPullback (a0.app ⟨op T'⟩).toFunctor (a0.app ⟨op T'⟩).toFunctor :=
      R0rep.objOf (R0rep.space.map v.op
        (ε.hom.app (op T) (show (yoneda.obj R0).obj (op T) from m ≫ ρ)))
    let βcontT : CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk ((m ≫ s') ≫ o)), ULift.up (Discrete.mk ((m ≫ t') ≫ o)),
        βOf T m⟩
    let βcontT' : CategoricalPullback (a0.app ⟨op T'⟩).toFunctor (a0.app ⟨op T'⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk (((v ≫ m) ≫ s') ≫ o)),
        ULift.up (Discrete.mk (((v ≫ m) ≫ t') ≫ o)), βOf T' (v ≫ m)⟩
    have hwT : (a0.app ⟨op T⟩).toFunctor.map (eqToIso e1).hom ≫ (βOf T m).hom =
        (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from m ≫ ρ))).iso.hom ≫
          (a0.app ⟨op T⟩).toFunctor.map (eqToIso e2).hom := by
      have h1a : (a0.app ⟨op T⟩).toFunctor.map (eqToIso e1).hom =
          eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1) :=
        eqToHom_map _ e1
      have h2a : (a0.app ⟨op T⟩).toFunctor.map (eqToIso e2).hom =
          eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2) :=
        eqToHom_map _ e2
      rw [hβT, h1a, h2a]
      simp [Category.assoc, eqToHom_trans]
    have hwT' : (a0.app ⟨op T'⟩).toFunctor.map (eqToIso e1').hom ≫ (βOf T' (v ≫ m)).hom =
        (R0rep.objOf (ε.hom.app (op T')
          (show (yoneda.obj R0).obj (op T') from (v ≫ m) ≫ ρ))).iso.hom ≫
          (a0.app ⟨op T'⟩).toFunctor.map (eqToIso e2').hom := by
      have h1a : (a0.app ⟨op T'⟩).toFunctor.map (eqToIso e1').hom =
          eqToHom (congrArg ((a0.app ⟨op T'⟩).toFunctor.obj) e1') :=
        eqToHom_map _ e1'
      have h2a : (a0.app ⟨op T'⟩).toFunctor.map (eqToIso e2').hom =
          eqToHom (congrArg ((a0.app ⟨op T'⟩).toFunctor.obj) e2') :=
        eqToHom_map _ e2'
      rw [hβT', h1a, h2a]
      simp [Category.assoc, eqToHom_trans]
    let jT : cT ≅ βcontT :=
      CategoricalPullback.mkIso (eqToIso e1) (eqToIso e2) hwT
    let jT' : cT' ≅ βcontT' :=
      CategoricalPullback.mkIso (eqToIso e1') (eqToIso e2') hwT'
    let i3 : cR ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v.op).obj cT :=
      (R0rep.naturality v.op).app
        (show ULift.{u + 1} (Discrete (R0rep.space.obj (op T))) from
          ⟨⟨ε.hom.app (op T) (show (yoneda.obj R0).obj (op T) from m ≫ ρ)⟩⟩)
    let i4 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v.op).obj cT ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v.op).obj βcontT :=
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v.op).mapIso jT
    let I : βcontT' ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 v.op).obj βcontT :=
      jT'.symm ≪≫ eqToIso (congrArg R0rep.objOf hpt.symm) ≪≫ i3 ≪≫ i4
    have hw := I.hom.w
    have hfst : (a0.app ⟨op T'⟩).toFunctor.map I.hom.fst =
        (a0.app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
            ((Category.assoc v (m ≫ s') o).symm.trans
              (congrArg (· ≫ o) (Category.assoc v m s').symm)))) :=
      congrArg _ Discrete.hom_eq
    have hsnd : (a0.app ⟨op T'⟩).toFunctor.map I.hom.snd =
        (a0.app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
            ((Category.assoc v (m ≫ t') o).symm.trans
              (congrArg (· ≫ o) (Category.assoc v m t').symm)))) :=
      congrArg _ Discrete.hom_eq
    rw [hfst, hsnd] at hw
    exact hw
  have hvcomp_hom : ∀ {F G H : SchPseudofunctor.{u}} (η : F ⟶ G) (θt : G ⟶ H)
      {S S' : Scheme.{u}} (u : S' ⟶ S) (w : F.obj ⟨op S⟩),
      (((η.vcomp θt).naturality u.op.toLoc).hom).toNatTrans.app w =
        (θt.app ⟨op S'⟩).toFunctor.map ((η.naturality u.op.toLoc).hom.toNatTrans.app w) ≫
          ((θt.naturality u.op.toLoc).hom.toNatTrans.app
            ((η.app ⟨op S⟩).toFunctor.obj w)) := by
    intro F G H η θt S S' u w
    change (𝟙 _ ≫ (θt.app ⟨op S'⟩).toFunctor.map
        ((η.naturality u.op.toLoc).hom.toNatTrans.app w) ≫
        𝟙 _ ≫ ((θt.naturality u.op.toLoc).hom.toNatTrans.app
          ((η.app ⟨op S⟩).toFunctor.obj w)) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hvcomp_inv : ∀ {F G H : SchPseudofunctor.{u}} (η : F ⟶ G) (θt : G ⟶ H)
      {S S' : Scheme.{u}} (u : S' ⟶ S) (w : F.obj ⟨op S⟩),
      (((η.vcomp θt).naturality u.op.toLoc).inv).toNatTrans.app w =
        ((θt.naturality u.op.toLoc).inv).toNatTrans.app
          ((η.app ⟨op S⟩).toFunctor.obj w) ≫
          (θt.app ⟨op S'⟩).toFunctor.map
            ((η.naturality u.op.toLoc).inv.toNatTrans.app w) := by
    intro F G H η θt S S' u w
    change ((((𝟙 _ ≫ ((θt.naturality u.op.toLoc).inv).toNatTrans.app
        ((η.app ⟨op S⟩).toFunctor.obj w)) ≫ 𝟙 _) ≫
        (θt.app ⟨op S'⟩).toFunctor.map
          ((η.naturality u.op.toLoc).inv.toNatTrans.app w)) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hofPnat_hom : ∀ w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
      (((ofPresheafHom (yoneda.map o)).naturality v.op.toLoc).hom).toNatTrans.app w = 𝟙 _ :=
    fun w => rfl
  have hofPnat_inv : ∀ w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
      (((ofPresheafHom (yoneda.map o)).naturality v.op.toLoc).inv).toNatTrans.app w = 𝟙 _ :=
    fun w => rfl
  have hoa_hom : ∀ w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
      ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app w =
        (a0.naturality v.op.toLoc).hom.toNatTrans.app
          (((ofPresheafHom (yoneda.map o)).app ⟨op T⟩).toFunctor.obj w) := by
    intro w
    have h := hvcomp_hom (ofPresheafHom (yoneda.map o)) a0 v w
    rw [hofPnat_hom] at h
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  have hoa_inv : ∀ w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
      ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).inv).toNatTrans.app w =
        (a0.naturality v.op.toLoc).inv.toNatTrans.app
          (((ofPresheafHom (yoneda.map o)).app ⟨op T⟩).toFunctor.obj w) := by
    intro w
    have h := hvcomp_inv (ofPresheafHom (yoneda.map o)) a0 v w
    rw [hofPnat_inv] at h
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  have hOAmap_s : (((ofPresheafHom (yoneda.map o)).vcomp a0).app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
          (Category.assoc v m s').symm)) =
      (a0.app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
          ((Category.assoc v (m ≫ s') o).symm.trans
            (congrArg (· ≫ o) (Category.assoc v m s').symm)))) := rfl
  have hOAmap_t : (((ofPresheafHom (yoneda.map o)).vcomp a0).app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
          (Category.assoc v m t').symm)) =
      (a0.app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
          ((Category.assoc v (m ≫ t') o).symm.trans
            (congrArg (· ≫ o) (Category.assoc v m t').symm)))) := rfl
  have hAmap_s : ((a.vcomp ι).app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
          (Category.assoc v m s').symm)) =
      (ι.app ⟨op T'⟩).toFunctor.map ((a.app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
          (Category.assoc v m s').symm))) := rfl
  have hAmap_t : ((a.vcomp ι).app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
          (Category.assoc v m t').symm)) =
      (ι.app ⟨op T'⟩).toFunctor.map ((a.app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
          (Category.assoc v m t').symm))) := rfl
  have hθinv_comp : ∀ (S : Scheme.{u})
      (x : (schemeStack U).toSchPseudofunctor.obj ⟨op S⟩),
      (Θiso.inv.as.app ⟨op S⟩).toNatTrans.app x = (θ S x).inv := by
    intro S x
    rw [hθdef S x]
    have h1 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Θiso ⟨op S⟩)).app x).inv =
        (Pseudofunctor.StrongTrans.isoApp Θiso ⟨op S⟩).inv.toNatTrans.app x := rfl
    rw [h1, Pseudofunctor.StrongTrans.isoApp_inv]
  have hθr : ∀ w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
      (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).inv ≫
        (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app w =
      ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app w ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).inv) := by
    intro w
    rw [← hθinv_comp, ← hθinv_comp]
    exact hθrestr v w
  have hnat_hom_inv : ∀ {F G : SchPseudofunctor.{u}} (η : F ⟶ G)
      {S S' : Scheme.{u}} (u : S' ⟶ S) (w : F.obj ⟨op S⟩),
      ((η.naturality u.op.toLoc).hom).toNatTrans.app w ≫
        ((η.naturality u.op.toLoc).inv).toNatTrans.app w = 𝟙 _ := by
    intro F G η S S' u w
    have h := congrArg (fun η2 => η2.toNatTrans.app w) ((η.naturality u.op.toLoc).hom_inv_id)
    exact h
  have hnat_inv_hom : ∀ {F G : SchPseudofunctor.{u}} (η : F ⟶ G)
      {S S' : Scheme.{u}} (u : S' ⟶ S) (w : F.obj ⟨op S⟩),
      ((η.naturality u.op.toLoc).inv).toNatTrans.app w ≫
        ((η.naturality u.op.toLoc).hom).toNatTrans.app w = 𝟙 _ := by
    intro F G η S S' u w
    have h := congrArg (fun η2 => η2.toNatTrans.app w) ((η.naturality u.op.toLoc).inv_hom_id)
    exact h
  have hcomp_id_assoc : ∀ {𝒟 : Type (u + 1)} [Category.{u} 𝒟] {X Y Z : 𝒟}
      (f : X ⟶ Y) (g : Y ⟶ Z), f ≫ g ≫ 𝟙 Z = f ≫ g :=
    fun f g => congrArg (f ≫ ·) (Category.comp_id g)
  have hRR : ∀ w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
      ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).inv) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom) = 𝟙 _ :=
    fun w => (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (Iso.inv_hom_id (θ T w))).trans (CategoryTheory.Functor.map_id _ _))
  have hθr_assoc : ∀ w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
      (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).inv ≫
        (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app w ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom) =
      ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app w ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).inv) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom) := by
    intro w
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom)) (hθr w)).trans
        (Category.assoc _ _ _))
  have key_s : ∀ w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
      (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app w ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom) =
      (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom ≫
        ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app w := by
    intro w
    exact ((Iso.hom_inv_id_assoc (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w))
        ((((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app w ≫
          ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom))).symm.trans
      ((congrArg ((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom ≫ ·)
        (hθr_assoc w)).trans
      ((congrArg (fun f => (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom ≫
        ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app w ≫ f)
        (hRR w)).trans
        (hcomp_id_assoc (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom
          (((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app w)))))
  have hSinv : ∀ w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
      (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app w ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom =
      ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom) ≫
        ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).inv).toNatTrans.app w := by
    intro w
    have hA' : (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom ≫
          ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app w =
        (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app w ≫
          ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom) := by
      exact (((hcomp_id_assoc (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom
              (((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app w)).symm.trans
              (congrArg (fun f => (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom ≫
                ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app w ≫ f)
                (hRR w).symm)).trans
            ((congrArg ((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom ≫ ·)
              (hθr_assoc w).symm).trans
              (Iso.hom_inv_id_assoc (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w))
                ((((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app w ≫
                  ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom)))))
    have hA'_assoc : (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom ≫
          ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app w ≫
          ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).inv).toNatTrans.app w =
        (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app w ≫
          ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom) ≫
          ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).inv).toNatTrans.app w := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).inv).toNatTrans.app w)
          hA').trans (Category.assoc _ _ _))
    exact (((hcomp_id_assoc ((((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app w)
            ((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom)).symm.trans
            (congrArg (fun f => (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app w ≫
              (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom ≫ f)
              (hnat_hom_inv ((ofPresheafHom (yoneda.map o)).vcomp a0) v w).symm)).trans
          ((congrArg ((((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app w ≫ ·) hA'_assoc).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom) ≫
                ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).inv).toNatTrans.app w)
                (hnat_inv_hom (a.vcomp ι) v w)).trans (Category.id_comp _)))))
  have key_t : ∀ w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
      ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).inv) ≫
        (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app w =
      ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).inv).toNatTrans.app w ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).inv := by
    intro w
    have hSinv_assoc : (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app w ≫
          (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).hom ≫
          (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).inv =
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).hom) ≫
          ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).inv).toNatTrans.app w ≫
          (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).inv := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).inv)
          (hSinv w)).trans (Category.assoc _ _ _))
    exact (((hcomp_id_assoc ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).inv)
            ((((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app w)).symm.trans
            (congrArg (fun f => ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).inv) ≫
              (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app w ≫ f)
              (Iso.hom_inv_id (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w))).symm)).trans
          ((congrArg (((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (θ T w).inv) ≫ ·) hSinv_assoc).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).inv).toNatTrans.app w ≫
                (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj w)).inv)
                (hRR w)).trans (Category.id_comp _)))))
  have hαhom : (ι.app ⟨op T⟩).toFunctor.map (αOf T m).hom =
      (θ T (ULift.up (Discrete.mk (m ≫ s')))).hom ≫ (βOf T m).hom ≫
        (θ T (ULift.up (Discrete.mk (m ≫ t')))).inv :=
    congrArg Iso.hom (hα T m)
  have hαhom' : (ι.app ⟨op T'⟩).toFunctor.map (αOf T' (v ≫ m)).hom =
      (θ T' (ULift.up (Discrete.mk ((v ≫ m) ≫ s')))).hom ≫ (βOf T' (v ≫ m)).hom ≫
        (θ T' (ULift.up (Discrete.mk ((v ≫ m) ≫ t')))).inv :=
    congrArg Iso.hom (hα T' (v ≫ m))
  have hmapα : (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a a v.op
        ⟨ULift.up (Discrete.mk (m ≫ s')), ULift.up (Discrete.mk (m ≫ t')), αOf T m⟩).hom =
      ((a.naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk (m ≫ s'))) ≫
        ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom) ≫
        ((a.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t'))) :=
    TauCeti.Stack.twoFiberProduct.mapIso_hom a a v.op _
  have hηnat : (ι.app ⟨op T'⟩).toFunctor.map
        ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom) ≫
        ((ι.naturality v.op.toLoc).hom).toNatTrans.app
          ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ t')))) =
      ((ι.naturality v.op.toLoc).hom).toNatTrans.app
          ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s')))) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((ι.app ⟨op T⟩).toFunctor.map (αOf T m).hom)) :=
    ((ι.naturality v.op.toLoc).hom.toNatTrans.naturality (αOf T m).hom)
  have hηnat_assoc : (ι.app ⟨op T'⟩).toFunctor.map
        ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom) ≫
        ((ι.naturality v.op.toLoc).hom).toNatTrans.app
          ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ t')))) ≫
        ((ι.naturality v.op.toLoc).inv).toNatTrans.app
          ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ t')))) =
      ((ι.naturality v.op.toLoc).hom).toNatTrans.app
          ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s')))) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((ι.app ⟨op T⟩).toFunctor.map (αOf T m).hom)) ≫
        ((ι.naturality v.op.toLoc).inv).toNatTrans.app
          ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ t')))) := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ((ι.naturality v.op.toLoc).inv).toNatTrans.app
        ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ t'))))) hηnat).trans
        (Category.assoc _ _ _))
  have hsegment : (ι.app ⟨op T'⟩).toFunctor.map
        (((a.naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk (m ≫ s')))) ≫
        (ι.app ⟨op T'⟩).toFunctor.map
          ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom) ≫
        (ι.app ⟨op T'⟩).toFunctor.map
          (((a.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t')))) =
      (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk (m ≫ s'))) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((ι.app ⟨op T⟩).toFunctor.map (αOf T m).hom)) ≫
        (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app
          (ULift.up (Discrete.mk (m ≫ t'))) := by
    have hηinv : ((ι.naturality v.op.toLoc).inv).toNatTrans.app
          ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s')))) ≫
          (ι.app ⟨op T'⟩).toFunctor.map
            ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom) =
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((ι.app ⟨op T⟩).toFunctor.map (αOf T m).hom)) ≫
          ((ι.naturality v.op.toLoc).inv).toNatTrans.app
            ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ t')))) := by
      exact ((hcomp_id_assoc
          (((ι.naturality v.op.toLoc).inv).toNatTrans.app
            ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s')))))
          (((ι.app ⟨op T'⟩).toFunctor.map
            ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom)))).symm.trans
          (congrArg (fun f => ((ι.naturality v.op.toLoc).inv).toNatTrans.app
              ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s')))) ≫
              (ι.app ⟨op T'⟩).toFunctor.map
                ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom) ≫ f)
            (hnat_hom_inv ι v
              ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ t'))))).symm)).trans
        ((congrArg ((((ι.naturality v.op.toLoc).inv).toNatTrans.app
            ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s'))))) ≫ ·) hηnat_assoc).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                ((ι.app ⟨op T⟩).toFunctor.map (αOf T m).hom)) ≫
                (((ι.naturality v.op.toLoc).inv).toNatTrans.app
                  ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ t'))))))
              (hnat_inv_hom ι v
                ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s')))))).trans
              (Category.id_comp _))))
    have hιa : (ι.app ⟨op T'⟩).toFunctor.map
          (((a.naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk (m ≫ s')))) =
        (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk (m ≫ s'))) ≫
          ((ι.naturality v.op.toLoc).inv).toNatTrans.app
            ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s')))) := by
      exact ((congrArg (· ≫ ((ι.naturality v.op.toLoc).inv).toNatTrans.app
            ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s')))))
          (hvcomp_hom a ι v (ULift.up (Discrete.mk (m ≫ s'))))).trans
        ((Category.assoc _ _ _).trans
          ((congrArg ((ι.app ⟨op T'⟩).toFunctor.map
              (((a.naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk (m ≫ s')))) ≫ ·)
            (hnat_hom_inv ι v
              ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s')))))).trans
            (Category.comp_id _)))).symm
    have hηinv_assoc : ((ι.naturality v.op.toLoc).inv).toNatTrans.app
          ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ s')))) ≫
          (ι.app ⟨op T'⟩).toFunctor.map
            ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom) ≫
          (ι.app ⟨op T'⟩).toFunctor.map
            (((a.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t')))) =
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((ι.app ⟨op T⟩).toFunctor.map (αOf T m).hom)) ≫
          ((ι.naturality v.op.toLoc).inv).toNatTrans.app
            ((a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (m ≫ t')))) ≫
          (ι.app ⟨op T'⟩).toFunctor.map
            (((a.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t')))) := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (ι.app ⟨op T'⟩).toFunctor.map
            (((a.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t')))))
          hηinv).trans (Category.assoc _ _ _))
    exact ((congrArg (fun f => f ≫ (ι.app ⟨op T'⟩).toFunctor.map
            ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom) ≫
            (ι.app ⟨op T'⟩).toFunctor.map
              (((a.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t')))))
          hιa).trans
        ((Category.assoc _ _ _).trans
          ((congrArg ((((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app
              (ULift.up (Discrete.mk (m ≫ s'))) ≫ ·) hηinv_assoc).trans
            (congrArg (fun f => (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app
                (ULift.up (Discrete.mk (m ≫ s'))) ≫
                ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                  ((ι.app ⟨op T⟩).toFunctor.map (αOf T m).hom)) ≫ f)
              (hvcomp_inv a ι v (ULift.up (Discrete.mk (m ≫ t')))).symm))))
  have hmapβ : (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a0 a0 v.op
        ⟨ULift.up (Discrete.mk ((m ≫ s') ≫ o)), ULift.up (Discrete.mk ((m ≫ t') ≫ o)),
          βOf T m⟩).hom =
      ((a0.naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk ((m ≫ s') ≫ o))) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom) ≫
        ((a0.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk ((m ≫ t') ≫ o))) :=
    TauCeti.Stack.twoFiberProduct.mapIso_hom a0 a0 v.op _
  have hmapβ_assoc : ((a0.naturality v.op.toLoc).hom).toNatTrans.app
        (ULift.up (Discrete.mk ((m ≫ s') ≫ o))) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom) ≫
        ((a0.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk ((m ≫ t') ≫ o))) ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv =
      (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a0 a0 v.op
        ⟨ULift.up (Discrete.mk ((m ≫ s') ≫ o)), ULift.up (Discrete.mk ((m ≫ t') ≫ o)),
          βOf T m⟩).hom ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv := by
    exact ((congrArg (((a0.naturality v.op.toLoc).hom).toNatTrans.app
          (ULift.up (Discrete.mk ((m ≫ s') ≫ o))) ≫ ·)
        (Category.assoc
          ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom)
          (((a0.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk ((m ≫ t') ≫ o))))
          (((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ t'))))).inv))).symm).trans
      ((Category.assoc
          (((a0.naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk ((m ≫ s') ≫ o))))
          (((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom) ≫
            (((a0.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk ((m ≫ t') ≫ o)))))
          (((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ t'))))).inv))).symm.trans
        (congrArg (· ≫ (((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ t'))))).inv))) hmapβ.symm)))
  have hoa_hom_ws : ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app
        (ULift.up (Discrete.mk (m ≫ s'))) =
      ((a0.naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk ((m ≫ s') ≫ o))) :=
    hoa_hom (ULift.up (Discrete.mk (m ≫ s')))
  have hoa_inv_wt : ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).inv).toNatTrans.app
        (ULift.up (Discrete.mk (m ≫ t'))) =
      ((a0.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk ((m ≫ t') ≫ o))) :=
    hoa_inv (ULift.up (Discrete.mk (m ≫ t')))
  have key_s_assoc : (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app
          (ULift.up (Discrete.mk (m ≫ s'))) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((θ T (ULift.up (Discrete.mk (m ≫ s')))).hom)) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((θ T (ULift.up (Discrete.mk (m ≫ t')))).inv)) ≫
        (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t'))) =
      (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ s'))))).hom ≫
        ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app
          (ULift.up (Discrete.mk (m ≫ s'))) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((θ T (ULift.up (Discrete.mk (m ≫ t')))).inv)) ≫
        (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t'))) := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom) ≫
          ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            ((θ T (ULift.up (Discrete.mk (m ≫ t')))).inv)) ≫
          (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t'))))
        (key_s (ULift.up (Discrete.mk (m ≫ s'))))).trans (Category.assoc _ _ _))
  have key_s_assoc2 : (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app
          (ULift.up (Discrete.mk (m ≫ s'))) ≫
        (((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((θ T (ULift.up (Discrete.mk (m ≫ s')))).hom)) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((θ T (ULift.up (Discrete.mk (m ≫ t')))).inv))) ≫
        (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t'))) =
      (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ s'))))).hom ≫
        ((((ofPresheafHom (yoneda.map o)).vcomp a0).naturality v.op.toLoc).hom).toNatTrans.app
          (ULift.up (Discrete.mk (m ≫ s'))) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((θ T (ULift.up (Discrete.mk (m ≫ t')))).inv)) ≫
        (((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t'))) := by
    exact (congrArg ((((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app
          (ULift.up (Discrete.mk (m ≫ s'))) ≫ ·)
        (Category.assoc
          ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            ((θ T (ULift.up (Discrete.mk (m ≫ s')))).hom))
          (((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom) ≫
            ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              ((θ T (ULift.up (Discrete.mk (m ≫ t')))).inv)))
          ((((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app
            (ULift.up (Discrete.mk (m ≫ t')))))).trans
      ((congrArg (fun f => (((a.vcomp ι).naturality v.op.toLoc).hom).toNatTrans.app
            (ULift.up (Discrete.mk (m ≫ s'))) ≫
            ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              ((θ T (ULift.up (Discrete.mk (m ≫ s')))).hom)) ≫ f)
          (Category.assoc
            ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom)
            ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              ((θ T (ULift.up (Discrete.mk (m ≫ t')))).inv))
            ((((a.vcomp ι).naturality v.op.toLoc).inv).toNatTrans.app
              (ULift.up (Discrete.mk (m ≫ t')))))).trans key_s_assoc)
  have hθs_r : ((a.vcomp ι).app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m s').symm)) ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ s'))))).hom =
      (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ s'))))).hom ≫
        (((ofPresheafHom (yoneda.map o)).vcomp a0).app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m s').symm)) :=
    hθnat (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m s').symm))
  have hθs_r_assoc : ((a.vcomp ι).app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m s').symm)) ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ s'))))).hom ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a0 a0 v.op
          ⟨ULift.up (Discrete.mk ((m ≫ s') ≫ o)), ULift.up (Discrete.mk ((m ≫ t') ≫ o)),
            βOf T m⟩).hom ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv =
      (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ s'))))).hom ≫
        (((ofPresheafHom (yoneda.map o)).vcomp a0).app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m s').symm)) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a0 a0 v.op
          ⟨ULift.up (Discrete.mk ((m ≫ s') ≫ o)), ULift.up (Discrete.mk ((m ≫ t') ≫ o)),
            βOf T m⟩).hom ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a0 a0 v.op
            ⟨ULift.up (Discrete.mk ((m ≫ s') ≫ o)), ULift.up (Discrete.mk ((m ≫ t') ≫ o)),
              βOf T m⟩).hom ≫
          (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ t'))))).inv)
        hθs_r).trans (Category.assoc _ _ _))
  have hβnat_assoc : (a0.app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
          ((Category.assoc v (m ≫ s') o).symm.trans
            (congrArg (· ≫ o) (Category.assoc v m s').symm)))) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a0 a0 v.op
          ⟨ULift.up (Discrete.mk ((m ≫ s') ≫ o)), ULift.up (Discrete.mk ((m ≫ t') ≫ o)),
            βOf T m⟩).hom ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv =
      (βOf T' (v ≫ m)).hom ≫
        (a0.app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u))
            ((Category.assoc v (m ≫ t') o).symm.trans
              (congrArg (· ≫ o) (Category.assoc v m t').symm)))) ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ t'))))).inv)
        hβnat).trans (Category.assoc _ _ _))
  have hθt_r : ((a.vcomp ι).app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)) ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).hom =
      (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).hom ≫
        (((ofPresheafHom (yoneda.map o)).vcomp a0).app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)) :=
    hθnat (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm))
  have hθt_r_assoc : ((a.vcomp ι).app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)) ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).hom ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv =
      (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).hom ≫
        (((ofPresheafHom (yoneda.map o)).vcomp a0).app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)) ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ t'))))).inv)
        hθt_r).trans (Category.assoc _ _ _))
  have hθt_seg : (((ofPresheafHom (yoneda.map o)).vcomp a0).app ⟨op T'⟩).toFunctor.map
        (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)) ≫
        (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv =
      (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv ≫
        ((a.vcomp ι).app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)) := by
    exact (((hcomp_id_assoc
        ((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))))).inv)
        (((a.vcomp ι).app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)))).symm.trans
        (congrArg (fun f => (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ t'))))).inv ≫
            ((a.vcomp ι).app ⟨op T'⟩).toFunctor.map
              (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)) ≫ f)
          (Iso.hom_inv_id (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ t')))))).symm)).trans
      ((congrArg (((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ t'))))).inv) ≫ ·) hθt_r_assoc).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (((ofPresheafHom (yoneda.map o)).vcomp a0).app ⟨op T'⟩).toFunctor.map
              (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)) ≫
              (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
                (ULift.up (Discrete.mk (m ≫ t'))))).inv)
            (Iso.inv_hom_id (θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk (m ≫ t'))))))).trans (Category.id_comp _))))).symm
  have hθws'eq : θ T' (ULift.up (Discrete.mk ((v ≫ m) ≫ s'))) =
      θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk (m ≫ s')))) := by
    have hws : (ULift.up (Discrete.mk ((v ≫ m) ≫ s')) :
        (schemeStack U).toSchPseudofunctor.obj ⟨op T'⟩) =
        ((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ s'))) := by
      apply ULift.ext
      apply Discrete.ext
      exact Category.assoc v m s'
    congr 1
  have hθwt'eq : θ T' (ULift.up (Discrete.mk ((v ≫ m) ≫ t'))) =
      θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk (m ≫ t')))) := by
    have hwt : (ULift.up (Discrete.mk ((v ≫ m) ≫ t')) :
        (schemeStack U).toSchPseudofunctor.obj ⟨op T'⟩) =
        ((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ t'))) := by
      apply ULift.ext
      apply Discrete.ext
      exact Category.assoc v m t'
    congr 1
  have hff' : ((ι.app ⟨op T'⟩).toFunctor).FullyFaithful := Classical.choice (hff T')
  apply hff'.map_injective
  have hsplit1 : (ι.app ⟨op T'⟩).toFunctor.map
        ((a.app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m s').symm)) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a a v.op
          ⟨ULift.up (Discrete.mk (m ≫ s')), ULift.up (Discrete.mk (m ≫ t')), αOf T m⟩).hom) =
      (ι.app ⟨op T'⟩).toFunctor.map
        ((a.app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m s').symm))) ≫
        (ι.app ⟨op T'⟩).toFunctor.map
          ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a a v.op
            ⟨ULift.up (Discrete.mk (m ≫ s')), ULift.up (Discrete.mk (m ≫ t')), αOf T m⟩).hom) :=
    CategoryTheory.Functor.map_comp _ _ _
  have hsplit2 : (ι.app ⟨op T'⟩).toFunctor.map
        ((αOf T' (v ≫ m)).hom ≫
        (a.app ⟨op T'⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm))) =
      (ι.app ⟨op T'⟩).toFunctor.map (αOf T' (v ≫ m)).hom ≫
        (ι.app ⟨op T'⟩).toFunctor.map
          ((a.app ⟨op T'⟩).toFunctor.map
            (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm))) :=
    CategoryTheory.Functor.map_comp _ _ _
  have hsplit3 : (ι.app ⟨op T'⟩).toFunctor.map
        (((a.naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk (m ≫ s'))) ≫
        ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom) ≫
        ((a.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t')))) =
      (ι.app ⟨op T'⟩).toFunctor.map
          (((a.naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk (m ≫ s')))) ≫
        (ι.app ⟨op T'⟩).toFunctor.map
          ((W.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (αOf T m).hom) ≫
        (ι.app ⟨op T'⟩).toFunctor.map
          (((a.naturality v.op.toLoc).inv).toNatTrans.app (ULift.up (Discrete.mk (m ≫ t')))) :=
    (CategoryTheory.Functor.map_comp _ _ _).trans
      (congrArg ((ι.app ⟨op T'⟩).toFunctor.map
        (((a.naturality v.op.toLoc).hom).toNatTrans.app (ULift.up (Discrete.mk (m ≫ s')))) ≫ ·)
        (CategoryTheory.Functor.map_comp _ _ _))
  have hsplit4 : ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
        ((θ T (ULift.up (Discrete.mk (m ≫ s')))).hom ≫ (βOf T m).hom ≫
          (θ T (ULift.up (Discrete.mk (m ≫ t')))).inv)) =
      ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((θ T (ULift.up (Discrete.mk (m ≫ s')))).hom)) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map (βOf T m).hom) ≫
        ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((θ T (ULift.up (Discrete.mk (m ≫ t')))).inv)) :=
    (CategoryTheory.Functor.map_comp _ _ _).trans
      (congrArg (((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((θ T (ULift.up (Discrete.mk (m ≫ s')))).hom)) ≫ ·)
        (CategoryTheory.Functor.map_comp _ _ _))
  rw [hsplit1]
  erw [hsplit2]
  rw [hmapα]
  erw [hsplit3, hsegment, hαhom, hsplit4]
  erw [key_s_assoc2, key_t]
  erw [hoa_hom_ws, hoa_inv_wt, hmapβ_assoc, ← hAmap_s, hθs_r_assoc]
  erw [hOAmap_s, hβnat_assoc, ← hOAmap_t, hθt_seg]
  rw [hαhom', hθws'eq]
  erw [hθwt'eq]
  erw [hAmap_t]
  exact (congrArg ((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (m ≫ s'))))).hom ≫ ·)
        (Category.assoc (βOf T' (v ≫ m)).hom
          ((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ t'))))).inv)
          (((ι.app ⟨op T'⟩).toFunctor.map ((a.app ⟨op T'⟩).toFunctor.map
            (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)))))).symm).trans
      (Category.assoc ((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (m ≫ s'))))).hom)
          (((βOf T' (v ≫ m)).hom) ≫
            (((θ T' (((schemeStack U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk (m ≫ t'))))).inv)))
          (((ι.app ⟨op T'⟩).toFunctor.map ((a.app ⟨op T'⟩).toFunctor.map
            (eqToHom (congrArg (fun u => ULift.up (Discrete.mk u)) (Category.assoc v m t').symm)))))).symm

end HodgeAtoms.Stack
