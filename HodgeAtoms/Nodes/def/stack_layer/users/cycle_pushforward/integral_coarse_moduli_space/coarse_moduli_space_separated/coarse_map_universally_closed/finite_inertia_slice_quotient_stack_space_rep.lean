module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject
import TauCeti.CategoryTheory.Sites.Descent.Stackification.IsStack
import TauCeti.CategoryTheory.Sites.Descent.Stackification.Pseudofunctor
import TauCeti.CategoryTheory.Sites.Descent.Stackification.StrongTrans
import TauCeti.CategoryTheory.Sites.Precoverage
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Sites.Descent.Stackification.Unit
import TauCeti.CategoryTheory.Sites.Sieves.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.CategoryTheory Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Step of `finite_inertia_slice_quotient_stack`: the quotient stack of the groupoid
`P ⇒ U'` constructed as the stackification of the groupoid prestack of `P ⇒ U'`, with its
atlas `a0 : h_U' ⟶ W0`, has self 2-fibre product represented by the scheme `P` through the
source and target of `P`, with the unit, inverse and composition of `P` corresponding to
the identity, inverse and composite isomorphisms in the fibres of `W0`; moreover every
object of `W0` over a scheme `T` becomes isomorphic, after pullback along a covering
family of `T` for the fppf topology, to an object in the image of `a0`. -/
@[blueprint "finite_inertia_slice_quotient_stack_space_rep"]
theorem finiteInertia_sliceQuotientStackSpaceRep (U' P : Scheme.{u})
    (GP : AffineSchemeGroupoid U' P) :
    ∃ (W0 : StackInGroupoids.{u})
      (a0 : StackInGroupoids.Hom (schemeStack U') W0)
      (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space),
      ε.hom ≫ R0rep.toSource = yoneda.map GP.source ∧
      ε.hom ≫ R0rep.toBase = yoneda.map GP.target ∧
      SpaceRepGroupoidMatch R0rep ε GP ∧
      (∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor),
        ∃ (ι : Type u) (Xι : ι → Scheme.{u}) (fι : ∀ i, Xι i ⟶ T),
          Sieve.ofArrows Xι fι ∈ Scheme.fppfTopology T ∧
          ∀ i, ∃ (x : Xι i ⟶ U'), Nonempty
            ((a0.app ⟨op (Xι i)⟩).toFunctor.obj ⟨⟨x⟩⟩ ≅
              (t.app ⟨op (Xι i)⟩).toFunctor.obj ⟨⟨fι i⟩⟩)) := by
  -- The groupoid object in presheaves of the groupoid `P ⇒ U'`.
  let Gcat : TauCeti.CategoryTheory.GroupoidObject.{u} Scheme.{u} :=
    { X := yoneda.obj U'
      R := yoneda.obj P
      s := yoneda.map GP.source
      t := yoneda.map GP.target
      e := yoneda.map GP.unit
      i := yoneda.map GP.inverse
      c U := fun f g h => pullback.lift f g h ≫ GP.composition
      map_c U V φ := fun f g h => by
        have hmap : ∀ a : (yoneda.obj P).obj U, (yoneda.obj P).map φ a = φ.unop ≫ a :=
          fun a => rfl
        have h2 : φ.unop ≫ pullback.lift f g h =
            pullback.lift (φ.unop ≫ f) (φ.unop ≫ g)
              (by
                rw [Category.assoc φ.unop f GP.target, Category.assoc φ.unop g GP.source]
                exact congrArg (φ.unop ≫ ·) h) := by
          apply pullback.hom_ext <;> simp
        show (yoneda.obj P).map φ (pullback.lift f g h ≫ GP.composition) = _
        rw [hmap, ← Category.assoc, h2]
        simp only [hmap]
      s_e U x := by
        show (x ≫ GP.unit) ≫ GP.source = x
        rw [Category.assoc, GP.unit_source, Category.comp_id]
      t_e U x := by
        show (x ≫ GP.unit) ≫ GP.target = x
        rw [Category.assoc, GP.unit_target, Category.comp_id]
      s_c U := fun f g h => by
        show (pullback.lift f g h ≫ GP.composition) ≫ GP.source = f ≫ GP.source
        rw [Category.assoc, GP.composition_source, ← Category.assoc, pullback.lift_fst]
      t_c U := fun f g h => by
        show (pullback.lift f g h ≫ GP.composition) ≫ GP.target = g ≫ GP.target
        rw [Category.assoc, GP.composition_target, ← Category.assoc, pullback.lift_snd]
      e_c U := fun f => GP.left_unit f
      c_e U := fun f => GP.right_unit f
      c_assoc U := fun f g k h₁ h₂ => GP.associativity f g k h₁ h₂
      s_i U := fun f => by
        show (f ≫ GP.inverse) ≫ GP.source = f ≫ GP.target
        rw [Category.assoc, GP.inverse_source]
      t_i U := fun f => by
        show (f ≫ GP.inverse) ≫ GP.target = f ≫ GP.source
        rw [Category.assoc, GP.inverse_target]
      c_i U := fun f => GP.left_inverse f
      i_c U := fun f => GP.right_inverse f }
  haveI : (Gcat.toPseudofunctor.{u + 1}).IsPrestack Scheme.fppfTopology :=
    TauCeti.CategoryTheory.GroupoidObject.isPrestack_toPseudofunctor
      (show Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj P) from
        GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have hisStack : (TauCeti.Stack.stackification.{u} Scheme.fppfTopology
      Gcat.toPseudofunctor.{u + 1}).IsStack Scheme.fppfTopology := by
    apply TauCeti.Stack.isStack_stackification
    intro U R hR
    haveI : Precoverage.Small.{u} Scheme.fppfPrecoverage :=
      inferInstanceAs (Precoverage.Small.{u} (Scheme.precoverage _))
    exact Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hR
  let W0 : StackInGroupoids.{u} :=
    { toSchPseudofunctor := TauCeti.Stack.stackification.{u} Scheme.fppfTopology
        Gcat.toPseudofunctor.{u + 1}
      isGroupoid := fun T => by infer_instance
      isStack := hisStack }
  -- The canonical map from the discrete pseudofunctor of the object presheaf to the
  -- groupoid prestack, followed by the stackification unit, is the atlas.
  let αapp : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((Pseudofunctor.ofPresheaf.{u + 1} Gcat.X).obj a ⟶
        Gcat.toPseudofunctor.{u + 1}.obj a) :=
    fun a => Functor.toCatHom
      { obj := fun M => ⟨M.down.as⟩
        map := fun {M N} φ =>
          eqToHom (GroupoidObject.Fiber.ext (Pseudofunctor.ofPresheaf.eq_of_hom φ))
        map_id := fun M => by
          apply GroupoidObject.Fiber.hom_ext
          simp
        map_comp := fun {M N N'} φ ψ => by
          apply GroupoidObject.Fiber.hom_ext
          simp }
  have hαapp_obj : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (M : (Pseudofunctor.ofPresheaf.{u + 1} Gcat.X).obj a),
      ((αapp a).toFunctor.obj M).as = M.down.as := fun a M => rfl
  have hαapp_map_arr : ∀ {a : LocallyDiscrete Scheme.{u}ᵒᵖ}
      {M N : (Pseudofunctor.ofPresheaf.{u + 1} Gcat.X).obj a} (φ : M ⟶ N),
      ((αapp a).toFunctor.map φ).arr = Gcat.e.app a.as M.down.as := fun φ =>
    GroupoidObject.Fiber.eqToHom_arr
      (GroupoidObject.Fiber.ext (Pseudofunctor.ofPresheaf.eq_of_hom φ))
  let αnat : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b),
      (Pseudofunctor.ofPresheaf.{u + 1} Gcat.X).map f ≫ αapp b ≅
        αapp a ≫ Gcat.toPseudofunctor.{u + 1}.map f :=
    fun {a b} f => Cat.Hom.isoMk (NatIso.ofComponents
      (fun M => eqToIso (by
        apply GroupoidObject.Fiber.ext
        simp only [Functor.comp_obj, Pseudofunctor.ofPresheaf_map_obj,
          GroupoidObject.toPseudofunctor_map_obj_as]
        exact hαapp_obj b _))
      (fun {M N} φ => by
        apply GroupoidObject.Fiber.hom_ext
        simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.comp_obj,
          Functor.toCatHom_toFunctor, GroupoidObject.toPseudofunctor_comp_arr]
        simp only [hαapp_map_arr]
        simp [hαapp_obj, hαapp_map_arr, eqToIso.hom, ← NatTrans.naturality_apply]
        refine ((congrArg GroupoidObject.Fiber.Hom.arr (eqToIso.hom _)).trans
          (GroupoidObject.Fiber.eqToHom_arr _)).trans ?_
        symm
        refine ((congrArg GroupoidObject.Fiber.Hom.arr (eqToIso.hom _)).trans
          (GroupoidObject.Fiber.eqToHom_arr _)).trans ?_
        congr 1
        simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj,
          GroupoidObject.toPseudofunctor_map_obj_as, hαapp_obj,
          Pseudofunctor.ofPresheaf_map_obj]
        exact (hαapp_obj b ⟨⟨Gcat.X.map f.as M.down.as⟩⟩).trans
          ((congrArg (Gcat.X.map f.as) (Discrete.eq_of_hom φ)).trans
            (hαapp_obj b ⟨⟨Gcat.X.map f.as N.down.as⟩⟩).symm)))
  have hαnat_arr : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
      (M : (Pseudofunctor.ofPresheaf.{u + 1} Gcat.X).obj a),
      ((αnat f).hom.toNatTrans.app M).arr =
        Gcat.e.app b.as (Gcat.X.map f.as M.down.as) := by
    intro a b f M
    have h1 : (αnat f).hom.toNatTrans.app M =
        eqToHom (GroupoidObject.Fiber.ext (by
          simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.toCatHom_toFunctor,
            Pseudofunctor.ofPresheaf_map_obj, GroupoidObject.toPseudofunctor_map_obj_as]
          exact hαapp_obj b _)) := rfl
    rw [h1]
    refine (GroupoidObject.Fiber.eqToHom_arr _).trans
      (congrArg (fun x => Gcat.e.app b.as x) ?_)
    rw [Cat.Hom.comp_toFunctor, Functor.comp_obj, hαapp_obj,
      Pseudofunctor.ofPresheaf_map_obj]
  have hmapComp_arr : ∀ {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
      (Y : Gcat.toPseudofunctor.{u + 1}.obj a),
      (((Gcat.toPseudofunctor.{u + 1}.mapComp f g).hom.toNatTrans.app Y).arr =
        Gcat.e.app c.as (Gcat.X.map (f ≫ g).as Y.as)) := by
    intro a b c f g Y
    rw [← Pseudofunctor.mapComp'_eq_mapComp, GroupoidObject.toPseudofunctor_mapComp',
      eqToIso.hom]
    refine Eq.trans (congrArg GroupoidObject.Fiber.Hom.arr (Cat.eqToHom_app _ _ _ _)) ?_
    refine Eq.trans (GroupoidObject.Fiber.eqToHom_arr _) ?_
    congr 1
    rw [GroupoidObject.toPseudofunctor_map_obj_as]
  let α : (Pseudofunctor.ofPresheaf.{u + 1} Gcat.X).StrongTrans
      Gcat.toPseudofunctor.{u + 1} :=
    { app := αapp
      naturality := αnat
      naturality_naturality := fun η =>
        Pseudofunctor.naturality_naturality_of_locallyDiscrete _ _ αapp αnat η
      naturality_id := fun a =>
        Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
          (fun M => by
            apply GroupoidObject.Fiber.hom_ext
            simp only [GroupoidObject.toPseudofunctor_comp_arr, hαnat_arr, hαapp_map_arr]
            simp [GroupoidObject.toPseudofunctor_mapId, Functor.toPseudofunctor'_mapId,
              hαapp_obj]
            refine (congrArg GroupoidObject.Fiber.Hom.arr (eqToHom_app _ _)).trans
              (GroupoidObject.Fiber.eqToHom_arr _) |>.trans ?_
            congr 1
            rw [GroupoidObject.toPseudofunctor_map_obj_as, hαapp_obj]
            simp)
      naturality_comp := fun f g =>
        Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _
          (fun M => by
            apply GroupoidObject.Fiber.hom_ext
            simp only [GroupoidObject.toPseudofunctor_comp_arr, hαnat_arr, hαapp_map_arr]
            simp [GroupoidObject.toPseudofunctor_mapComp', Functor.toPseudofunctor'_mapComp,
              hαapp_obj, ← NatTrans.naturality_apply]
            rw [hmapComp_arr]
            refine Eq.trans ?_
              (GroupoidObject.toPseudofunctor_map_map_arr g
                ((αnat f).hom.toNatTrans.app M)).symm
            rw [hαnat_arr]
            simp [hαapp_obj, ← NatTrans.naturality_apply]) }
  let a0 : StackInGroupoids.Hom (schemeStack U') W0 :=
    α.vcomp (TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
      Gcat.toPseudofunctor.{u + 1})
  -- The atlas at a scheme is the composite of `α` with the stackification unit
  -- `toObjFunctor`, and `a0` is the composite strong transformation.
  have ha0fun : ∀ T : Scheme.{u}, (a0.app ⟨op T⟩).toFunctor =
      (αapp ⟨op T⟩).toFunctor ⋙
        TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T := fun T => rfl
  have hαnat_inv_arr : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
      (M : (Pseudofunctor.ofPresheaf.{u + 1} Gcat.X).obj a),
      ((αnat f).inv.toNatTrans.app M).arr =
        Gcat.e.app b.as (Gcat.X.map f.as M.down.as) := by
    intro a b f M
    have h1 : (αnat f).inv.toNatTrans.app M =
        eqToHom (GroupoidObject.Fiber.ext (by
          simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.toCatHom_toFunctor,
            Pseudofunctor.ofPresheaf_map_obj, GroupoidObject.toPseudofunctor_map_obj_as]
          exact hαapp_obj b _)).symm := rfl
    rw [h1]
    refine (GroupoidObject.Fiber.eqToHom_arr _).trans ?_
    congr 1
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.toCatHom_toFunctor,
      Pseudofunctor.ofPresheaf_map_obj, GroupoidObject.toPseudofunctor_map_obj_as]
    exact congrArg (Gcat.X.map f.as) (hαapp_obj a M)
  have ha0nat_hom : ∀ {T S : Scheme.{u}} (u : (op T : Scheme.{u}ᵒᵖ) ⟶ op S)
      (X : (schemeStack U').toSchPseudofunctor.obj ⟨op T⟩),
      ((a0.naturality u.toLoc).hom.toNatTrans.app X) =
        ((TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
            Gcat.toPseudofunctor.{u + 1}).app ⟨op S⟩).toFunctor.map
            ((α.naturality u.toLoc).hom.toNatTrans.app X) ≫
          ((TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
            Gcat.toPseudofunctor.{u + 1}).naturality u.toLoc).hom.toNatTrans.app
            ((α.app ⟨op T⟩).toFunctor.obj X) := by
    intro T S u X
    exact Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _
  have ha0nat_inv : ∀ {T S : Scheme.{u}} (u : (op T : Scheme.{u}ᵒᵖ) ⟶ op S)
      (X : (schemeStack U').toSchPseudofunctor.obj ⟨op T⟩),
      ((a0.naturality u.toLoc).inv.toNatTrans.app X) =
        ((TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
            Gcat.toPseudofunctor.{u + 1}).naturality u.toLoc).inv.toNatTrans.app
            ((α.app ⟨op T⟩).toFunctor.obj X) ≫
          ((TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
            Gcat.toPseudofunctor.{u + 1}).app ⟨op S⟩).toFunctor.map
            ((α.naturality u.toLoc).inv.toNatTrans.app X) := by
    intro T S u X
    exact Pseudofunctor.StrongTrans.comp_naturality_inv_app _ _ _ _
  have htoStackNat_hom : ∀ {T S : Scheme.{u}} (u : (op T : Scheme.{u}ᵒᵖ) ⟶ op S)
      (M : Gcat.toPseudofunctor.{u + 1}.obj ⟨op T⟩),
      ((TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1}).naturality u.toLoc).hom.toNatTrans.app M =
        (TauCeti.Stack.toStackificationNatIso.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} u.unop).hom.app M :=
    fun u M => TauCeti.Stack.toStackification_naturality_hom_toNatTrans_app.{u, u, u + 1}
      Scheme.fppfTopology Gcat.toPseudofunctor.{u + 1} u.toLoc M
  have htoStackNat_inv : ∀ {T S : Scheme.{u}} (u : (op T : Scheme.{u}ᵒᵖ) ⟶ op S)
      (M : Gcat.toPseudofunctor.{u + 1}.obj ⟨op T⟩),
      ((TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1}).naturality u.toLoc).inv.toNatTrans.app M =
        (TauCeti.Stack.toStackificationNatIso.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} u.unop).inv.app M :=
    fun u M => TauCeti.Stack.toStackification_naturality_inv_toNatTrans_app.{u, u, u + 1}
      Scheme.fppfTopology Gcat.toPseudofunctor.{u + 1} u.toLoc M
  -- Application formulas for the structure maps of `Gcat`: they are precomposition in schemes.
  have he_app : ∀ {T : Scheme.{u}} (x : T ⟶ U'), Gcat.e.app (op T) x = x ≫ GP.unit :=
    fun x => rfl
  have hs_app : ∀ {T : Scheme.{u}} (g : T ⟶ P), Gcat.s.app (op T) g = g ≫ GP.source :=
    fun g => rfl
  have ht_app : ∀ {T : Scheme.{u}} (g : T ⟶ P), Gcat.t.app (op T) g = g ≫ GP.target :=
    fun g => rfl
  have hi_app : ∀ {T : Scheme.{u}} (g : T ⟶ P), Gcat.i.app (op T) g = g ≫ GP.inverse :=
    fun g => rfl
  have hc_app : ∀ {T : Scheme.{u}} (f g : T ⟶ P) (h : f ≫ GP.target = g ≫ GP.source),
      Gcat.c f g h = pullback.lift f g h ≫ GP.composition := fun f g h => rfl
  have hRmap : ∀ {T S : Scheme.{u}} (u : (op T : Scheme.{u}ᵒᵖ) ⟶ op S) (g : T ⟶ P),
      Gcat.R.map u g = u.unop ≫ g := fun u g => rfl
  have hαapp_eq : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (α.app a) = αapp a := fun a => rfl
  have hαnat_eq : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b),
      α.naturality f = αnat f := fun f => rfl
  -- The morphism of the prestack fibre attached to an arrow of `P`, and its isomorphism.
  let φhom : ∀ {T : Scheme.{u}} (g : T ⟶ P),
      ((αapp ⟨op T⟩).toFunctor.obj ⟨⟨g ≫ GP.source⟩⟩ ⟶
        (αapp ⟨op T⟩).toFunctor.obj ⟨⟨g ≫ GP.target⟩⟩) :=
    fun {T} g => ⟨g, rfl, rfl⟩
  have hφhom_arr : ∀ {T : Scheme.{u}} (g : T ⟶ P), (φhom g).arr = g := fun g => rfl
  let Φiso : ∀ {T : Scheme.{u}} (g : T ⟶ P),
      ((αapp ⟨op T⟩).toFunctor.obj ⟨⟨g ≫ GP.source⟩⟩ ≅
        (αapp ⟨op T⟩).toFunctor.obj ⟨⟨g ≫ GP.target⟩⟩) :=
    fun {T} g => ⟨φhom g, inv (φhom g), by simp, by simp⟩
  have hΦhom : ∀ {T : Scheme.{u}} (g : T ⟶ P), (Φiso g).hom = φhom g := fun g => rfl
  -- The object of the categorical pullback attached to an arrow of `P`.
  let equivObj : ∀ {T : Scheme.{u}} (g : T ⟶ P),
      CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor :=
    fun {T} g => ⟨⟨⟨g ≫ GP.source⟩⟩, ⟨⟨g ≫ GP.target⟩⟩,
      (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
        Gcat.toPseudofunctor.{u + 1} T).mapIso (Φiso g)⟩
  have hequivObj : ∀ {T : Scheme.{u}} (g : T ⟶ P), equivObj g =
      ⟨⟨⟨g ≫ GP.source⟩⟩, ⟨⟨g ≫ GP.target⟩⟩,
        (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T).mapIso (Φiso g)⟩ := fun g => rfl
  have hequivObj_iso_hom : ∀ {T : Scheme.{u}} (g : T ⟶ P), (equivObj g).iso.hom =
      (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
        Gcat.toPseudofunctor.{u + 1} T).map (φhom g) := fun g => rfl
  have hequivObj_fst : ∀ {T : Scheme.{u}} (g : T ⟶ P),
      (equivObj g).fst = ⟨⟨g ≫ GP.source⟩⟩ := fun g => rfl
  have hequivObj_snd : ∀ {T : Scheme.{u}} (g : T ⟶ P),
      (equivObj g).snd = ⟨⟨g ≫ GP.target⟩⟩ := fun g => rfl
  -- Two objects of the pullback whose structure isomorphisms come from the prestack are
  -- isomorphic as soon as the prestack morphisms agree after the identity-arrow transports.
  have mkIso_of_hpre : ∀ {T : Scheme.{u}}
      {c d : CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor}
      (ψc : (αapp ⟨op T⟩).toFunctor.obj c.fst ⟶ (αapp ⟨op T⟩).toFunctor.obj c.snd)
      (ψd : (αapp ⟨op T⟩).toFunctor.obj d.fst ⟶ (αapp ⟨op T⟩).toFunctor.obj d.snd)
      (hc : c.iso.hom =
        (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T).map ψc)
      (hd : d.iso.hom =
        (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T).map ψd)
      (efst : c.fst = d.fst) (esnd : c.snd = d.snd)
      (hpre : eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj efst) ≫ ψd =
        ψc ≫ eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj esnd)),
      Nonempty (c ≅ d) := by
    intro T c d ψc ψd hc hd efst esnd hpre
    refine ⟨Limits.CategoricalPullback.mkIso (eqToIso efst) (eqToIso esnd) ?_⟩
    have hmap := congrArg
      (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
        Gcat.toPseudofunctor.{u + 1} T).map hpre
    rw [Functor.map_comp, Functor.map_comp] at hmap
    have step1 : (a0.app ⟨op T⟩).toFunctor.map (eqToHom efst) =
        (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T).map
          (eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj efst)) := by
      show ((αapp ⟨op T⟩).toFunctor ⋙
        TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T).map (eqToHom efst) = _
      rw [Functor.comp_map ((αapp ⟨op T⟩).toFunctor)
        (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T) (eqToHom efst),
        eqToHom_map ((αapp ⟨op T⟩).toFunctor) efst]
    have step2 : (a0.app ⟨op T⟩).toFunctor.map (eqToHom esnd) =
        (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T).map
          (eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj esnd)) := by
      show ((αapp ⟨op T⟩).toFunctor ⋙
        TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T).map (eqToHom esnd) = _
      rw [Functor.comp_map ((αapp ⟨op T⟩).toFunctor)
        (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T) (eqToHom esnd),
        eqToHom_map ((αapp ⟨op T⟩).toFunctor) esnd]
    show (a0.app ⟨op T⟩).toFunctor.map (eqToHom efst) ≫ d.iso.hom =
      c.iso.hom ≫ (a0.app ⟨op T⟩).toFunctor.map (eqToHom esnd)
    rw [step1, step2, hc, hd]
    exact hmap
  -- The comparison functor on each fibre, from the discrete category on the arrows of `P`.
  let equivFun : ∀ b : Scheme.{u}ᵒᵖ,
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)).obj ⟨b⟩ ⥤
        CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor :=
    fun b =>
      { obj := fun X => equivObj (Pseudofunctor.ofPresheaf.objEquiv b X)
        map := fun {X Y} φ => by
          obtain ⟨⟨gX⟩⟩ := X
          obtain ⟨⟨gY⟩⟩ := Y
          have hg : gX = gY := Pseudofunctor.ofPresheaf.eq_of_hom φ
          subst hg
          exact 𝟙 _
        map_id := fun X => by
          haveI : IsDiscrete ((schemeStack U').toSchPseudofunctor.obj ⟨b⟩) :=
            TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
          apply Limits.CategoricalPullback.hom_ext <;> exact Subsingleton.elim _ _
        map_comp := fun {X Y Z} φ ψ => by
          haveI : IsDiscrete ((schemeStack U').toSchPseudofunctor.obj ⟨b⟩) :=
            TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
          apply Limits.CategoricalPullback.hom_ext <;> exact Subsingleton.elim _ _ }
  have hequivFun_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (X : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)).obj ⟨b⟩),
      (equivFun b).obj X = equivObj (Pseudofunctor.ofPresheaf.objEquiv b X) :=
    fun b X => rfl
  -- The representing algebraic space: the functor of points of `P` with this comparison.
  let R0rep : SpaceRep a0 a0 :=
    { space := yoneda.obj P
      isAlgebraicSpace :=
        TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj P
      equiv := equivFun
      isEquivalence := fun b => by
        obtain ⟨T⟩ := b
        haveI hff := TauCeti.Stack.Stackification.Obj.fullyFaithfulToObjFunctor.{u}
          Scheme.fppfTopology Gcat.toPseudofunctor.{u + 1} T
        haveI : (equivFun (op T)).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
        haveI : (equivFun (op T)).Full := ⟨fun {X Y} ψ => by
          obtain ⟨⟨gX⟩⟩ := X
          obtain ⟨⟨gY⟩⟩ := Y
          have hwpre : (αapp ⟨op T⟩).toFunctor.map ψ.fst ≫ φhom gY =
              φhom gX ≫ (αapp ⟨op T⟩).toFunctor.map ψ.snd := by
            haveI := hff.faithful
            apply Functor.Faithful.map_injective
              (F := TauCeti.Stack.Stackification.Obj.toObjFunctor.{u}
                Scheme.fppfTopology Gcat.toPseudofunctor.{u + 1} T)
            have hw : (a0.app ⟨op T⟩).toFunctor.map ψ.fst ≫ (equivObj gY).iso.hom =
                (equivObj gX).iso.hom ≫ (a0.app ⟨op T⟩).toFunctor.map ψ.snd := ψ.w
            have hw2 : (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u}
                  Scheme.fppfTopology Gcat.toPseudofunctor.{u + 1} T).map
                  ((αapp ⟨op T⟩).toFunctor.map ψ.fst) ≫
                (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                  Gcat.toPseudofunctor.{u + 1} T).map (φhom gY) =
              (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                  Gcat.toPseudofunctor.{u + 1} T).map (φhom gX) ≫
                (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                  Gcat.toPseudofunctor.{u + 1} T).map
                  ((αapp ⟨op T⟩).toFunctor.map ψ.snd) := hw
            exact ((TauCeti.Stack.Stackification.Obj.toObjFunctor.{u}
                Scheme.fppfTopology Gcat.toPseudofunctor.{u + 1} T).map_comp _ _).trans
              (hw2.trans ((TauCeti.Stack.Stackification.Obj.toObjFunctor.{u}
                Scheme.fppfTopology Gcat.toPseudofunctor.{u + 1} T).map_comp _ _).symm)
          have hαfst : ((αapp ⟨op T⟩).toFunctor.map ψ.fst).arr =
              Gcat.e.app (op T) (gX ≫ GP.source) := hαapp_map_arr ψ.fst
          have hαsnd : ((αapp ⟨op T⟩).toFunctor.map ψ.snd).arr =
              Gcat.e.app (op T) (gX ≫ GP.target) := hαapp_map_arr ψ.snd
          have harr1 : ((αapp ⟨op T⟩).toFunctor.map ψ.fst ≫ φhom gY).arr = gY := by
            refine ((GroupoidObject.toPseudofunctor_comp_arr _ _).trans ?_)
            refine Eq.trans ?_ (Gcat.e_c' (gX ≫ GP.source) gY ?_)
            · congr 1
            · refine (Gcat.t_e _).trans ?_
              exact (Pseudofunctor.ofPresheaf.eq_of_hom ψ.fst).trans (hs_app gY).symm
          have harr2 : (φhom gX ≫ (αapp ⟨op T⟩).toFunctor.map ψ.snd).arr = gX := by
            refine ((GroupoidObject.toPseudofunctor_comp_arr _ _).trans ?_)
            refine Eq.trans ?_ (Gcat.c_e' gX (gY ≫ GP.target) ?_)
            · congr 1
              exact hαsnd.trans (congrArg (Gcat.e.app (op T))
                (Pseudofunctor.ofPresheaf.eq_of_hom ψ.snd))
            · refine (ht_app gX).trans ?_
              exact (Pseudofunctor.ofPresheaf.eq_of_hom ψ.snd).trans (Gcat.s_e _).symm
          have hg : gX = gY :=
            ((harr1.symm.trans (congrArg GroupoidObject.Fiber.Hom.arr hwpre)).trans
              harr2).symm
          refine ⟨Pseudofunctor.ofPresheaf.homMk hg, ?_⟩
          haveI : IsDiscrete ((schemeStack U').toSchPseudofunctor.obj ⟨op T⟩) :=
            TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
          apply Limits.CategoricalPullback.hom_ext <;> exact Subsingleton.elim _ _⟩
        haveI : (equivFun (op T)).EssSurj := ⟨fun c => by
          obtain ⟨cf, cs, ciso⟩ := c
          haveI := hff.full
          obtain ⟨ψ, hψ⟩ := (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u}
            Scheme.fppfTopology Gcat.toPseudofunctor.{u + 1} T).map_surjective
            (show (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} T).obj
                  ((αapp ⟨op T⟩).toFunctor.obj cf) ⟶
              (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} T).obj
                  ((αapp ⟨op T⟩).toFunctor.obj cs) from ciso.hom)
          have hs : ψ.arr ≫ GP.source = Pseudofunctor.ofPresheaf.objEquiv (op T) cf :=
            ψ.s_arr
          have ht : ψ.arr ≫ GP.target = Pseudofunctor.ofPresheaf.objEquiv (op T) cs :=
            ψ.t_arr
          have efst : (equivObj ψ.arr).fst = cf :=
            (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective hs
          have esnd : (equivObj ψ.arr).snd = cs :=
            (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective ht
          have hpre : eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj efst) ≫ ψ =
              φhom ψ.arr ≫ eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj esnd) := by
            apply GroupoidObject.Fiber.hom_ext
            simp only [hequivObj_fst, hequivObj_snd,
              GroupoidObject.toPseudofunctor_comp_arr,
              GroupoidObject.toPseudofunctor_eqToHom_arr, hφhom_arr,
              GroupoidObject.e_c', GroupoidObject.c_e']
          refine ⟨(Pseudofunctor.ofPresheaf.objEquiv (op T)).symm ψ.arr,
            ⟨?_⟩⟩
          rw [hequivFun_obj]
          simp only [Equiv.apply_symm_apply]
          exact (mkIso_of_hpre (c := equivObj ψ.arr) (d := ⟨cf, cs, ciso⟩)
            (φhom ψ.arr) ψ (hequivObj_iso_hom ψ.arr) hψ.symm
            efst esnd hpre).some⟩
        exact ⟨inferInstance, inferInstance, inferInstance⟩
      naturality := fun {b b'} u => by
        obtain ⟨T⟩ := b
        obtain ⟨S⟩ := b'
        refine NatIso.ofComponents (fun X => ?_) (fun {X Y} φ => ?_)
        · obtain ⟨⟨g⟩⟩ := X
          have hRiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj
                (equivObj g)).iso.hom =
              (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} S).map
                  (((α.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g ≫ GP.source⟩⟩) ≫
                    ((Gcat.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (φhom g)) ≫
                    ((α.naturality u.toLoc).inv.toNatTrans.app ⟨⟨g ≫ GP.target⟩⟩)) := by
            have hWmap : ((W0.toSchPseudofunctor).map u.toLoc).toFunctor =
                TauCeti.Stack.Stackification.Obj.pullFunctor.{u} Scheme.fppfTopology
                  Gcat.toPseudofunctor.{u + 1} u.unop := rfl
            rw [TauCeti.Stack.twoFiberProduct.map_obj_iso,
              TauCeti.Stack.twoFiberProduct.mapIso_hom, hequivObj_iso_hom,
              ha0nat_hom, ha0nat_inv, htoStackNat_hom, htoStackNat_inv]
            have hnat := (TauCeti.Stack.toStackificationNatIso.{u} Scheme.fppfTopology
              Gcat.toPseudofunctor.{u + 1} u.unop).hom.naturality (φhom g)
            have hcancel := (TauCeti.Stack.toStackificationNatIso.{u} Scheme.fppfTopology
              Gcat.toPseudofunctor.{u + 1} u.unop).hom_inv_id_app
              ((αapp ⟨op T⟩).toFunctor.obj ⟨⟨g ≫ GP.target⟩⟩)
            set A1 := ((TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1}).app ⟨op S⟩).toFunctor.map
                ((α.naturality u.toLoc).hom.toNatTrans.app (equivObj g).fst) with hA1
            set B := (TauCeti.Stack.toStackificationNatIso.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} u.unop).hom.app
                ((α.app ⟨op T⟩).toFunctor.obj (equivObj g).fst) with hB
            set C := ((W0.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                  Gcat.toPseudofunctor.{u + 1} T).map (φhom g))) with hC
            set D := (TauCeti.Stack.toStackificationNatIso.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} u.unop).inv.app
                ((α.app ⟨op T⟩).toFunctor.obj (equivObj g).snd) with hD
            set E := ((TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1}).app ⟨op S⟩).toFunctor.map
                ((α.naturality u.toLoc).inv.toNatTrans.app (equivObj g).snd) with hE
            set A' := (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} S).map
                ((α.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g ≫ GP.source⟩⟩) with hA'
            set B' := (TauCeti.Stack.toStackificationNatIso.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} u.unop).hom.app
                ((αapp ⟨op T⟩).toFunctor.obj ⟨⟨g ≫ GP.source⟩⟩) with hB'
            set Bt := (TauCeti.Stack.toStackificationNatIso.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} u.unop).hom.app
                ((αapp ⟨op T⟩).toFunctor.obj ⟨⟨g ≫ GP.target⟩⟩) with hBt
            set C' := (TauCeti.Stack.Stackification.Obj.pullFunctor.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} u.unop).map
                ((TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                  Gcat.toPseudofunctor.{u + 1} T).map (φhom g)) with hC'
            set D' := (TauCeti.Stack.toStackificationNatIso.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} u.unop).inv.app
                ((αapp ⟨op T⟩).toFunctor.obj ⟨⟨g ≫ GP.target⟩⟩) with hD'
            set E' := (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} S).map
                ((α.naturality u.toLoc).inv.toNatTrans.app ⟨⟨g ≫ GP.target⟩⟩) with hE'
            set P' := (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} S).map
                ((Gcat.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (φhom g)) with hP'
            refine Eq.trans ((Category.assoc _ _ _).trans rfl) ?_
            refine Eq.trans (congrArg (fun x => A' ≫ x) (Category.assoc _ _ _).symm) ?_
            refine Eq.trans (congrArg (fun x => A' ≫ (x ≫ (D' ≫ E'))) hnat.symm) ?_
            refine Eq.trans (congrArg (fun x => A' ≫ x) (Category.assoc _ _ _)) ?_
            refine Eq.trans (congrArg (fun x => A' ≫ x) (congrArg (fun x => P' ≫ x)
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ E') hcancel).trans (Category.id_comp E'))))) ?_
            simp only [hA', hP', hE']
            rw [← Functor.map_comp, ← Functor.map_comp]
          have efst : (equivObj (u.unop ≫ g)).fst =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj (equivObj g)).fst := by
            rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
            show (⟨⟨(u.unop ≫ g) ≫ GP.source⟩⟩ :
                (schemeStack U').toSchPseudofunctor.obj ⟨op S⟩) =
              ⟨⟨u.unop ≫ (g ≫ GP.source)⟩⟩
            rw [Category.assoc]
          have esnd : (equivObj (u.unop ≫ g)).snd =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj (equivObj g)).snd := by
            rw [TauCeti.Stack.twoFiberProduct.map_obj_snd]
            show (⟨⟨(u.unop ≫ g) ≫ GP.target⟩⟩ :
                (schemeStack U').toSchPseudofunctor.obj ⟨op S⟩) =
              ⟨⟨u.unop ≫ (g ≫ GP.target)⟩⟩
            rw [Category.assoc]
          have hpre : eqToHom (congrArg (αapp ⟨op S⟩).toFunctor.obj efst) ≫
                (((α.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g ≫ GP.source⟩⟩) ≫
                  ((Gcat.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (φhom g)) ≫
                  ((α.naturality u.toLoc).inv.toNatTrans.app ⟨⟨g ≫ GP.target⟩⟩)) =
              φhom (u.unop ≫ g) ≫ eqToHom (congrArg (αapp ⟨op S⟩).toFunctor.obj esnd) := by
            apply GroupoidObject.Fiber.hom_ext
            have hinner : (((Gcat.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map
                  (φhom g)) ≫
                ((α.naturality u.toLoc).inv.toNatTrans.app
                  ⟨⟨g ≫ GP.target⟩⟩)).arr = u.unop ≫ g := by
              refine ((GroupoidObject.toPseudofunctor_comp_arr _ _).trans ?_)
              refine Eq.trans ?_ (Gcat.c_e' (u.unop ≫ g)
                (Gcat.X.map u (g ≫ GP.target)) ?_)
              · congr 1
                · rw [GroupoidObject.toPseudofunctor_map_map_arr, hφhom_arr, hRmap]
                  rfl
                · exact hαnat_inv_arr u.toLoc ⟨⟨g ≫ GP.target⟩⟩
              · refine (ht_app _).trans ?_
                exact (Category.assoc _ _ _).trans (Gcat.s_e _).symm
            have hψRarr : (((α.naturality u.toLoc).hom.toNatTrans.app
                  ⟨⟨g ≫ GP.source⟩⟩) ≫
                ((Gcat.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (φhom g)) ≫
                ((α.naturality u.toLoc).inv.toNatTrans.app
                  ⟨⟨g ≫ GP.target⟩⟩)).arr = u.unop ≫ g := by
              refine ((GroupoidObject.toPseudofunctor_comp_arr _ _).trans ?_)
              refine Eq.trans ?_ (Gcat.e_c' (Gcat.X.map u (g ≫ GP.source))
                (u.unop ≫ g) ?_)
              · congr 1
                · exact hαnat_arr u.toLoc ⟨⟨g ≫ GP.source⟩⟩
              · refine (Gcat.t_e _).trans ?_
                exact (Category.assoc _ _ _).symm.trans (hs_app _).symm
            have hL : (eqToHom (congrArg (αapp ⟨op S⟩).toFunctor.obj efst) ≫
                  (((α.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g ≫ GP.source⟩⟩) ≫
                    ((Gcat.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (φhom g)) ≫
                    ((α.naturality u.toLoc).inv.toNatTrans.app
                      ⟨⟨g ≫ GP.target⟩⟩))).arr = u.unop ≫ g := by
              refine ((GroupoidObject.toPseudofunctor_comp_arr _ _).trans ?_)
              refine Eq.trans ?_ (Gcat.e_c'
                (((αapp ⟨op S⟩).toFunctor.obj (equivObj (u.unop ≫ g)).fst).as)
                (u.unop ≫ g) ?_)
              · congr 1
              · refine (Gcat.t_e _).trans ?_
                exact (hs_app _).symm
            have hR : (φhom (u.unop ≫ g) ≫
                  eqToHom (congrArg (αapp ⟨op S⟩).toFunctor.obj esnd)).arr =
                u.unop ≫ g := by
              refine ((GroupoidObject.toPseudofunctor_comp_arr _ _).trans ?_)
              refine Eq.trans ?_ (Gcat.c_e' (u.unop ≫ g)
                (((αapp ⟨op S⟩).toFunctor.obj
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj
                    (equivObj g)).snd).as) ?_)
              · congr 1
              · refine (ht_app _).trans ?_
                exact (Category.assoc _ _ _).trans (Gcat.s_e _).symm
            exact hL.trans hR.symm
          exact (mkIso_of_hpre (c := equivObj (u.unop ≫ g))
            (d := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj (equivObj g))
            (φhom (u.unop ≫ g))
            (((α.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g ≫ GP.source⟩⟩) ≫
              ((Gcat.toPseudofunctor.{u + 1}.map u.toLoc).toFunctor.map (φhom g)) ≫
              ((α.naturality u.toLoc).inv.toNatTrans.app ⟨⟨g ≫ GP.target⟩⟩))
            (hequivObj_iso_hom _) hRiso efst esnd hpre).some
        · haveI : IsDiscrete ((schemeStack U').toSchPseudofunctor.obj ⟨op S⟩) :=
            TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
          apply Limits.CategoricalPullback.hom_ext <;> exact Subsingleton.elim _ _ }
  have hobjOf : ∀ {T : Scheme.{u}} (g : T ⟶ P), SpaceRep.objOf R0rep g = equivObj g :=
    fun g => rfl
  refine ⟨W0, a0, R0rep, Iso.refl _, ?_, ?_, ?_, ?_⟩
  · ext b g
    show R0rep.toSource.app b g = g ≫ GP.source
    rw [SpaceRep.toSource_app]
    rfl
  · ext b g
    show R0rep.toBase.app b g = g ≫ GP.target
    rw [SpaceRep.toBase_app]
    rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro T m
      show m ≫ GP.unit =
        R0rep.pointOf ⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩
      rw [← R0rep.pointOf_objOf (m ≫ GP.unit), SpaceRep.pointOf_eq_iff, hobjOf]
      have efst : (equivObj (m ≫ GP.unit)).fst = ⟨⟨m⟩⟩ := by
        show (⟨⟨(m ≫ GP.unit) ≫ GP.source⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj ⟨op T⟩) = ⟨⟨m⟩⟩
        rw [show (m ≫ GP.unit) ≫ GP.source = m from by
          rw [Category.assoc, GP.unit_source, Category.comp_id]]
      have esnd : (equivObj (m ≫ GP.unit)).snd = ⟨⟨m⟩⟩ := by
        show (⟨⟨(m ≫ GP.unit) ≫ GP.target⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj ⟨op T⟩) = ⟨⟨m⟩⟩
        rw [show (m ≫ GP.unit) ≫ GP.target = m from by
          rw [Category.assoc, GP.unit_target, Category.comp_id]]
      have hpre : eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj efst) ≫
            (𝟙 ((αapp ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩)) =
          φhom (m ≫ GP.unit) ≫ eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj esnd) := by
        apply GroupoidObject.Fiber.hom_ext
        simp only [hequivObj_fst, hequivObj_snd,
          GroupoidObject.toPseudofunctor_comp_arr,
          GroupoidObject.toPseudofunctor_eqToHom_arr,
          GroupoidObject.toPseudofunctor_id_arr, hφhom_arr, hαapp_obj,
          GroupoidObject.e_c', GroupoidObject.c_e']
        rw [hαapp_obj ⟨op T⟩ ⟨⟨(m ≫ GP.unit) ≫ GP.source⟩⟩, he_app,
          Category.assoc m GP.unit GP.source, GP.unit_source, Category.comp_id]
      exact mkIso_of_hpre (c := equivObj (m ≫ GP.unit))
        (d := ⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩) (φhom (m ≫ GP.unit))
        (𝟙 ((αapp ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩)) (hequivObj_iso_hom _)
        ((TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} T).map_id _).symm
        efst esnd hpre
    · intro T g
      show g ≫ GP.inverse = R0rep.pointOf
        ⟨(R0rep.objOf g).snd, (R0rep.objOf g).fst, (R0rep.objOf g).iso.symm⟩
      rw [← R0rep.pointOf_objOf (g ≫ GP.inverse), SpaceRep.pointOf_eq_iff]
      show Nonempty (equivObj (g ≫ GP.inverse) ≅
        ⟨(equivObj g).snd, (equivObj g).fst, (equivObj g).iso.symm⟩)
      have efst : (equivObj (g ≫ GP.inverse)).fst = (equivObj g).snd := by
        show (⟨⟨(g ≫ GP.inverse) ≫ GP.source⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj ⟨op T⟩) = ⟨⟨g ≫ GP.target⟩⟩
        rw [Category.assoc, GP.inverse_source]
      have esnd : (equivObj (g ≫ GP.inverse)).snd = (equivObj g).fst := by
        show (⟨⟨(g ≫ GP.inverse) ≫ GP.target⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj ⟨op T⟩) = ⟨⟨g ≫ GP.source⟩⟩
        rw [Category.assoc, GP.inverse_target]
      have hd : (⟨(equivObj g).snd, (equivObj g).fst, (equivObj g).iso.symm⟩ :
            CategoricalPullback (a0.app ⟨op T⟩).toFunctor
              (a0.app ⟨op T⟩).toFunctor).iso.hom =
          (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
            Gcat.toPseudofunctor.{u + 1} T).map (inv (φhom g)) := rfl
      have hpre : eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj efst) ≫
            inv (φhom g) =
          φhom (g ≫ GP.inverse) ≫
            eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj esnd) := by
        apply GroupoidObject.Fiber.hom_ext
        simp only [hequivObj_fst, hequivObj_snd,
          GroupoidObject.toPseudofunctor_comp_arr,
          GroupoidObject.toPseudofunctor_eqToHom_arr,
          GroupoidObject.toPseudofunctor_inv_arr, hφhom_arr, hαapp_obj,
          GroupoidObject.e_c', GroupoidObject.c_e']
        rw [hi_app]
      exact mkIso_of_hpre (c := equivObj (g ≫ GP.inverse))
        (d := ⟨(equivObj g).snd, (equivObj g).fst, (equivObj g).iso.symm⟩)
        (φhom (g ≫ GP.inverse)) (inv (φhom g))
        (hequivObj_iso_hom _) hd efst esnd hpre
    · intro T p q h hmid
      show pullback.lift p q h ≫ GP.composition = R0rep.pointOf
        ⟨(R0rep.objOf p).fst, (R0rep.objOf q).snd,
          (R0rep.objOf p).iso ≪≫
            eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj hmid) ≪≫
            (R0rep.objOf q).iso⟩
      rw [← R0rep.pointOf_objOf (pullback.lift p q h ≫ GP.composition),
        SpaceRep.pointOf_eq_iff]
      show Nonempty (equivObj (pullback.lift p q h ≫ GP.composition) ≅
        ⟨(equivObj p).fst, (equivObj q).snd,
          (equivObj p).iso ≪≫
            eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj hmid) ≪≫
            (equivObj q).iso⟩)
      have hmid' : (equivObj p).snd = (equivObj q).fst := hmid
      have efst : (equivObj (pullback.lift p q h ≫ GP.composition)).fst =
          (equivObj p).fst := by
        show (⟨⟨(pullback.lift p q h ≫ GP.composition) ≫ GP.source⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj ⟨op T⟩) = ⟨⟨p ≫ GP.source⟩⟩
        rw [Category.assoc, GP.composition_source, ← Category.assoc, pullback.lift_fst]
      have esnd : (equivObj (pullback.lift p q h ≫ GP.composition)).snd =
          (equivObj q).snd := by
        show (⟨⟨(pullback.lift p q h ≫ GP.composition) ≫ GP.target⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj ⟨op T⟩) = ⟨⟨q ≫ GP.target⟩⟩
        rw [Category.assoc, GP.composition_target, ← Category.assoc, pullback.lift_snd]
      have hd : (⟨(equivObj p).fst, (equivObj q).snd,
            (equivObj p).iso ≪≫
              eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj hmid) ≪≫
              (equivObj q).iso⟩ :
            CategoricalPullback (a0.app ⟨op T⟩).toFunctor
              (a0.app ⟨op T⟩).toFunctor).iso.hom =
          (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
            Gcat.toPseudofunctor.{u + 1} T).map
            (φhom p ≫ eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj hmid') ≫
              φhom q) := by
        have h1 : eqToHom (congrArg (a0.app ⟨op T⟩).toFunctor.obj hmid) =
            (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
              Gcat.toPseudofunctor.{u + 1} T).map
              (eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj hmid')) :=
          (eqToHom_map
            (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
              Gcat.toPseudofunctor.{u + 1} T)
            (congrArg (αapp ⟨op T⟩).toFunctor.obj hmid')).symm
        refine Eq.trans ((Iso.trans_hom _ _).trans
          ((congrArg (fun x => (equivObj p).iso.hom ≫ x) (Iso.trans_hom _ _)).trans
            (Category.assoc _ _ _).symm)) ?_
        refine Eq.trans (congrArg (fun x => ((equivObj p).iso.hom ≫ x) ≫
          (equivObj q).iso.hom) h1) ?_
        rw [hequivObj_iso_hom, hequivObj_iso_hom]
        exact (Category.assoc _ _ _).trans
          ((congrArg (fun x => (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u}
              Scheme.fppfTopology Gcat.toPseudofunctor.{u + 1} T).map (φhom p) ≫ x)
              ((TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
                Gcat.toPseudofunctor.{u + 1} T).map_comp _ _).symm).trans
            ((TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
              Gcat.toPseudofunctor.{u + 1} T).map_comp _ _).symm)
      have hpre : eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj efst) ≫
            (φhom p ≫ eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj hmid') ≫
              φhom q) =
          φhom (pullback.lift p q h ≫ GP.composition) ≫
            eqToHom (congrArg (αapp ⟨op T⟩).toFunctor.obj esnd) := by
        apply GroupoidObject.Fiber.hom_ext
        simp only [hequivObj_fst, hequivObj_snd,
          GroupoidObject.toPseudofunctor_comp_arr,
          GroupoidObject.toPseudofunctor_eqToHom_arr, hφhom_arr, hαapp_obj,
          GroupoidObject.e_c', GroupoidObject.c_e']
        rw [hc_app]
      exact mkIso_of_hpre (c := equivObj (pullback.lift p q h ≫ GP.composition))
        (d := ⟨(equivObj p).fst, (equivObj q).snd,
          (equivObj p).iso ≪≫
            eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj hmid) ≪≫
            (equivObj q).iso⟩)
        _ _ (hequivObj_iso_hom _) hd efst esnd hpre
  · intro T t
    set A : TauCeti.Stack.Stackification.Obj Scheme.fppfTopology
        Gcat.toPseudofunctor.{u + 1} T :=
      (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ with hA
    obtain ⟨R, hRmem, hR⟩ := TauCeti.Stack.stackification_locally_essSurj
      Scheme.fppfTopology Gcat.toPseudofunctor.{u + 1} A
    haveI : Precoverage.Small.{u} Scheme.fppfPrecoverage :=
      inferInstanceAs (Precoverage.Small.{u} (Scheme.precoverage _))
    obtain ⟨ι, Xι, fι, hmem, hle⟩ :=
      Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hRmem
    refine ⟨ι, Xι, fι, hmem, fun i => ?_⟩
    have hiR : R (fι i) := Sieve.ofArrows_le_iff.1 hle i
    obtain ⟨M, ⟨eM⟩⟩ := hR (fι i) hiR
    refine ⟨M.as, ⟨?_⟩⟩
    have hscheme : ((schemeStack T).toSchPseudofunctor.map (fι i).op.toLoc).toFunctor.obj
        ⟨⟨𝟙 T⟩⟩ = ⟨⟨fι i⟩⟩ := by
      show (⟨⟨fι i ≫ 𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op (Xι i)⟩) =
        ⟨⟨fι i⟩⟩
      rw [Category.comp_id]
    have ha0M : (a0.app ⟨op (Xι i)⟩).toFunctor.obj ⟨⟨M.as⟩⟩ =
        (TauCeti.Stack.Stackification.Obj.toObjFunctor.{u} Scheme.fppfTopology
          Gcat.toPseudofunctor.{u + 1} (Xι i)).obj M := rfl
    have hnat := (Cat.Hom.toNatIso (t.naturality (fι i).op.toLoc)).app ⟨⟨𝟙 T⟩⟩
    exact (eqToIso ha0M) ≪≫ eM.symm ≪≫ hnat.symm ≪≫
      eqToIso (congrArg (t.app ⟨op (Xι i)⟩).toFunctor.obj hscheme)

end HodgeAtoms.Stack
