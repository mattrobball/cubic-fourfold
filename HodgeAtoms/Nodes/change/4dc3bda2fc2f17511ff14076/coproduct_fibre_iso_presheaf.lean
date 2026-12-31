module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import Mathlib.AlgebraicGeometry.Limits
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representative of an object of the fibre of the 2-fibre product `h_S ×_X h_T` over `b`:
a morphism `b ⟶ S`, a morphism `b ⟶ T`, and an isomorphism in `X(b)` between their images. -/
abbrev coproductFibreRep {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ) : Type u :=
  Σ (φ : b.unop ⟶ S), Σ (ψ : b.unop ⟶ T),
    (a.app ⟨b⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm φ) ≅
      (t.app ⟨b⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm ψ)

/-- The object of the categorical pullback attached to a representative. -/
def coproductFibreRepObj {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b : Scheme.{u}ᵒᵖ} (r : coproductFibreRep a t b) :
    CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
  ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm r.1,
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm r.2.1, r.2.2⟩

/-- Two representatives are equivalent when their pullback objects are isomorphic:
the pullback along `coproductFibreRepObj` of Mathlib's isomorphism setoid on the
objects of the pullback category. -/
def coproductFibreRepSetoid {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ) : Setoid (coproductFibreRep a t b) :=
  Setoid.comap coproductFibreRepObj (CategoryTheory.isIsomorphicSetoid _)

/-- The representative attached to an object of the categorical pullback. -/
def coproductFibreRepOfObj {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    coproductFibreRep a t b :=
  ⟨Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b c.fst,
    Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b c.snd,
    eqToIso (congrArg ((a.app ⟨b⟩).toFunctor.obj) (Equiv.symm_apply_apply _ _)) ≪≫ c.iso ≪≫
      eqToIso (congrArg ((t.app ⟨b⟩).toFunctor.obj) (Equiv.symm_apply_apply _ _)).symm⟩

/-- The pullback object of the representative of `c` is isomorphic to `c`. -/
theorem coproductFibreRepObj_ofObj_iso {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    Nonempty (coproductFibreRepObj (coproductFibreRepOfObj c) ≅ c) := by
  have h₁ : (coproductFibreRepObj (coproductFibreRepOfObj c)).fst = c.fst :=
    Equiv.symm_apply_apply _ _
  have h₂ : (coproductFibreRepObj (coproductFibreRepOfObj c)).snd = c.snd :=
    Equiv.symm_apply_apply _ _
  refine ⟨CategoricalPullback.mkIso (eqToIso h₁) (eqToIso h₂) ?_⟩
  have hx : (coproductFibreRepObj (coproductFibreRepOfObj c)).iso =
      eqToIso (congrArg ((a.app ⟨b⟩).toFunctor.obj) h₁) ≪≫ c.iso ≪≫
        (eqToIso (congrArg ((t.app ⟨b⟩).toFunctor.obj) h₂)).symm := rfl
  rw [hx, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, eqToIso.hom,
    Iso.symm_hom, eqToIso.inv, eqToHom_map, eqToHom_map]
  simp

/-- Restriction of a representative along `w : b ⟶ b'`, through the restriction functor of the
2-fibre product. -/
def coproductFibreRepMap {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (r : coproductFibreRep a t b) :
    coproductFibreRep a t b' :=
  coproductFibreRepOfObj
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj (coproductFibreRepObj r))

/-- The pullback object of a restricted representative is isomorphic to the restriction of its
pullback object. -/
theorem coproductFibreRepObj_map_iso {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (r : coproductFibreRep a t b) :
    Nonempty (coproductFibreRepObj (coproductFibreRepMap w r) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj (coproductFibreRepObj r)) :=
  coproductFibreRepObj_ofObj_iso _

/-- The isomorphism classes of objects of a fibre of the 2-fibre product over `b` are
`u`-small: every object is isomorphic to the pullback object of its representative, and
representatives live in universe `u`. -/
instance coproductFibreIsoPresheafSmall {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ) :
    Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) := by
  refine small_of_surjective (f := fun r : coproductFibreRep a t b =>
    Quotient.mk _ (coproductFibreRepObj r)) ?_
  intro q
  induction q using Quotient.inductionOn with
  | _ c => exact ⟨coproductFibreRepOfObj c,
      Quotient.sound (coproductFibreRepObj_ofObj_iso c)⟩

/-- The presheaf of isomorphism classes of objects of the fibres of the 2-fibre product
`h_S ×_X h_T`: the project's iso-class presheaf at the fibres of the 2-fibre product, with
restriction induced by its restriction functors. Transparent (`abbrev`) so that the
iso-class lemmas `exists_isoClass_eq` and `map_isoClass` apply to it directly. -/
noncomputable abbrev coproductFibreIsoPresheaf {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor) :
    SchemePresheaf.{u} :=
  isoClassPresheaf
    (fun b : Scheme.{u}ᵒᵖ =>
      CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
    (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
    (fun b => twoFibreProductMapId a t b)
    (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl)

/-- A chosen object of the fibre of the 2-fibre product over `b` in a given isomorphism
class. -/
noncomputable def coproductFibreObjOfIsoClass {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    {b : Scheme.{u}ᵒᵖ} (x : (coproductFibreIsoPresheaf a t).obj b) :
    CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
  Classical.choose (exists_isoClass_eq _ _ _ x)

/-- The chosen object lies in the given isomorphism class. -/
theorem isoClass_coproductFibreObjOfIsoClass {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    {b : Scheme.{u}ᵒᵖ} (x : (coproductFibreIsoPresheaf a t).obj b) :
    isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
        (fun b => twoFibreProductMapId a t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl)
        (coproductFibreObjOfIsoClass a t x) = x :=
  Classical.choose_spec (exists_isoClass_eq _ _ _ x)

/-- Restriction in the iso-class presheaf sends the class of the chosen object in a class
to the class of its restriction by the 2-fibre product restriction functor. -/
theorem map_coproductFibreObjOfIsoClass {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (q : (coproductFibreIsoPresheaf a t).obj b) :
    (coproductFibreIsoPresheaf a t).map u
        (isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
          (fun b => twoFibreProductMapId a t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl)
          (coproductFibreObjOfIsoClass a t q)) =
      isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
        (fun b => twoFibreProductMapId a t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl)
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u).obj
          (coproductFibreObjOfIsoClass a t q)) := by
  rw [map_isoClass]

/-- Restriction in the iso-class presheaf sends the class of a representative to the class of
its restriction. -/
theorem coproductFibreIsoPresheaf_map_mk {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (r : coproductFibreRep a t b) :
    (coproductFibreIsoPresheaf a t).map w
        (isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
          (fun b => twoFibreProductMapId a t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl) (coproductFibreRepObj r)) =
      isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
        (fun b => twoFibreProductMapId a t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl)
        (coproductFibreRepObj (coproductFibreRepMap w r)) := by
  rw [map_isoClass]
  obtain ⟨e⟩ := coproductFibreRepObj_ofObj_iso
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj (coproductFibreRepObj r))
  exact (isoClass_eq_iff _ _ _).2 ⟨e.symm⟩

/-- A morphism between objects of a fibre of the 2-fibre product over scheme stacks is an
isomorphism: its components in the discrete factors are equalities. -/
theorem coproductFibrePullback_nonemptyIso_of_hom {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b : Scheme.{u}ᵒᵖ} {c d : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
    (φ : c ⟶ d) : CategoryTheory.IsIso φ := by
  have h₁ : c.fst = d.fst :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom φ.fst)
  have h₂ : c.snd = d.snd :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom φ.snd)
  haveI : Subsingleton (c.fst ⟶ d.fst) :=
    inferInstanceAs (Subsingleton
      ((show ULift.{u + 1} (Discrete ((yoneda.obj S).obj b)) from c.fst).down ⟶
        (show ULift.{u + 1} (Discrete ((yoneda.obj S).obj b)) from d.fst).down))
  haveI : Subsingleton (c.snd ⟶ d.snd) :=
    inferInstanceAs (Subsingleton
      ((show ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) from c.snd).down ⟶
        (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) from d.snd).down))
  have e₁ : φ.fst = eqToHom h₁ := Subsingleton.elim _ _
  have e₂ : φ.snd = eqToHom h₂ := Subsingleton.elim _ _
  let e : c ≅ d := CategoricalPullback.mkIso (eqToIso h₁) (eqToIso h₂) (by
    simp only [eqToIso.hom]
    rw [← e₁, ← e₂]
    exact φ.w)
  have he : e.hom = φ := by
    apply CategoricalPullback.hom_ext
    · show (eqToIso h₁).hom = φ.fst
      rw [eqToIso.hom, ← e₁]
    · show (eqToIso h₂).hom = φ.snd
      rw [eqToIso.hom, ← e₂]
  rw [← he]
  infer_instance

/-- There is at most one morphism between two objects of a fibre of the 2-fibre product over
scheme stacks. -/
theorem coproductFibrePullback_subsingleton_hom {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b : Scheme.{u}ᵒᵖ} (c d : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    Subsingleton (c ⟶ d) := by
  haveI : Subsingleton (c.fst ⟶ d.fst) :=
    inferInstanceAs (Subsingleton
      ((show ULift.{u + 1} (Discrete ((yoneda.obj S).obj b)) from c.fst).down ⟶
        (show ULift.{u + 1} (Discrete ((yoneda.obj S).obj b)) from d.fst).down))
  haveI : Subsingleton (c.snd ⟶ d.snd) :=
    inferInstanceAs (Subsingleton
      ((show ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) from c.snd).down ⟶
        (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) from d.snd).down))
  exact ⟨fun p q => CategoricalPullback.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- Equality of quotient classes of representatives gives an isomorphism of their pullback
objects. -/
theorem coproductFibreRepObj_nonemptyIso_of_quotient_mk_eq {S T : Scheme.{u}}
    {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b : Scheme.{u}ᵒᵖ} {r₁ r₂ : coproductFibreRep a t b}
    (h : Quotient.mk (coproductFibreRepSetoid a t b) r₁ =
      Quotient.mk (coproductFibreRepSetoid a t b) r₂) :
    Nonempty (coproductFibreRepObj r₁ ≅ coproductFibreRepObj r₂) :=
  Quotient.exact h

/-- An isomorphism of pullback objects of representatives gives equality of their quotient
classes. -/
theorem coproductFibreRepObj_quotient_mk_eq_of_nonemptyIso {S T : Scheme.{u}}
    {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b : Scheme.{u}ᵒᵖ} {r₁ r₂ : coproductFibreRep a t b}
    (h : Nonempty (coproductFibreRepObj r₁ ≅ coproductFibreRepObj r₂)) :
    Quotient.mk (coproductFibreRepSetoid a t b) r₁ =
      Quotient.mk (coproductFibreRepSetoid a t b) r₂ :=
  Quotient.sound h

end HodgeAtoms.Stack
