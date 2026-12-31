module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Types.Basic
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
import TauCeti.CategoryTheory.Sites.CofinalSmallCovers
public import StacksFrontier.CategoryTheory.Sites.UniverseLiftInjective
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe l v u w

attribute [local instance] CategoryTheory.uliftCategory

/-- The sheaf of groups underlying the universe lift of an abelian sheaf. -/
noncomputable abbrev csaLiftGroupSheaf {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (A : Sheaf J AddCommGrpCat.{0}) :
    Sheaf J GrpCat.{1} :=
  (abelianSheafToGrpSheaf J).obj ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A)

/-- The comparison of the sections of the universe-lifted group sheaf with those of the
original group sheaf. -/
noncomputable def csaLiftGroupEquiv {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (A : Sheaf J AddCommGrpCat.{0}) (W : Cᵒᵖ) :
    (csaLiftGroupSheaf J A).obj.obj W ≃*
      ((abelianSheafToGrpSheaf J).obj A).obj.obj W :=
  (abelianSheafToGrpSheafObjEquiv
      ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A) W).symm.trans
    ((AddEquiv.toMultiplicative AddEquiv.ulift).trans
      (abelianSheafToGrpSheafObjEquiv A W))

theorem csaLiftGroupEquiv_natural {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{0}}
    {W W' : Cᵒᵖ} (f : W ⟶ W') (g : (csaLiftGroupSheaf J A).obj.obj W) :
    csaLiftGroupEquiv J A W' ((csaLiftGroupSheaf J A).obj.map f g) =
      ((abelianSheafToGrpSheaf J).obj A).obj.map f (csaLiftGroupEquiv J A W g) := by
  simp only [csaLiftGroupEquiv, csaLiftGroupSheaf,
    abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
  rfl

/-- The sections of a universe-lifted morphism of abelian sheaves are the universe lift of the
sections of the morphism. -/
theorem csaUliftMap_app {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{0}} (d : A ⟶ B)
    (W : Cᵒᵖ) (a : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A).obj.obj W) :
    ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map d).hom.app W a =
      ULift.up (d.hom.app W a.down) := by
  change (AddCommGrpCat.uliftFunctor.{1, 0}.map (d.hom.app W)) a =
    ULift.up (d.hom.app W a.down)
  rw [AddCommGrpCat.uliftFunctor_map]
  rfl

theorem csaLiftGroupEquiv_ofAdd {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{0}} (W : Cᵒᵖ)
    (a : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A).obj.obj W) :
    csaLiftGroupEquiv J A W
        (abelianSheafToGrpSheafObjEquiv
          ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A) W
          (Multiplicative.ofAdd a)) =
      abelianSheafToGrpSheafObjEquiv A W (Multiplicative.ofAdd a.down) := by
  simp only [csaLiftGroupEquiv, abelianSheafToGrpSheafObjEquiv, MulEquiv.trans_apply,
    AddEquiv.toMultiplicative_apply_apply]
  rfl

/-- Lift a torsor under an abelian sheaf to a torsor under its universe lift. -/
noncomputable def csaLiftTorsor {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{0}}
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj A)) :
    Sheaf.Torsor (csaLiftGroupSheaf J A) :=
  let φ : ∀ W : Cᵒᵖ, (csaLiftGroupSheaf J A).obj.obj W ≃*
      ((abelianSheafToGrpSheaf J).obj A).obj.obj W :=
    fun W => csaLiftGroupEquiv J A W
  let ψ : ∀ W : Cᵒᵖ,
      ((sheafCompose J uliftFunctor.{1, 0}).obj P.sheaf).obj.obj W ≃
        P.sheaf.obj.obj W := fun _ => Equiv.ulift
  { sheaf := (sheafCompose J uliftFunctor.{1, 0}).obj P.sheaf
    mulAction := fun W =>
      { smul := fun g p => (ψ W).symm (φ W g • ψ W p)
        one_smul := by
          intro p
          change (ψ W).symm (φ W 1 • ψ W p) = p
          rw [map_one, one_smul, Equiv.symm_apply_apply]
        mul_smul := by
          intro g h p
          change (ψ W).symm (φ W (g * h) • ψ W p) =
            (ψ W).symm (φ W g • ψ W ((ψ W).symm (φ W h • ψ W p)))
          rw [map_mul, mul_smul, Equiv.apply_symm_apply] }
    map_smul := by
      intro W W' f g p
      apply (ψ W').injective
      change P.sheaf.obj.map f (φ W g • ψ W p) =
        φ W' ((csaLiftGroupSheaf J A).obj.map f g) • P.sheaf.obj.map f (ψ W p)
      rw [csaLiftGroupEquiv_natural f g]
      exact P.map_smul f (φ W g) (ψ W p)
    coversTop := by
      intro X
      refine J.superset_covering ?_ (P.coversTop X)
      intro Z f hf
      simp only [Sieve.mem_ofObjects_iff] at hf ⊢
      obtain ⟨⟨W, ⟨p⟩⟩, h⟩ := hf
      exact ⟨⟨W, ⟨ULift.up p⟩⟩, h⟩
    bijective := by
      intro W
      constructor
      · rintro ⟨g, x⟩ ⟨g', x'⟩ h
        have hx : x = x' := congrArg Prod.snd h
        subst hx
        have hq : φ W g • ψ W x = φ W g' • ψ W x :=
          congrArg (ψ W) (congrArg Prod.fst h)
        exact Prod.ext ((φ W).injective (P.smul_left_injective (ψ W x) hq)) rfl
      · rintro ⟨y, x⟩
        refine ⟨((φ W).symm (P.sdiv (ψ W y) (ψ W x)), x), ?_⟩
        apply Prod.ext
        · change (ψ W).symm (φ W ((φ W).symm (P.sdiv (ψ W y) (ψ W x))) • ψ W x) = y
          rw [MulEquiv.apply_symm_apply, P.sdiv_smul, (ψ W).symm_apply_apply]
        · rfl }

/-- The lift of a morphism of torsors under an abelian sheaf. -/
noncomputable def csaLiftTorsorHom {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{0}}
    {P Q : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj A)}
    (φ : P ⟶ Q) : csaLiftTorsor P ⟶ csaLiftTorsor Q :=
  let ψ : ∀ W : Cᵒᵖ,
      ((sheafCompose J uliftFunctor.{1, 0}).obj P.sheaf).obj.obj W ≃
        P.sheaf.obj.obj W := fun _ => Equiv.ulift
  { hom := (sheafCompose J uliftFunctor.{1, 0}).map φ.hom
    map_smul := by
      intro W g p
      let ψQ : ((sheafCompose J uliftFunctor.{1, 0}).obj Q.sheaf).obj.obj W ≃
          Q.sheaf.obj.obj W := Equiv.ulift
      apply ψQ.injective
      change φ.hom.hom.app W (csaLiftGroupEquiv J A W g • ψ W p) =
        csaLiftGroupEquiv J A W g • φ.hom.hom.app W (ψ W p)
      exact φ.map_smul W (csaLiftGroupEquiv J A W g) (ψ W p) }

/-- The universe lift on torsors under an abelian sheaf. -/
noncomputable def csaLiftTorsorFunctor {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{0}} :
    Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj A) ⥤
      Sheaf.Torsor (csaLiftGroupSheaf J A) where
  obj := csaLiftTorsor
  map := csaLiftTorsorHom
  map_id P := by
    apply Sheaf.Torsor.hom_ext
    change (sheafCompose J uliftFunctor.{1, 0}).map (𝟙 P.sheaf) = 𝟙 _
    exact (sheafCompose J uliftFunctor.{1, 0}).map_id P.sheaf
  map_comp f g := by
    apply Sheaf.Torsor.hom_ext
    change (sheafCompose J uliftFunctor.{1, 0}).map (f.hom ≫ g.hom) =
      (sheafCompose J uliftFunctor.{1, 0}).map f.hom ≫
        (sheafCompose J uliftFunctor.{1, 0}).map g.hom
    exact (sheafCompose J uliftFunctor.{1, 0}).map_comp f.hom g.hom

set_option backward.isDefEq.respectTransparency false in
/-- Lift an object of the abelian quotient stack to the universe-lifted one. -/
noncomputable def csaLiftQuotientObject {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{0}} {d : A ⟶ B}
    (x : QuotientObject J A B d) :
    QuotientObject J
      ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A)
      ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj B)
      ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map d) where
  torsor := csaLiftTorsor x.torsor
  toB W p := ULift.up (x.toB W p.down)
  toB_natural := by
    intro X Y f p
    change (((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj B).obj.map f.op)
        (ULift.up (x.toB Y p.down)) =
      ULift.up (x.toB X (x.torsor.sheaf.obj.map f.op p.down))
    have hmap : (((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj B).obj.map f.op)
        (ULift.up (x.toB Y p.down)) =
        ULift.up (B.obj.map f.op (x.toB Y p.down)) := by
      change (AddCommGrpCat.uliftFunctor.{1, 0}.map (B.obj.map f.op))
        (ULift.up (x.toB Y p.down)) = ULift.up (B.obj.map f.op (x.toB Y p.down))
      rw [AddCommGrpCat.uliftFunctor_map]
      rfl
    rw [hmap]
    exact congrArg ULift.up (x.toB_natural f p.down)
  equivariant := by
    intro X a p
    cases p with
    | up q =>
      let smulOrig : (↑(((abelianSheafToGrpSheaf J).obj A).obj.obj (op X))) →
          (x.torsor.sheaf.obj.obj (op X)) → (x.torsor.sheaf.obj.obj (op X)) :=
        fun g p => @SMul.smul _ _
          (x.torsor.mulAction (op X)).toSemigroupAction.toSMul g p
      let smulLift :
          (↑(((abelianSheafToGrpSheaf J).obj
            ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A)).obj.obj (op X))) →
          ((csaLiftTorsor x.torsor).sheaf.obj.obj (op X)) →
            ((csaLiftTorsor x.torsor).sheaf.obj.obj (op X)) :=
        fun g p => @SMul.smul _ _
          ((csaLiftTorsor x.torsor).mulAction (op X)).toSemigroupAction.toSMul g p
      have haction : smulLift (abelianSheafToGrpSheafObjEquiv
            ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A) (op X)
            (Multiplicative.ofAdd a)) (ULift.up q) =
          ULift.up (smulOrig (abelianSheafToGrpSheafObjEquiv A (op X)
            (Multiplicative.ofAdd a.down)) q) := by
        change ULift.up (smulOrig (csaLiftGroupEquiv J A (op X)
          (abelianSheafToGrpSheafObjEquiv
            ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A) (op X)
            (Multiplicative.ofAdd a))) q) = _
        rw [csaLiftGroupEquiv_ofAdd]
      change ULift.up (x.toB X (smulLift (abelianSheafToGrpSheafObjEquiv
            ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A) (op X)
            (Multiplicative.ofAdd a)) (ULift.up q)).down) = _
      rw [haction]
      change ULift.up (x.toB X (smulOrig (abelianSheafToGrpSheafObjEquiv A (op X)
            (Multiplicative.ofAdd a.down)) q)) = _
      have hsmul_eq : ∀ (h : ↑(((abelianSheafToGrpSheaf J).obj A).obj.obj (op X)))
          (r : x.torsor.sheaf.obj.obj (op X)), smulOrig h r = h • r := fun _ _ => rfl
      rw [hsmul_eq]
      rw [x.equivariant X a.down q]
      rw [csaUliftMap_app]
      apply ULift.ext
      rfl

/-- The universe lift on objects of the abelian quotient stack. -/
noncomputable def csaLiftQuotientFunctor {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{0}} {d : A ⟶ B} :
    QuotientObject J A B d ⥤
      QuotientObject J
        ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A)
        ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj B)
        ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map d) where
  obj := csaLiftQuotientObject
  map {x y} f :=
    { toIso := (csaLiftTorsorFunctor (J := J) (A := A)).mapIso f.toIso
      compatible := by
        intro W p
        apply ULift.ext
        change y.toB W (f.toIso.hom.hom.hom.app (op W) (ULift.down p)) =
          x.toB W (ULift.down p)
        exact f.compatible W (ULift.down p) }
  map_id x := by
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.hom_ext
    change (sheafCompose J uliftFunctor.{1, 0}).map (𝟙 x.torsor.sheaf) = 𝟙 _
    exact (sheafCompose J uliftFunctor.{1, 0}).map_id x.torsor.sheaf
  map_comp f g := by
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.hom_ext
    change (sheafCompose J uliftFunctor.{1, 0}).map
        (f.toIso.hom.hom ≫ g.toIso.hom.hom) =
      (sheafCompose J uliftFunctor.{1, 0}).map f.toIso.hom.hom ≫
        (sheafCompose J uliftFunctor.{1, 0}).map g.toIso.hom.hom
    exact (sheafCompose J uliftFunctor.{1, 0}).map_comp f.toIso.hom.hom g.toIso.hom.hom

end HodgeAtoms.Stack
