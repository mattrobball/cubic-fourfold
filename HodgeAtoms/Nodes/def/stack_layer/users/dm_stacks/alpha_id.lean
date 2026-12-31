module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.alpha_id_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.alpha_id_child2
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-! # Functor laws of the open-restriction diagram into the small étale site: identities -/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a pseudofunctor `Y` on schemes, a scheme `U`, a morphism `u : h_U ⟶ Y`, a functor `C`
from the opens of `U` to schemes with compatible maps `incl W : C(W) ⟶ U`, and an assignment of
objects `obj W` of the small étale site `Y_et` with algebraic space `C(W)` and morphism
`h_{C(W)} ⟶ h_U ⟶ Y`, and of arrows `m i : obj W ⟶ obj V` with underlying morphism `C(i)` and
modification components the isomorphisms `u(x ≫ incl W) = u((x ≫ C(i)) ≫ incl V)`: the
modification component of the arrow assigned to an identity inclusion is (heterogeneously) equal
to that of the identity arrow of `Y_et`. -/
@[blueprint "def.stack_layer.users.dm_stacks.alpha_id"]
theorem openRestriction_functorLaws_alpha_id (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (C : U.Opens ⥤ Scheme.{u}) (incl : ∀ W, C.obj W ⟶ U)
    (hinc : ∀ {W V} (i : W ⟶ V), C.map i ≫ incl V = incl W)
    (obj : U.Opens → AlgebraicSpaceEtaleObject Y)
    (hV : ∀ W, (obj W).V = AlgSpace.ofScheme.obj (C.obj W))
    (hv : ∀ W, HEq (obj W).v (Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (incl W))) u))
    (m : ∀ {W V}, (W ⟶ V) → (obj W ⟶ obj V))
    (hmφ : ∀ {W V} (i : W ⟶ V), HEq (EtaleSiteHom.φ (m i)) (AlgSpace.ofScheme.map (C.map i)))
    (hmα : ∀ {W V} (i : W ⟶ V) (B : Scheme.{u}ᵒᵖ) (x : B.unop ⟶ C.obj W),
      HEq ((EtaleSiteHom.α (m i)) B
        (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)).symm x))
        ((u.app ⟨B⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun x => ULift.up.{u + 1} (Discrete.mk x))
            (show x ≫ incl W = (x ≫ C.map i) ≫ incl V from by
              rw [Category.assoc, hinc])))))
    (W : U.Opens) (B : Scheme.{u}ᵒᵖ) (x : (obj W).V.obj.obj B) :
    HEq (EtaleSiteHom.α (m (𝟙 W)) B x) (EtaleSiteHom.α (𝟙 (obj W)) B x) := by
  have h_id : (EtaleSiteHom.α (𝟙 (obj W)) B x) = Iso.refl _ := by
    apply Iso.ext
    change (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp (𝟙 (obj W) : obj W ⟶ obj W).iso ⟨B⟩)).hom.app
          (ULift.up (Discrete.mk x)) = 𝟙 _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  rw [h_id]
  set y := cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)) x with hy
  have hcast : cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)).symm y = x := by
    simp [hy]
  have h1 := hmα (𝟙 W) B y
  rw [hcast] at h1
  have h_obj : ((obj W).v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x))
      = (u.app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((y : B.unop ⟶ C.obj W) ≫ incl W))) := by
    have h := openRestriction_functorLaws_alpha_id_v_app_obj
      (Y := Y) (V := C.obj W) (U := U) (f := incl W) (u := u) (P := @Etale)
      (obj := obj W) (hV := hV W) (hv := hv W) B y
    rw [hcast] at h
    exact h
  have h_refl : Iso.refl ((u.app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((y : B.unop ⟶ C.obj W) ≫ incl W))))
      ≍ Iso.refl (((obj W).v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
    have key_refl : ∀ {P Q : (Y.obj ⟨B⟩)} (h : P = Q), Iso.refl P ≍ Iso.refl Q := by
      intro P Q h
      induction h
      rfl
    exact key_refl h_obj.symm
  have p0 : ULift.up.{u + 1}
        (Discrete.mk ((y : B.unop ⟶ C.obj W) ≫ incl W))
      = ULift.up.{u + 1}
        (Discrete.mk (((y : B.unop ⟶ C.obj W) ≫ C.map (𝟙 W)) ≫ incl W)) :=
    congrArg (fun t => ULift.up.{u + 1} (Discrete.mk t))
      ((Category.assoc (y : B.unop ⟶ C.obj W) (C.map (𝟙 W)) (incl W)).trans
        (congrArg (fun t => (y : B.unop ⟶ C.obj W) ≫ t) (hinc (𝟙 W)))).symm
  have h_map := openRestriction_functorLaws_alpha_id_mapIso_id Y U u B p0
  exact (h1.trans h_map).trans h_refl

end HodgeAtoms.Stack
