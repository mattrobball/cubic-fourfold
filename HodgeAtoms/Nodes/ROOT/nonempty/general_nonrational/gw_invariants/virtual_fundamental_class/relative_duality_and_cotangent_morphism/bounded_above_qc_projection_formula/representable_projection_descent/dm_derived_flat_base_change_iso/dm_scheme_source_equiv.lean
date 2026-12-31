module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.spaceRep_bicategoricalEquivalence_fiberwise.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.instBicategory
attribute [local instance] CategoryTheory.IsDiscrete.subsingleton

namespace HodgeAtoms.Stack

universe u

/-- A Deligne--Mumford stack over a scheme whose morphism is representable by schemes has a
scheme source: there is a scheme `T` and a fiberwise equivalence of stacks from the scheme
stack of `T` to `X`. -/
theorem exists_scheme_source_equiv
    {X : StackInGroupoids.{u}} {S0 : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S0))
    (hfScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) f) :
    ∃ (T : Scheme.{u}) (e : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
      ∀ a, (e.app a).toFunctor.IsEquivalence := by
  let t : (schemeStack S0).toSchPseudofunctor ⟶ (schemeStack S0).toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.id _
  obtain ⟨R, hR⟩ := hfScheme.2.2 S0 t
  obtain ⟨T, ⟨r⟩⟩ := hR.has_representation
  let eT : yoneda.obj T ≅ R.space := Functor.representableByEquiv r
  let A : StackInGroupoids.{u} := ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩
  let B : StackInGroupoids.{u} := twoFibreProductStack f t
  let e₁ : StackInGroupoids.Hom (schemeStack T) A :=
    Pseudofunctor.ofPresheafMap.{u + 1} eT.hom
  let e₂ : StackInGroupoids.Hom A B := R.bicategoricalEquivalence.hom
  let e₃ : StackInGroupoids.Hom B X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t
  let e : StackInGroupoids.Hom (schemeStack T) X :=
    Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp e₁ e₂) e₃
  have h₁ : e₁.IsFiberwiseEquiv := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff e₁).mpr fun V => ?_
    let hD : IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op V))) :=
      CategoryTheory.Pseudofunctor.isDiscrete_ofPresheaf_obj (P := yoneda.obj T) (.mk (op V))
    refine { faithful := ⟨fun {x y} f g _ => (hD.subsingleton x y).elim f g⟩
             full := ⟨fun {x y} g => ?_⟩
             essSurj := ⟨fun y => ?_⟩ }
    · obtain ⟨⟨x⟩⟩ := x
      obtain ⟨⟨y⟩⟩ := y
      have hxy : eT.hom.app (op V) x = eT.hom.app (op V) y := Discrete.eq_of_hom g
      have heq : x = y := by
        calc x = (eT.hom.app (op V) ≫ eT.inv.app (op V)) x := by
              rw [eT.hom_inv_id_app]; rfl
          _ = (eT.hom.app (op V) ≫ eT.inv.app (op V)) y :=
              congrArg (eT.inv.app (op V)) hxy
          _ = y := by rw [eT.hom_inv_id_app]; rfl
      subst heq
      exact ⟨𝟙 _, Subsingleton.elim _ _⟩
    · obtain ⟨⟨y⟩⟩ := y
      refine ⟨⟨⟨eT.inv.app (op V) y⟩⟩, ⟨eqToIso ?_⟩⟩
      change ULift.up (Discrete.mk ((eT.inv.app (op V) ≫ eT.hom.app (op V)) y)) =
        ULift.up (Discrete.mk y)
      rw [eT.inv_hom_id_app]; rfl
  have h₂ : e₂.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e₂).mpr fun V =>
      SpaceRep.bicategoricalEquivalence_hom_isFiberwiseEquiv R V
  have h₃ : e₃.IsFiberwiseEquiv :=
    TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_fst f t
      (StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack S0))
  have h : e.IsFiberwiseEquiv := (h₁.comp h₂).comp h₃
  refine ⟨T, e, fun a => ?_⟩
  cases a with
  | mk V =>
    have hV : (e.app (.mk (op V.unop))).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp h V.unop
    simpa using hV

end HodgeAtoms.Stack
