module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

/-! # Local finite type from a smooth-atlas hypothesis on a space representation

`spaceRep_locallyOfFiniteType` is the general transfer: a locally-finite-type hypothesis on
every smooth atlas of a 2-fibre product passes to the scheme morphism of any space
representation of that 2-fibre product.
-/

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If every smooth atlas of the 2-fibre product of `pL` with `a₀` has locally finite type
composite to the base scheme, then so does the scheme morphism induced by any space
representation of that 2-fibre product. -/
lemma spaceRep_locallyOfFiniteType {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (hAtlas : ∀ (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} pL a₀)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj U₀) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL a₀))))) :
    LocallyOfFiniteType (yoneda.preimage (e₀.hom ≫ R₀.toBase)) := by
  have subDisc {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (m n : x ⟶ y) :
      m = n := by
    rcases m with ⟨hm⟩; rcases n with ⟨hn⟩; rfl
  have eqOfDiscHom {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (m : x ⟶ y) :
      x = y := by
    rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
    obtain rfl : x = y := Discrete.eq_of_hom m; rfl
  let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
  have hh₀_yoneda : e₀.hom ≫ R₀.toBase = yoneda.map h₀ := (yoneda.map_preimage _).symm
  let e₀PS : (schemeStack U'₀).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space :=
    HodgeAtoms.Stack.ofPresheafHom e₀.hom
  let L : (schemeStack U'₀).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} pL a₀ :=
    e₀PS ≫ R₀.bicategoricalEquivalence.hom
  have hLeq : ∀ b : Scheme.{u}ᵒᵖ, (L.app ⟨b⟩).toFunctor.IsEquivalence := fun b => by
    have _ : (R₀.equiv b).IsEquivalence := R₀.isEquivalence b
    have heq1 : (e₀PS.app ⟨b⟩).toFunctor.IsEquivalence :=
      (CategoryTheory.Equivalence.mk (e₀PS.app ⟨b⟩).toFunctor
        ((HodgeAtoms.Stack.ofPresheafHom e₀.inv).app ⟨b⟩).toFunctor
        (NatIso.ofComponents (fun x => eqToIso (by
          cases x with | up x => cases x with | mk x =>
          have h := congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U'₀ => φ.app b x) e₀.hom_inv_id
          exact congrArg (fun y => ULift.up (Discrete.mk y)) h.symm)) (fun _ => subDisc _ _))
        (NatIso.ofComponents (fun x => eqToIso (by
          cases x with | up x => cases x with | mk x =>
          have h := congrArg (fun φ : R₀.space ⟶ R₀.space => φ.app b x) e₀.inv_hom_id
          exact congrArg (fun y => ULift.up (Discrete.mk y)) h)) (fun _ => subDisc _ _))).isEquivalence_functor
    have heq2 : (R₀.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.IsEquivalence :=
      R₀.isEquivalence b
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ heq1 heq2
  have hGP : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} pL a₀) :=
    fun T₀ => twoFibreProduct_isGroupoid.{u, u + 1, u, u + 1} pL a₀
      X.isGroupoid (schemeStack U₀).isGroupoid T₀
  have hBoth {T₀ : Scheme.{u}}
      (t₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} pL a₀)) :
      ∃ R : SpaceRep L t₀,
        HoldsViaSome @Smooth R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
    let P := fun b : Scheme.{u}ᵒᵖ =>
      CategoryTheory.Limits.CategoricalPullback.π₂ (L.app ⟨b⟩).toFunctor (t₀.app ⟨b⟩).toFunctor
    have hP : ∀ b, (P b).IsEquivalence := fun b => by
      have := hLeq b
      exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_π₂ _ _
    let R : SpaceRep L t₀ :=
      { space := yoneda.obj T₀
        isAlgebraicSpace := (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T₀).2
        equiv := fun b => (P b).inv
        isEquivalence := fun b => (P b).asEquivalence.isEquivalence_inverse
        naturality := fun {b b'} m => NatIso.ofComponents
          (fun x => (P b').preimageIso ((P b').asEquivalence.counitIso.app _ ≪≫
            (((schemeStack T₀).toSchPseudofunctor.map m.toLoc).toFunctor.mapIso
              ((P b).asEquivalence.counitIso.app x)).symm))
          (fun {x y} k => by
            obtain rfl := eqOfDiscHom k
            rw [subDisc k (𝟙 x)]
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]) }
    have hb : R.toBase = 𝟙 (yoneda.obj T₀) := by
      ext b x; exact hom_eq (yoneda.obj T₀) ((P b).asEquivalence.counitIso.hom.app ⟨⟨x⟩⟩)
    exact ⟨R, by rw [hb]; exact (scheme_agreement (𝟙 T₀)).1.mpr inferInstance,
      by rw [hb]; exact (scheme_agreement (𝟙 T₀)).2.1.mpr inferInstance⟩
  let A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} pL a₀) :=
    { U := U'₀
      map := L
      isSmooth := ⟨(schemeStack U'₀).isGroupoid, hGP, fun T₀ t₀ =>
        let ⟨R, hR⟩ := hBoth t₀; ⟨R, hR.1⟩⟩
      isSurjective := ⟨(schemeStack U'₀).isGroupoid, hGP, fun T₀ t₀ =>
        let ⟨R, hR⟩ := hBoth t₀; ⟨R, hR.2⟩⟩ }
  have happ := hAtlas A
  have hhom : homOfStrongTrans (X := yoneda.obj U'₀) (Y := yoneda.obj U₀)
      (L.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL a₀)) = yoneda.map h₀ := by
    ext c x
    exact congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U₀ => φ.app c x) hh₀_yoneda
  have hcomp : yoneda.preimage (homOfStrongTrans (X := yoneda.obj U'₀) (Y := yoneda.obj U₀)
      (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL a₀))) = h₀ := by
    change yoneda.preimage (homOfStrongTrans (L.vcomp _)) = h₀
    rw [hhom, yoneda.preimage_map]
  change LocallyOfFiniteType h₀
  rw [← hcomp]
  exact happ

end HodgeAtoms.Stack
