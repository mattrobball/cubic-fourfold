module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # Identity-restriction of a scheme-action equivariant Chow stack -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

private theorem toPseudofunctor_id_comp_toPseudofunctor'
    {C : Type*} [Category* C] (K : C ⥤ Cat.{u, u + 1}) :
    (𝟭 C).toPseudofunctor.comp K.toPseudofunctor' = K.toPseudofunctor' := by
  rw [← CategoryTheory.Functor.toPseudofunctor_comp_id_eq_toPseudofunctor' K]
  have hext (P Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
      (h : P.toPrelaxFunctor = Q.toPrelaxFunctor) (hi : HEq P.mapId Q.mapId)
      (hc : HEq (@Pseudofunctor.mapComp _ _ _ _ P) (@Pseudofunctor.mapComp _ _ _ _ Q)) :
      P = Q := by
    cases P; cases Q; rw [@Pseudofunctor.mk.injEq]; exact ⟨h, hi, hc⟩
  apply hext
  · have prelaxExt (P Q : PrelaxFunctor (LocallyDiscrete C) Cat.{u, u + 1})
        (h : P.toPrelaxFunctorStruct.toPrefunctor = Q.toPrelaxFunctorStruct.toPrefunctor) :
        P = Q := by
      cases P with | mk ps pi pc =>
      cases Q with | mk qs qi qc =>
      cases ps; cases qs
      rw [@PrelaxFunctor.mk.injEq, @PrelaxFunctorStruct.mk.injEq]
      obtain rfl := h
      refine ⟨rfl, heq_of_eq ?_⟩
      funext a b x y w
      obtain rfl := LocallyDiscrete.eq_of_hom w
      rw [Subsingleton.elim w (CategoryStruct.id x)]
      exact (pi x).trans (qi x).symm
    exact prelaxExt _ _ rfl
  · apply heq_of_eq
    funext a
    exact (CategoryTheory.Pseudofunctor.toPseudofunctor_comp_comp_mapId (𝟭 C) K
      (𝟭 Cat.{u, u + 1}).toPseudofunctor' a).symm
  · apply heq_of_eq
    funext a b c x y
    exact (CategoryTheory.Pseudofunctor.toPseudofunctor_comp_comp_mapComp (𝟭 C) K
      (𝟭 Cat.{u, u + 1}).toPseudofunctor' x y).symm

private theorem grothendieck_map_id {C : Type*} [Category* C] (F : C ⥤ Cat) :
    Grothendieck.map (𝟙 F) = 𝟭 (Grothendieck F) :=
  Grothendieck.map_id_eq

/-- Restricting the scheme-action equivariant Chow stack along the identity torus
homomorphism leaves the scheme-action-points pseudofunctor unchanged. -/
theorem schemeActionEquivariantChowStack_id_action_action
    {R : Type u} [CommRing R] {r : ℕ}
    (Y : Over (Spec (CommRingCat.of R)))
    [ModObj (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X Y]
    [IsAffineHom (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X.hom]
    [Flat (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X.hom]
    [LocallyOfFinitePresentation (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] :
    let G := TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))
    (schemeActionEquivariantChowStack G Y (𝟙 G)).action.action =
      (schemeActionPoints G Y ⋙ discreteCat.{u, u + 1}).toPseudofunctor' := by
  intro G
  rw [schemeActionEquivariantChowStack_action_action]
  have hid : Functor.whiskerRight (yonedaGrp.map (𝟙 G))
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat) =
      𝟙 (yonedaGrp.obj G ⋙ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) := by
    ext U
    simp
  rw [hid, grothendieck_map_id]
  exact toPseudofunctor_id_comp_toPseudofunctor' _

end HodgeAtoms.Stack
