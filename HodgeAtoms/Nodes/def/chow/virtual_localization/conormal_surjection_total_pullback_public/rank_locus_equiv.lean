module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.shiftedStablePair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.image
public import HodgeAtoms.Nodes.«def».chow.mixed_quotient_map_composition
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.fiberwise_equiv_of_total_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.shear_api.general.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_equiv_core
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

attribute [local instance] Pseudofunctor.StrongTrans.homCategory

/-- An object in the image of the mixed map of a rank-`s` locus satisfies the rank-`s`
condition defining the property used on the mixed space of `F`. -/
theorem rankLocus_mixed_image_mem {F : AffineEquivariantDMStack k r}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (s : ℕ) {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (L : EquivariantRankLocus F N s)
    (x : (a.mixed (stackActionQuotientForget Tgrp L.locus.stack L.locus.action)).X.toSchPseudofunctor.CoGrothendieck) :
    ∀ t : x.base,
      ((stackFiniteLocallyFree_pullback
        (a.toQuotient (stackActionQuotientForget Tgrp F.stack F.action)).left N).pullback
          ⟨x.base, ((stackActionMixedQuotientMapAlong Tgrp L.locus.stack L.locus.action a.classifying
            F.stack F.action L.inclusion).left.app ⟨op x.base⟩).toFunctor.obj x.fiber⟩).rank t = s := by
  intro t
  exact (EquivariantRankLocus.mixed_mem_iff L a x.base
    (((stackActionMixedQuotientMapAlong Tgrp L.locus.stack L.locus.action a.classifying
      F.stack F.action L.inclusion).left.app ⟨op x.base⟩).toFunctor.obj x.fiber)).mp
    ⟨x.fiber, ⟨Iso.refl _⟩⟩ t

/-- Two `EquivariantRankLocus F N s` witnesses `L` and `L₀` have equivalent mixed spaces
`M_a(L.locus) ≃ M_a(L₀.locus)` over `M_a(F)` and `M_a(X)` at any stable pair `a`. -/
theorem rankLocus_mixed_equiv {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (s : ℕ) (v : ℤ)
    (L L₀ : EquivariantRankLocus F N s)
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (hcF : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)) :
    let ML := a.mixed (stackActionQuotientForget Tgrp L.locus.stack L.locus.action)
    let ML₀ := a.mixed (stackActionQuotientForget Tgrp L₀.locus.stack L₀.locus.action)
    let MF := a.mixed (stackActionQuotientForget Tgrp F.stack F.action)
    let MX := a.mixed (stackActionQuotientForget Tgrp X.stack X.action)
    let mL := stackActionMixedQuotientMapAlong Tgrp L.locus.stack L.locus.action a.classifying
      F.stack F.action L.inclusion
    let mL₀ := stackActionMixedQuotientMapAlong Tgrp L₀.locus.stack L₀.locus.action a.classifying
      F.stack F.action L₀.inclusion
    let wL := stackActionMixedQuotientMapAlong Tgrp L.locus.stack L.locus.action a.classifying
      X.stack X.action (L.inclusion ≫ i)
    let wL₀ := stackActionMixedQuotientMapAlong Tgrp L₀.locus.stack L₀.locus.action a.classifying
      X.stack X.action (L₀.inclusion ≫ i)
    ∃ (φ : StackOver.Hom ML ML₀) (ψ : StackOver.Hom ML₀ ML),
      φ.left.IsFiberwiseEquiv ∧ ψ.left.IsFiberwiseEquiv ∧
      Nonempty ((show ML.X.toSchPseudofunctor ⟶ ML.X.toSchPseudofunctor from
        φ.left.vcomp ψ.left) ≅ 𝟙 _) ∧
      Nonempty ((show ML₀.X.toSchPseudofunctor ⟶ ML₀.X.toSchPseudofunctor from
        ψ.left.vcomp φ.left) ≅ 𝟙 _) ∧
      Nonempty ((show ML.X.toSchPseudofunctor ⟶ MF.X.toSchPseudofunctor from
        φ.left.vcomp mL₀.left) ≅ mL.left) ∧
      Nonempty ((show ML₀.X.toSchPseudofunctor ⟶ MF.X.toSchPseudofunctor from
        ψ.left.vcomp mL.left) ≅ mL₀.left) ∧
      Nonempty ((show ML.X.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor from
        φ.left.vcomp wL₀.left) ≅ wL.left) ∧
      Nonempty ((show ML₀.X.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor from
        ψ.left.vcomp wL.left) ≅ wL₀.left) := by
  intro ML ML₀ MF MX mL mL₀ wL wL₀
  let pF : StackInGroupoids.Hom MF.X (stackActionQuotient Tgrp F.stack F.action).X :=
    (a.toQuotient (stackActionQuotientForget Tgrp F.stack F.action)).left
  let P : ObjectProperty MF.X.toSchPseudofunctor.CoGrothendieck :=
    fun x => ∀ t : x.base, ((stackFiniteLocallyFree_pullback pF N).pullback x).rank t = s
  have hF₀ : ∀ x : ML₀.X.toSchPseudofunctor.CoGrothendieck,
      P ((Pseudofunctor.CoGrothendieck.map mL₀.left).obj x) := by
    intro x
    have hObj : (Pseudofunctor.CoGrothendieck.map mL₀.left).obj x =
        ⟨x.base, (mL₀.left.app ⟨op x.base⟩).toFunctor.obj x.fiber⟩ := rfl
    rw [hObj]
    dsimp only [P]
    exact rankLocus_mixed_image_mem s a L₀ x
  have hF₁ : ∀ x : ML.X.toSchPseudofunctor.CoGrothendieck,
      P ((Pseudofunctor.CoGrothendieck.map mL.left).obj x) := by
    intro x
    have hObj : (Pseudofunctor.CoGrothendieck.map mL.left).obj x =
        ⟨x.base, (mL.left.app ⟨op x.base⟩).toFunctor.obj x.fiber⟩ := rfl
    rw [hObj]
    dsimp only [P]
    exact rankLocus_mixed_image_mem s a L x
  have hEss₀ : (P.lift (Pseudofunctor.CoGrothendieck.map mL₀.left) hF₀).EssSurj :=
    exists_iso_fullSubcategory_lift_of_fibre mL₀ P hF₀ fun y =>
      (EquivariantRankLocus.mixed_mem_iff (F := F) (N := N) (s := s) L₀ a
        y.obj.base y.obj.fiber).mpr y.property
  have hEss₁ : (P.lift (Pseudofunctor.CoGrothendieck.map mL.left) hF₁).EssSurj :=
    exists_iso_fullSubcategory_lift_of_fibre mL P hF₁ fun y =>
      (EquivariantRankLocus.mixed_mem_iff (F := F) (N := N) (s := s) L a
        y.obj.base y.obj.fiber).mpr y.property
  obtain ⟨φ, ψ, hφEquiv, hψEquiv, hφψ, hψφ, ⟨hφm'⟩, ⟨hψm⟩⟩ :=
    exists_stackOver_equiv_of_closedImmersion_essSurj mL mL₀
      (isClosedImmersion_mixedQuotientMap L.locus F L.inclusion L.isClosed a)
      (isClosedImmersion_mixedQuotientMap L₀.locus F L₀.inclusion L₀.isClosed a)
      P hF₁ hF₀ hEss₁ hEss₀
  let mF := stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying
    X.stack X.action i
  obtain ⟨hmLw⟩ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := ML.X.toSchPseudofunctor) (G := MX.X.toSchPseudofunctor))
      (mL.left.vcomp mF.left) wL.left) :=
    mixedQuotientMapComposition L.locus F X L.inclusion i (L.inclusion ≫ i)
      (Iso.refl _) a.classifying
  obtain ⟨hmL₀w⟩ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := ML₀.X.toSchPseudofunctor) (G := MX.X.toSchPseudofunctor))
      (mL₀.left.vcomp mF.left) wL₀.left) :=
    mixedQuotientMapComposition L₀.locus F X L₀.inclusion i (L₀.inclusion ≫ i)
      (Iso.refl _) a.classifying
  have hφw : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := ML.X.toSchPseudofunctor) (G := MX.X.toSchPseudofunctor))
      (φ.left.vcomp wL₀.left) wL.left := by
    let i1 := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) φ.left hmL₀w.symm
    let i2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := ML.X.toSchPseudofunctor) (G := MX.X.toSchPseudofunctor))
        (φ.left.vcomp (mL₀.left.vcomp mF.left))
        ((φ.left.vcomp mL₀.left).vcomp mF.left) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := ML.X.toSchPseudofunctor) (G := MX.X.toSchPseudofunctor)) _ _
        (strongTrans_vcomp_assoc φ.left mL₀.left mF.left).symm
    let i3 := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hφm' mF.left
    let i4 := hmLw
    exact i1 ≪≫ i2 ≪≫ i3 ≪≫ i4
  have hψw : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := ML₀.X.toSchPseudofunctor) (G := MX.X.toSchPseudofunctor))
      (ψ.left.vcomp wL.left) wL₀.left := by
    let i1 := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ψ.left hmLw.symm
    let i2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := ML₀.X.toSchPseudofunctor) (G := MX.X.toSchPseudofunctor))
        (ψ.left.vcomp (mL.left.vcomp mF.left))
        ((ψ.left.vcomp mL.left).vcomp mF.left) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := ML₀.X.toSchPseudofunctor) (G := MX.X.toSchPseudofunctor)) _ _
        (strongTrans_vcomp_assoc ψ.left mL.left mF.left).symm
    let i3 := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hψm mF.left
    let i4 := hmL₀w
    exact i1 ≪≫ i2 ≪≫ i3 ≪≫ i4
  exact ⟨φ, ψ, hφEquiv, hψEquiv, hφψ, hψφ, ⟨hφm'⟩, ⟨hψm⟩, ⟨hφw⟩, ⟨hψw⟩⟩

end HodgeAtoms.Stack
