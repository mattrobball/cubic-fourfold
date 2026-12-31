module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z l

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
local notation "OpChow" X:max => equivariantOperationalChowRing X
set_option quotPrecheck false in
local notation "Mixed" a:max Z:max =>
  (a).mixed (stackActionQuotientForget (Torus s) (Z).stack (Z).action)
set_option quotPrecheck false in
local notation "Quot" n:max Z:max => stackActionQuotient (Torus n) (Z).stack (Z).action

set_option backward.isDefEq.respectTransparency false in
private theorem coherentGroupPresheafAction_restrictGroupHom_comp
    {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{l}} (ρ : H ⟶ G)
    {F F' F'' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {A : CoherentGroupPresheafAction G F}
    {A' : CoherentGroupPresheafAction G F'}
    {A'' : CoherentGroupPresheafAction G F''}
    (f : A.action ⟶ A'.action) (g : A'.action ⟶ A''.action) :
    Nonempty (CoherentGroupPresheafAction.restrictGroupHom ρ (f ≫ g) ≅
      CoherentGroupPresheafAction.restrictGroupHom ρ f ≫
        CoherentGroupPresheafAction.restrictGroupHom ρ g) :=
  ⟨CategoryTheory.Pseudofunctor.whiskerLeftComp
    (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor
    f g⟩

private theorem affineEquivariantDMStack_restrictGroupHom_comp
    (ρ : Torus s ⟶ Torus r)
    {X Y Z : AffineEquivariantDMStack k r}
    (f : Z.action.action ⟶ Y.action.action) (g : Y.action.action ⟶ X.action.action) :
    Nonempty (AffineEquivariantDMStack.restrictGroupHom ρ (f ≫ g) ≅
      AffineEquivariantDMStack.restrictGroupHom ρ f ≫
        AffineEquivariantDMStack.restrictGroupHom ρ g) :=
  coherentGroupPresheafAction_restrictGroupHom_comp (yonedaGrp.map ρ)
    (A := Z.action) (A' := Y.action) (A'' := X.action) f g

/-- An induced test of a restricted morphism factors through the restricted identity
test, stably in every good-pair degree. -/
theorem IsEquivariantChowInducedTest.factor_through_id
    (ρ : Torus s ⟶ Torus r) (X Y : AffineEquivariantDMStack k r)
    (f : Y.action.action ⟶ X.action.action)
    {j j' : ℤ}
    (a : EdidinGrahamStablePair (K := k) s j (Y.restrictGroup ρ).toStackOver.chowDimension)
    (ha' : (Y.restrictGroup ρ).toStackOver.chowDimension - j' < (a.codim : ℤ))
    (w : EquivariantChowTest X)
    (e : StackOver.Hom (Quot r w.source) (Mixed a (Y.restrictGroup ρ)))
    (hInd : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (Y.restrictGroup ρ)
        (AffineEquivariantDMStack.restrictGroupHom ρ f)) a w e) :
    let Yρ := Y.restrictGroup ρ
    let a' : EdidinGrahamStablePair (K := k) s j' Yρ.toStackOver.chowDimension :=
      ⟨a.codim, ha', a.pair, a.classifying, a.classifies⟩
    ∃ π : w.source.action.action ⟶ Y.action.action,
      Nonempty (w.hom ≅ π ≫ f) ∧
      IsEquivariantChowInducedTest ρ
        (EquivariantChowTest.mk Yρ (𝟙 Yρ.action.action)) a
        (EquivariantChowTest.mk w.source π) e ∧
      IsEquivariantChowInducedTest ρ
        (EquivariantChowTest.mk Yρ (𝟙 Yρ.action.action)) a'
        (EquivariantChowTest.mk w.source π) e := by
  classical
  let Yρ := Y.restrictGroup ρ
  let := a.pair.action
  let := a.pair.openTorsor.act
  rcases hInd with ⟨U, E, hU, hAct, fE, i, q, hfE, hUnit, hComm, hq, he, hmod1, hmod2⟩
  set p := coherentActionFibreProjection (yonedaGrp.obj (Torus s))
    (equivariantChowToPoint Yρ) (equivariantChowToPoint U) fE with hp
  obtain ⟨π, hπ_iso, huniq⟩ := hUnit Y p
  obtain ⟨hπ_iso⟩ := hπ_iso
  obtain ⟨hcomp⟩ := affineEquivariantDMStack_restrictGroupHom_comp ρ π f
  have hpf : Nonempty ((i ≫ AffineEquivariantDMStack.restrictGroupHom ρ (π ≫ f)) ≅
      p ≫ AffineEquivariantDMStack.restrictGroupHom ρ f) :=
    ⟨CategoryTheory.Bicategory.whiskerLeftIso i hcomp |>.trans
      ((CategoryTheory.Bicategory.associator i
        (AffineEquivariantDMStack.restrictGroupHom ρ π)
        (AffineEquivariantDMStack.restrictGroupHom ρ f)).symm |>.trans
        (CategoryTheory.Bicategory.whiskerRightIso hπ_iso
          (AffineEquivariantDMStack.restrictGroupHom ρ f)))⟩
  obtain ⟨g₀, _hg₀, huniq'⟩ := hUnit X (p ≫ AffineEquivariantDMStack.restrictGroupHom ρ f)
  have iso₁ : Nonempty (g₀ ≅ w.hom) := huniq' w.hom hComm
  have iso₂ : Nonempty (g₀ ≅ π ≫ f) := huniq' (π ≫ f) hpf
  refine ⟨π, ?_, ?_, ?_⟩
  · obtain ⟨iso₁'⟩ := iso₁
    obtain ⟨iso₂'⟩ := iso₂
    exact ⟨iso₁'.symm.trans iso₂'⟩
  · exact ⟨U, E, hU, hAct, fE, i, q, hfE, hUnit,
      ⟨hπ_iso.trans (CategoryTheory.Bicategory.rightUnitor p).symm⟩,
      hq, he, hmod1, hmod2⟩
  · exact ⟨U, E, hU, hAct, fE, i, q, hfE, hUnit,
      ⟨hπ_iso.trans (CategoryTheory.Bicategory.rightUnitor p).symm⟩,
      hq, he, hmod1, hmod2⟩


end HodgeAtoms.Stack
