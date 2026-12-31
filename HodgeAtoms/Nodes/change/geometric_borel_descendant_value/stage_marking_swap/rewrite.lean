module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.value
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.transfer
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))


local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F.val)
    (α : A.action ⟶ A.action) (K : F.val ⟶ F.val)

theorem mixedSwap_section_rewrite
    (hK : (show F.val ⟶ F.val from Eq.mp
      (congrArg (fun C : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => C ⟶ C) A.restrict)
      ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).vcomp K =
        Pseudofunctor.StrongTrans.id F.val)
    {C M : Type*} [Category* C] [Category* M]
    (J : C ⥤ M) (z : C ⥤ M) (r : M ⥤ M) (hJ : J = z ⋙ r) (W : M ⥤ StackActionQuotientTotal T A)
    (i : r ⋙ W ≅ W ⋙ stackActionQuotientTotalMap T α)
    (hi : ∀ x, ∃ b, (stackActionQuotientProjection T A).map (i.hom.app x) = eqToHom b)
    (GX : C ⥤ F.val.CoGrothendieck) (D : C → Scheme.{0})
    (hX : ∀ x, (GX.obj x).base.left = D x)
    (χ : ∀ x, (W.obj (J.obj x)).base.base.left ⟶ D x)
    (χ' : ∀ x, (W.obj (z.obj x)).base.base.left ⟶ D x)
    (hw : ∀ x, ∃ b, χ x = eqToHom b) (hy : ∀ x, ∃ b, χ' x = eqToHom b) :
    let H := quotientSlice (T).X (Over.mk (𝟙 S))
    let B := Pseudofunctor.CoGrothendieck.forget H
    let E := torsorTotalSpace T ⋙ Mod.forget (D := Over S) (T).X
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let R' := z ⋙ R
    ∀ (t : H.CoGrothendieck) (u u' : ∀ x, D x ⟶ (E.obj t).left) (_hu : ∀ x, u x = u' x)
      (ρ ρ' : ∀ x, R.obj x ⟶ t) (_hr : ∀ x, ρ' x = (i.inv.app x).base ≫ ρ (r.obj x))
      (s : (J ⋙ R) ⋙ B ⟶ (J ⋙ R) ⋙ E),
    s ≫ Functor.whiskerLeft (J ⋙ R) (torsorTotalProjection T) = 𝟙 _ →
    (∀ x, (s.app x ≫ E.map (ρ (J.obj x))).left = χ x ≫ u x ∧
      ∃ e : (⟨(W.obj (J.obj x)).base.base, coherentEquivariantMap_at T A _ _ (s.app x)
        (W.obj (J.obj x)).fiber⟩ : F.val.CoGrothendieck) ≅ GX.obj x,
        e.hom.base.left = χ x ≫ eqToHom (hX x).symm) →
    ∃ s' : R' ⋙ B ⟶ R' ⋙ E,
      s' ≫ Functor.whiskerLeft R' (torsorTotalProjection T) = 𝟙 _ ∧
      ∀ x, (s'.app x ≫ E.map (ρ' (z.obj x))).left = χ' x ≫ u' x ∧
      ∃ e : (⟨(W.obj (z.obj x)).base.base, coherentEquivariantMap_at T A _ _ (s'.app x)
        (W.obj (z.obj x)).fiber⟩ : F.val.CoGrothendieck) ≅ (map K).obj (GX.obj x),
        e.hom.base.left = χ' x ≫ eqToHom (hX x).symm := by
  subst J
  intro H B E R R' t u u' hu ρ ρ' hr s hs hv
  choose b hb using hw
  choose b' hb' using hy
  obtain ⟨s', hs', hv'⟩ := mixedSwap_section_transfer F A α K hK z r W i hi
    GX D hX b b' t u' (fun x => ρ (r.obj (z.obj x))) s hs
    (fun x => by
      have h := hv x
      rw [hb x, hu x] at h
      exact h)
  refine ⟨s', hs', fun x => ?_⟩
  rw [hr, hb']
  exact hv' x

end HodgeAtoms
