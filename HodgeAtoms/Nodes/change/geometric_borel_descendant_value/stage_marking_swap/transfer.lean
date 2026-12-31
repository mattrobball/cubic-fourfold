module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.value
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.conjugate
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

theorem mixedSwap_section_left {U V Z : Over S} (b : U = V)
    (g : U ⟶ Z) {Y : Scheme.{0}} (h : U.left = Y) (k : V.left = Y)
    (u : Y ⟶ Z.left) (hg : g.left = eqToHom h ≫ u) :
    (eqToHom b.symm ≫ g).left = eqToHom k ≫ u := by
  subst V
  rw [eqToHom_refl, Category.id_comp]
  exact hg

theorem mixedSwap_section_transfer
    (hK : (show F.val ⟶ F.val from Eq.mp
      (congrArg (fun C : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => C ⟶ C) A.restrict)
      ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).vcomp K =
        Pseudofunctor.StrongTrans.id F.val)
    {C M : Type*} [Category* C] [Category* M] (z : C ⥤ M) (r : M ⥤ M) (Y : M ⥤ StackActionQuotientTotal T A)
    (i : r ⋙ Y ≅ Y ⋙ stackActionQuotientTotalMap T α)
    (hi : ∀ x, ∃ b, (stackActionQuotientProjection T A).map (i.hom.app x) = eqToHom b)
    (GX : C ⥤ F.val.CoGrothendieck) (D : C → Scheme.{0})
    (hX : ∀ x, (GX.obj x).base.left = D x)
    (hw : ∀ x, (Y.obj (r.obj (z.obj x))).base.base.left = D x) (hy : ∀ x, (Y.obj (z.obj x)).base.base.left = D x) :
    let H := quotientSlice (T).X (Over.mk (𝟙 S))
    let B := Pseudofunctor.CoGrothendieck.forget H
    let E := torsorTotalSpace T ⋙ Mod.forget (D := Over S) (T).X
    let R := (z ⋙ r) ⋙ Y ⋙ Pseudofunctor.CoGrothendieck.forget _
    let R' := z ⋙ Y ⋙ Pseudofunctor.CoGrothendieck.forget _
    ∀ (t : H.CoGrothendieck) (u : ∀ x, D x ⟶ (E.obj t).left)
      (ρ : ∀ x, R.obj x ⟶ t) (s : R ⋙ B ⟶ R ⋙ E),
    s ≫ Functor.whiskerLeft R (torsorTotalProjection T) = 𝟙 _ →
    (∀ x, (s.app x ≫ E.map (ρ x)).left = eqToHom (hw x) ≫ u x ∧
      ∃ e : (⟨(Y.obj (r.obj (z.obj x))).base.base, coherentEquivariantMap_at T A _ _ (s.app x)
        (Y.obj (r.obj (z.obj x))).fiber⟩ : F.val.CoGrothendieck) ≅ GX.obj x,
        e.hom.base.left = eqToHom (hw x) ≫ eqToHom (hX x).symm) →
    ∃ s' : R' ⋙ B ⟶ R' ⋙ E,
      s' ≫ Functor.whiskerLeft R' (torsorTotalProjection T) = 𝟙 _ ∧
      ∀ x, (s'.app x ≫ E.map ((i.inv.app (z.obj x)).base ≫ ρ x)).left = eqToHom (hy x) ≫ u x ∧
      ∃ e : (⟨(Y.obj (z.obj x)).base.base, coherentEquivariantMap_at T A _ _ (s'.app x)
        (Y.obj (z.obj x)).fiber⟩ : F.val.CoGrothendieck) ≅ (map K).obj (GX.obj x),
        e.hom.base.left = eqToHom (hy x) ≫ eqToHom (hX x).symm := by
  intro H B E R R' t u ρ s hs hv
  let j : R ≅ R' := Functor.isoWhiskerLeft z (Functor.isoWhiskerRight i (Pseudofunctor.CoGrothendieck.forget _))
  choose b hb using (fun x => hi (z.obj x))
  obtain ⟨s', hs', ha, hu⟩ := mixedSwap_section_conjugate j B E (torsorTotalProjection T) s hs b hb
  refine ⟨s', hs', fun x => ?_⟩
  obtain ⟨h, e, he⟩ := hv x
  constructor
  · exact (congrArg CommaMorphism.left (hu x t (ρ x))).trans
      (mixedSwap_section_left (b x) _ (hw x) (hy x) _ h)
  · obtain ⟨e', he'⟩ := mixedSwap_value A F.property.1 α K hK (Y.obj (r.obj (z.obj x))) (Y.obj (z.obj x))
      (i.hom.app (z.obj x)) (b x) (s.app x) (GX.obj x) e
    rw [ha x]
    exact ⟨e', (congrArg CommaMorphism.left he').trans
      (mixedSwap_section_left (b x) _ (hw x) (hy x) _ he)⟩

end HodgeAtoms
