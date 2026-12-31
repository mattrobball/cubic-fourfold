module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

theorem mixedSwap_section_lift {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {x y z : C} (i : x ≅ y) (b : P.obj x = P.obj y) (hi : P.map i.hom = eqToHom b)
    {U V : D} (f : U ⟶ V) (g : x ⟶ z) (hg : P.IsHomLift f g) :
    P.IsHomLift f (i.inv ≫ g) := by
  refine IsHomLift.of_fac' P f _ (b.symm.trans (IsHomLift.domain_eq P f g))
    (IsHomLift.codomain_eq P f g) ?_
  apply (cancel_epi (P.map i.hom)).mp
  rw [← P.map_comp, i.hom_inv_id_assoc, IsHomLift.fac' P f g, hi, eqToHom_trans_assoc]

theorem mixedSwap_section_conjugate {C D H : Type*} [Category* C] [Category* D] [Category* H]
    {R R' : C ⥤ D} (i : R ≅ R') (B E : D ⥤ H) (π : E ⟶ B)
    (s : R ⋙ B ⟶ R ⋙ E) (hs : s ≫ Functor.whiskerLeft R π = 𝟙 _)
    (b : ∀ x, B.obj (R.obj x) = B.obj (R'.obj x))
    (hi : ∀ x, B.map (i.hom.app x) = eqToHom (b x)) :
    ∃ s' : R' ⋙ B ⟶ R' ⋙ E,
      s' ≫ Functor.whiskerLeft R' π = 𝟙 _ ∧
      (∀ x, s'.app x = eqToHom (b x).symm ≫ s.app x ≫ E.map (i.hom.app x)) ∧
      ∀ x (t : D) (g : R.obj x ⟶ t),
        s'.app x ≫ E.map (i.inv.app x ≫ g) = eqToHom (b x).symm ≫ s.app x ≫ E.map g := by
  let s' := Functor.whiskerRight i.inv B ≫ s ≫ Functor.whiskerRight i.hom E
  have ha (x : C) : s'.app x = eqToHom (b x).symm ≫ s.app x ≫ E.map (i.hom.app x) := by
    have h : B.map (i.inv.app x) = eqToHom (b x).symm := by
      apply (cancel_epi (B.map (i.hom.app x))).mp
      rw [← B.map_comp, i.hom_inv_id_app, B.map_id, hi, eqToHom_trans]
      rfl
    exact congrArg (fun m => m ≫ s.app x ≫ E.map (i.hom.app x)) h
  refine ⟨s', ?_, ha, ?_⟩
  · ext x
    have hx : s.app x ≫ π.app (R.obj x) = 𝟙 _ := NatTrans.congr_app hs x
    change s'.app x ≫ π.app (R'.obj x) = 𝟙 _
    rw [ha, Category.assoc, Category.assoc, π.naturality, ← Category.assoc (s.app x),
      hx, Category.id_comp, hi, eqToHom_trans]
    rfl
  · intro x t g
    rw [ha, Category.assoc, Category.assoc, ← E.map_comp, i.hom_inv_id_app_assoc]

end HodgeAtoms
