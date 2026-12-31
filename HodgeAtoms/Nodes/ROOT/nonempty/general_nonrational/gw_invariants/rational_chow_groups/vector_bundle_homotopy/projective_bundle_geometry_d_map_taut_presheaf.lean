module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautological_quotient_factorization_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.finiteLocallyFree_pullbackComp_unitality
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionsBaseChange
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SectionPresheafMap

/-- Compatible pointwise morphisms of cartesian scheme families (possibly along a base functor `m`)
induce a morphism of presheaves of sections. -/
def cartesianSchemeSections_map_of_pointwise
    {C D : Type*} [Category C] [Category D] (m : C ⥤ D)
    {P : C ⥤ Scheme.{u}} {Q B : D ⥤ Scheme.{u}} (π : P ⟶ m ⋙ B) (σ : Q ⟶ B)
    (hπ : NatTrans.Equifibered π) (hσ : NatTrans.Equifibered σ)
    (ψ : ∀ y : C, P.obj y ⟶ Q.obj (m.obj y))
    (hψπ : ∀ y, ψ y ≫ σ.app (m.obj y) = π.app y)
    (hψ : ∀ {y' y : C} (a : y' ⟶ y), ψ y' ≫ Q.map (m.map a) = P.map a ≫ ψ y) :
    cartesianSchemeSections π hπ ⟶ m.op ⋙ cartesianSchemeSections σ hσ where
  app y := TypeCat.ofHom fun s => ⟨s.val ≫ ψ y.unop, by
    change (s.val ≫ ψ y.unop) ≫ σ.app (m.obj y.unop) = 𝟙 _
    rw [Category.assoc, hψπ y.unop]
    exact s.property⟩
  naturality y z a := by
    ext s
    apply Subtype.ext
    apply (hσ (m.map a.unop)).hom_ext
    · change ((cartesianSchemeSections π hπ).map a s).val ≫ ψ z.unop ≫ Q.map (m.map a.unop) =
        ((cartesianSchemeSections σ hσ).map (m.map a.unop).op ⟨s.val ≫ ψ y.unop, by
          change (s.val ≫ ψ y.unop) ≫ σ.app (m.obj y.unop) = 𝟙 _
          rw [Category.assoc, hψπ y.unop]
          exact s.property⟩).val ≫ Q.map (m.map a.unop)
      have hp : ((cartesianSchemeSections π hπ).map a s).val ≫ P.map a.unop =
          B.map (m.map a.unop) ≫ s.val :=
        (hπ a.unop).lift_fst _ _ _
      have hq : ((cartesianSchemeSections σ hσ).map (m.map a.unop).op ⟨s.val ≫ ψ y.unop, by
            change (s.val ≫ ψ y.unop) ≫ σ.app (m.obj y.unop) = 𝟙 _
            rw [Category.assoc, hψπ y.unop]
            exact s.property⟩).val ≫ Q.map (m.map a.unop) =
          B.map (m.map a.unop) ≫ (s.val ≫ ψ y.unop) :=
        (hσ (m.map a.unop)).lift_fst _ _ _
      rw [hψ a.unop, ← Category.assoc, hp, Category.assoc, hq]
    · change ((cartesianSchemeSections π hπ).map a s).val ≫ ψ z.unop ≫ σ.app (m.obj z.unop) =
        ((cartesianSchemeSections σ hσ).map (m.map a.unop).op ⟨s.val ≫ ψ y.unop, by
          change (s.val ≫ ψ y.unop) ≫ σ.app (m.obj y.unop) = 𝟙 _
          rw [Category.assoc, hψπ y.unop]
          exact s.property⟩).val ≫ σ.app (m.obj z.unop)
      rw [hψπ z.unop]
      exact ((cartesianSchemeSections π hπ).map a s).property.trans
        (((cartesianSchemeSections σ hσ).map (m.map a.unop).op _).property).symm

/-- The underlying morphism of the section induced by `cartesianSchemeSections_map_of_pointwise`
is the composite of the original section's morphism with the pointwise morphism. -/
theorem cartesianSchemeSections_map_of_pointwise_app_val
    {C D : Type*} [Category C] [Category D] (m : C ⥤ D)
    {P : C ⥤ Scheme.{u}} {Q B : D ⥤ Scheme.{u}} (π : P ⟶ m ⋙ B) (σ : Q ⟶ B)
    (hπ : NatTrans.Equifibered π) (hσ : NatTrans.Equifibered σ)
    (ψ : ∀ y : C, P.obj y ⟶ Q.obj (m.obj y))
    (hψπ : ∀ y, ψ y ≫ σ.app (m.obj y) = π.app y)
    (hψ : ∀ {y' y : C} (a : y' ⟶ y), ψ y' ≫ Q.map (m.map a) = P.map a ≫ ψ y)
    (y : Cᵒᵖ) (s : (cartesianSchemeSections π hπ).obj y) :
    ((cartesianSchemeSections_map_of_pointwise m π σ hπ hσ ψ hψπ hψ).app y s).val =
      s.val ≫ ψ y.unop := by
  simp only [cartesianSchemeSections_map_of_pointwise]
  rfl

/-- If every pointwise morphism is an isomorphism, the induced morphism of presheaves of sections
is an isomorphism. -/
theorem cartesianSchemeSections_map_of_pointwise_isIso
    {C D : Type*} [Category C] [Category D] (m : C ⥤ D)
    {P : C ⥤ Scheme.{u}} {Q B : D ⥤ Scheme.{u}} (π : P ⟶ m ⋙ B) (σ : Q ⟶ B)
    (hπ : NatTrans.Equifibered π) (hσ : NatTrans.Equifibered σ)
    (ψ : ∀ y : C, P.obj y ⟶ Q.obj (m.obj y))
    (hψπ : ∀ y, ψ y ≫ σ.app (m.obj y) = π.app y)
    (hψ : ∀ {y' y : C} (a : y' ⟶ y), ψ y' ≫ Q.map (m.map a) = P.map a ≫ ψ y)
    (hiso : ∀ y, IsIso (ψ y)) :
    IsIso (cartesianSchemeSections_map_of_pointwise m π σ hπ hσ ψ hψπ hψ) := by
  haveI : ∀ y, IsIso (ψ y) := hiso
  haveI : ∀ y, IsIso ((cartesianSchemeSections_map_of_pointwise m π σ hπ hσ ψ hψπ hψ).app y) := by
    intro y
    refine ⟨TypeCat.ofHom fun t => ⟨t.val ≫ inv (ψ y.unop), ?_⟩, ?_, ?_⟩
    · change (t.val ≫ inv (ψ y.unop)) ≫ π.app y.unop = 𝟙 _
      rw [← hψπ y.unop, Category.assoc, IsIso.inv_hom_id_assoc]
      exact t.property
    · ext s
      apply Subtype.ext
      change (s.val ≫ ψ y.unop) ≫ inv (ψ y.unop) = s.val
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · ext t
      apply Subtype.ext
      change (t.val ≫ inv (ψ y.unop)) ≫ ψ y.unop = t.val
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact NatIso.isIso_of_isIso_app _

/-- Two strong transformations into the total stack of a presheaf `F` are strictly equal if they
have the same projection to the base and the same section components (up to `HEq`). -/
theorem totalStackPresheaf_eq_of_proj_eq_section_eq
    {A X : SchPseudofunctor.{u}} {F : X.CoGrothendieckᵒᵖ ⥤ Type u}
    (f₁ f₂ : A ⟶ totalStack (Pseudofunctor.ofPresheaf.{u + 1} F))
    (hproj : f₁ ≫ totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F) =
      f₂ ≫ totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F))
    (hsec : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.obj b),
      HEq (((f₁.app b).toFunctor.obj x).fiber.down.as)
        (((f₂.app b).toFunctor.obj x).fiber.down.as)) :
    f₁ = f₂ := by
  have happ : ∀ b, f₁.app b = f₂.app b := by
    intro b
    apply Cat.Hom.ext
    apply CategoryTheory.Functor.ext
    · intro x y k
      have hbase_obj : ∀ z : A.obj b,
          ((f₁.app b).toFunctor.obj z).base = ((f₂.app b).toFunctor.obj z).base := fun z =>
        congrArg (fun g => ((g.app b).toFunctor.obj z)) hproj
      have hobj : ∀ z : A.obj b,
          (f₁.app b).toFunctor.obj z = (f₂.app b).toFunctor.obj z := fun z => by
        cases h1 : (f₁.app b).toFunctor.obj z with | mk b1 s1 =>
        cases h2 : (f₂.app b).toFunctor.obj z with | mk b2 s2 =>
        have hb : b1 = b2 := by
          have := hbase_obj z; rw [h1, h2] at this; exact this
        subst hb
        congr 1
        cases s1 with | up d1 =>
        cases s2 with | up d2 =>
        cases d1 with | mk a1 =>
        cases d2 with | mk a2 =>
        have hs := hsec b z
        rw [h1, h2] at hs
        have : a1 = a2 := eq_of_heq hs
        subst this
        rfl
      have hbase_map : ((f₁.app b).toFunctor.map k).base =
          eqToHom (hbase_obj x) ≫ ((f₂.app b).toFunctor.map k).base ≫
            eqToHom (hbase_obj y).symm := by
        have h := congrArg (fun g => (g.app b).toFunctor) hproj
        have hm := Functor.congr_hom h k
        exact hm
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
      change ((f₁.app b).toFunctor.map k).base =
        (eqToHom (hobj x) ≫ (f₂.app b).toFunctor.map k ≫ eqToHom (hobj y).symm).base
      have hcomp_base : ∀ {u v w : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)).obj b}
          (p : u ⟶ v) (q : v ⟶ w), (p ≫ q).base = p.base ≫ q.base := fun _ _ => rfl
      have heq_base : ∀ {u v : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)).obj b}
          (h : u = v), (eqToHom h).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
        intro u v h; subst h; rfl
      rw [hcomp_base, hcomp_base, heq_base, heq_base]
      exact hbase_map
    · intro z
      have hbase_obj : ((f₁.app b).toFunctor.obj z).base = ((f₂.app b).toFunctor.obj z).base :=
        congrArg (fun g => ((g.app b).toFunctor.obj z)) hproj
      cases h1 : (f₁.app b).toFunctor.obj z with | mk b1 s1 =>
      cases h2 : (f₂.app b).toFunctor.obj z with | mk b2 s2 =>
      have hb : b1 = b2 := by rw [h1, h2] at hbase_obj; exact hbase_obj
      subst hb
      congr 1
      cases s1 with | up d1 =>
      cases s2 with | up d2 =>
      cases d1 with | mk a1 =>
      cases d2 with | mk a2 =>
      have hs := hsec b z
      rw [h1, h2] at hs
      have : a1 = a2 := eq_of_heq hs
      subst this
      rfl
  change Pseudofunctor.StrongTrans _ _ at f₁ f₂
  cases f₁ with | mk app1 nat1 nn1 ni1 nc1 =>
  cases f₂ with | mk app2 nat2 nn2 ni2 nc2 =>
  have happ_eq : app1 = app2 := funext happ
  subst happ_eq
  have hnat_eq : @nat1 = @nat2 := by
    funext a b u
    apply Iso.ext
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext z
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
    have hbase : ∀ {g₁ g₂ : A ⟶ X}, g₁ = g₂ →
        HEq ((g₁.naturality u).hom.toNatTrans.app z) ((g₂.naturality u).hom.toNatTrans.app z) := by
      intro g₁ g₂ h; subst h; rfl
    have hnat_raw := hbase hproj
    have hnat : ((nat1 u).hom.toNatTrans.app z).base ≫
        ((totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)).naturality u).hom.toNatTrans.app
          ((app1 a).toFunctor.obj z) =
        ((nat2 u).hom.toNatTrans.app z).base ≫
        ((totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)).naturality u).hom.toNatTrans.app
          ((app1 a).toFunctor.obj z) := by
      have h1 := eq_of_heq hnat_raw
      simp only [Pseudofunctor.StrongTrans.comp_naturality_hom_app, totalStackProj_app_map] at h1
      exact h1
    let isoNat := (Cat.Hom.toNatIso
      ((totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)).naturality u)).app
        ((app1 a).toFunctor.obj z)
    exact (cancel_mono isoNat.hom).mp hnat
  subst hnat_eq
  rfl

end SectionPresheafMap


end HodgeAtoms.Stack
