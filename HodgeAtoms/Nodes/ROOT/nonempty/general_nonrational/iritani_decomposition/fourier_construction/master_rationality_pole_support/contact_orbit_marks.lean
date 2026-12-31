module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_orbit_sections

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


open CartesianMonoidalCategory

/-- Two marked representatives related by a group element pull the universal
section back to sections related by that same element on the marked base. -/
theorem contact_orbit_marks {S : Scheme.{0}} (G : Grp (Over S))
    {x y z : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (k l : x ⟶ y) (ρ : y ⟶ z) (hρ : k ≫ ρ = l ≫ ρ)
    {D V X : Over S} (r r' : D ⟶ V) (a : D ⟶ G.X)
    (i : x.base.left ≅ D.left) (j : y.base.left ≅ V.left)
    (hk : k.base.left ≫ j.hom = i.hom ≫ r.left)
    (hl : l.base.left ≫ j.hom = i.hom ≫ r'.left) :
    let E := torsorTotalSpace G
    let π := torsorTotalProjection G
    let Sec := fun b : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck =>
      {s : b.base ⟶ (E.obj b).X // s ≫ π.app b = 𝟙 _}
    ∀ (p : V ⟶ (E.obj z).X) (s : Sec y),
      (s.val ≫ (E.map ρ).hom).left = j.hom ≫ p.left →
      a • (r ≫ p) = r' ≫ p →
      ∃ (u v : Sec x) (g : x.base ⟶ G.X),
        u.val ≫ (E.map k).hom = k.base ≫ s.val ∧
        v.val ≫ (E.map l).hom = l.base ≫ s.val ∧ g • u.val = v.val ∧
        ∀ (b : x.base ⟶ X) (c : D ⟶ X), i.inv ≫ b.left = c.left →
          i.inv ≫ (lift g b).left = (lift a c).left := by
  intro E π Sec p s hp ha
  have hr : (k.base ≫ s.val ≫ (E.map ρ).hom).left = i.hom ≫ (r ≫ p).left := by
    rw [Over.comp_left, hp, ← Category.assoc, hk, Category.assoc, Over.comp_left]
  have hr' : (l.base ≫ s.val ≫ (E.map ρ).hom).left = i.hom ≫ (r' ≫ p).left := by
    rw [Over.comp_left, hp, ← Category.assoc, hl, Category.assoc, Over.comp_left]
  have hi : i.hom ≫ D.hom = x.base.hom := by
    rw [← Over.w (r ≫ p), ← Category.assoc, ← hr, Over.w]
  let d : x.base ⟶ D := Over.homMk i.hom hi
  have eq : k.base ≫ s.val ≫ (E.map ρ).hom = d ≫ r ≫ p := Over.OverMorphism.ext hr
  have eq' : l.base ≫ s.val ≫ (E.map ρ).hom = d ≫ r' ≫ p := Over.OverMorphism.ext hr'
  have hg : (d ≫ a) • (k.base ≫ s.val ≫ (E.map ρ).hom) = l.base ≫ s.val ≫ (E.map ρ).hom := by
    rw [eq, eq', ← ModObj.comp_smul, ha]
  obtain ⟨u, v, hu, hv, huv⟩ := contact_orbit_sections G k l ρ hρ s (d ≫ a) hg
  refine ⟨u, v, d ≫ a, hu, hv, huv, ?_⟩
  intro b c hb
  have hb' : b = d ≫ c := by
    apply Over.OverMorphism.ext
    change b.left = i.hom ≫ c.left
    rw [← hb, i.hom_inv_id_assoc]
  rw [hb', ← comp_lift, Over.comp_left]
  exact i.inv_hom_id_assoc _

end HodgeAtoms
