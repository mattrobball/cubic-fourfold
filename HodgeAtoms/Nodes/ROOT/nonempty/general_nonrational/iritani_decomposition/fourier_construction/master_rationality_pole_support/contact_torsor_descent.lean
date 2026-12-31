module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_torsor_line

public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cartesian_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_marked_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_torsor_charts
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_scheme_eval
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_labelled_charts
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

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

theorem contact_torsor_descent {Q : StackInGroupoids.{0}}
    {S₀ : Scheme.{0}} (G : Grp (Over S₀)) (X : Over S₀) [act : ModObj G.X X]
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S₀ G.X inferInstance X.left X.hom act L.obj)
    (R : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor) :
    letI : ModObj G.X (Over.mk X.hom) := act
    let Sec := fun x : Q.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _}
    ∀ ev : ∀ x, Sec x → ((R.obj x).base ⟶ X),
    (∃ v : ∀ x, (torsorTotalSpace G).obj (R.obj x) ⟶ ({ X := X, mod := act } : Mod (Over S₀) G.X),
      (∀ {x y} (k : x ⟶ y), (torsorTotalSpace G).map (R.map k) ≫ v y = v x) ∧
      ∀ x s, ev x s = s.val ≫ (v x).hom) →
    ∃ B : StackFiniteLocallyFreeModule Q, (∀ x t, (B.pullback x).rank t = 1) ∧
      ContactTorsorLine (Q := Q) G X L lin R χ ev B := by
  intro Sec ev H
  obtain ⟨v, hv, he⟩ := H
  obtain ⟨c, hi, hc, hn, hg⟩ := contact_marked_transport (Q := Q) G X L lin R χ v hv ev he
  have stable : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck}, (x ⟶ y) → Sec y → Nonempty (Sec x) := by
    intro x y k t
    obtain ⟨s, hs⟩ := torsor_exists_section G (R.map k) t.val t.property
    exact ⟨⟨s, hs⟩⟩
  have cover : ∀ x, ∃ (y : Q.toSchPseudofunctor.CoGrothendieck) (k : y ⟶ x),
      Flat k.base ∧ LocallyOfFinitePresentation k.base ∧ Surjective k.base ∧ Nonempty (Sec y) := by
    intro x
    obtain ⟨y, k, h₁, h₂, h₃, s, hs⟩ := contact_torsor_cover (Q := Q) G R χ x
    exact ⟨y, k, h₁, h₂, h₃, ⟨⟨s, hs⟩⟩⟩
  obtain ⟨B, hr, e, h⟩ := contact_cartesian_descent (Q := Q) Sec stable cover
    (fun x s => (Scheme.Modules.pullback (χ.inv.app x ≫ (ev x s).left)).obj L.obj)
    (fun _ _ => inferInstance) c hi hc
  refine ⟨B, hr, (contactTorsorLine_iff (Q := Q) G X L lin R χ ev B).mpr ?_⟩
  intro E' Sec' f
  refine ⟨e, ?_, ?_⟩
  · intro x y k s t hst
    obtain ⟨hh, hcomp⟩ := hn k s t hst
    exact ⟨hh, (h k s t).trans (by rw [hcomp])⟩
  · intro x s t g hst
    obtain ⟨ha, hp, hg'⟩ := hg x s t g hst
    refine ⟨ha, hp, ?_⟩
    have hi' : IsIso (stackFiniteLocallyFree_trans B (𝟙 x)).hom.hom :=
      (ObjectProperty.isIso_hom_iff _).mpr inferInstance
    apply (cancel_epi (stackFiniteLocallyFree_trans B (𝟙 x)).hom.hom).mp
    rw [← Category.assoc, h (𝟙 x) t t, h (𝟙 x) s t, Category.assoc, Category.assoc, hg']

end HodgeAtoms
