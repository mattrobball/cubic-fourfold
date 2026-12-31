module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.krull_dim_eq_height_of_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Data.Int.Interval

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Degree on the stack point space agrees with the dimension of the reduced closure. -/
@[blueprint "stack_point_height_substack"]
theorem pointHeight_iff_substackDimension {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (_hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (l : ℤ) (ξ : StackPoints X.X) :
    (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧
      (m : ℤ) = l) ↔
    ∃ (W : IntegralClosedSubstack X)
      (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      W.dimension = (if 0 ≤ l then (l.toNat : WithBot ℕ∞) else ⊥) ∧
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)) := by
  classical
  have hcontinuous : ∀ {V : Scheme.{u}} {Y : StackInGroupoids.{u}}
      (p : StackInGroupoids.Hom (schemeStack V) Y), Continuous (StackPoints.ofScheme p) := by
    intro V Y p
    exact continuous_iSup_rng (i := V) (continuous_iSup_rng (i := p) continuous_coinduced_rng)
  have hemb : ∀ W : IntegralClosedSubstack X,
      ∃ ι : StackPoints W.W.toStack → StackPoints X.X, Topology.IsClosedEmbedding ι ∧
        (∀ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack) (s : U),
          ι (StackPoints.ofScheme t s) =
            StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) s) ∧
        ∀ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          ι (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ := by
    intro W
    obtain ⟨ι, hι, hιmk⟩ := ClosedSubstack.exists_isClosedEmbedding_points W.W
    refine ⟨ι, hι, ?_, hιmk⟩
    intro U t s
    exact hιmk ⟨Spec (U.residueField s), ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩
  have key : ∀ (W : IntegralClosedSubstack X) (U : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t →
      IsRepresentableWith (HoldsViaSome @Surjective) t →
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)) →
      W.dimension = (@height _ (specializationPreorder (StackPoints X.X)) ξ : WithBot ℕ∞) := by
    intro W U t he hs hr
    obtain ⟨ι, hι, hcomp, -⟩ := hemb W
    have hZ := closedSubstack_inherits_stack_properties X W
    have hlift := etaleAtlas_lift_generization (W.W.toStackOver X) hZ t he hs
    have hfibre := etaleAtlas_eq_of_specializes_of_map_eq (W.W.toStackOver X) hZ t he
    have hrange : Set.range (fun s : U => ι (StackPoints.ofScheme t s)) = closure {ξ} :=
      (congrArg Set.range (funext (hcomp U t))).trans hr.symm
    rw [← W.dimension_eq_atlas U t he hs]
    refine topologicalKrullDim_eq_height_of_generization_lift
      (fun s : U => ι (StackPoints.ofScheme t s)) (hι.continuous.comp (hcontinuous t)) ξ hrange
      ?_ ?_
    · intro u y hy hyu
      rw [← hrange] at hy
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨u', hu', hEq⟩ := hlift u _ (hι.isInducing.specializes_iff.mp hyu)
      exact ⟨u', hu', congrArg ι hEq⟩
    · intro u' u huu' hback
      obtain ⟨u₁, hu₁, hEq⟩ := hlift u' _ (hι.isInducing.specializes_iff.mp hback)
      have hu₁u : u₁ = u := hfibre u₁ u (hu₁.trans huu') hEq
      subst u₁
      exact (huu'.antisymm hu₁).eq
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hcl : IsClosed (closure ({ξ} : Set (StackPoints X.X))) := isClosed_closure
    have hirr : IsIrreducible (closure ({ξ} : Set (StackPoints X.X))) :=
      isIrreducible_singleton.closure
    have hex := fun (T : Set (StackPoints X.X)) (h₁ : IsClosed T) (h₂ : IsIrreducible T) =>
      exists_integralClosedSubstack_of_isClosed_of_isIrreducible X _hX T h₁ h₂
    obtain ⟨V, hV⟩ := hex _ hcl hirr
    obtain ⟨U, t, he, hs⟩ := V.etaleAtlas_exists
    obtain ⟨ι, -, hcomp, hmk⟩ := hemb V
    have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t :=
      ⟨he.1, he.2.1, fun T a => (he.2.2 T a).imp fun R hR => hR.imp fun π hπ => by
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        infer_instance⟩
    have hsurj : Function.Surjective (StackPoints.ofScheme t) :=
      smoothAtlas_pointOfScheme_surjective V.W.toStack ⟨U, t, hsmooth, hs⟩
    have hr : closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X V.W).left)) := by
      ext y
      constructor
      · intro hy
        obtain ⟨⟨S, hS, x⟩, rfl⟩ := Quot.exists_rep y
        have hx : V.W.objects.prop ⟨Opposite.op S⟩ x := (hV ⟨S, hS, x⟩).2 hy
        obtain ⟨s, hs'⟩ := hsurj (Quot.mk _ ⟨S, hS, ⟨x, hx⟩⟩)
        exact ⟨s, (hcomp U t s).symm.trans ((congrArg ι hs').trans (hmk ⟨S, hS, ⟨x, hx⟩⟩))⟩
      · rintro ⟨s, rfl⟩
        obtain ⟨⟨S, hS, x⟩, hb⟩ := Quot.exists_rep (StackPoints.ofScheme t s)
        have h2 : StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V.W).left) s =
            Quot.mk _ ⟨S, hS, x.obj⟩ :=
          (hcomp U t s).symm.trans ((congrArg ι hb.symm).trans (hmk ⟨S, hS, x⟩))
        exact Set.mem_of_eq_of_mem h2 ((hV ⟨S, hS, x.obj⟩).1 x.property)
    refine ⟨V, U, t, ?_, he, hs, hr⟩
    rw [key V U t he hs hr, hm]
    simp
  · rintro ⟨W, U, t, hd, he, hs, hr⟩
    have hk := key W U t he hs hr
    rw [hd] at hk
    by_cases hl : 0 ≤ l
    · rw [ite_eq_left hl] at hk
      refine ⟨l.toNat, ?_, Int.toNat_of_nonneg hl⟩
      exact_mod_cast hk.symm
    · rw [ite_eq_right hl] at hk
      exact absurd hk.symm (by simp)

end HodgeAtoms.Stack
