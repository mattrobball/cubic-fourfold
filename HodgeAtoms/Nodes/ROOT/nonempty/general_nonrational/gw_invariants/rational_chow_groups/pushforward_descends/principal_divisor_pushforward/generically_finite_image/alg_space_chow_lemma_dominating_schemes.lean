module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_fiber_dominant_lift
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import Mathlib.Data.Int.Interval

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Chow's lemma for a diagram `M₁ ⟶ M₃ ⟵ M₂` of separated finite-type integral algebraic spaces
over a field `K` (`g₁` proper dominant, `g₂` proper birational): there exist normal integral
separated finite-type schemes `S₁, S₂` over `K` of the same dimension `k + 1`, proper birational
morphisms `h₁ : S₁ ⟶ M₁` and `h₂ : S₂ ⟶ M₂`, and a proper dominant morphism of schemes
`g_S : S₁ ⟶ S₂` over `K` such that `h₁ ≫ g₁ ≅ g_S ≫ (h₂ ≫ g₂)`.
Proved via the single-space cover `chowSchemeCover_single` applied to `M₂` and then to the
reduced closure of `g₁⁻¹(U')` in `M₁ ×_{M₃} S₂` (see `chowFiberDominantLift`). -/
@[blueprint "generically_finite_image.alg_space_chow_lemma_dominating_schemes"]
theorem algSpace_chowLemma_dominatingSchemes {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ M₃ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₃ : IsDeligneMumford (StackOver.ofAlgSpace M₃).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₃) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₃))
    (hM₃_int : integralAlgebraicSpace M₃.left)
    (W₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hW₁_top : W₁.W.objects.prop = ⊤)
    (hW₁_dim : W₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (W₂ : IntegralClosedSubstack (StackOver.ofAlgSpace M₂))
    (hW₂_top : W₂.W.objects.prop = ⊤)
    (hW₂_dim : W₂.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (g₁ : M₁ ⟶ M₃)
    (g₁Stack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₃))
    (hg₁_eq : g₁Stack.left = HodgeAtoms.Stack.ofPresheafHom g₁.left.hom)
    (hg₁_proper : IsProperMorphismDMStacks hM₁ hM₃ g₁Stack)
    (hg₁_dense : DenseRange (Points.map g₁.left.hom))
    (g₂ : M₂ ⟶ M₃)
    (g₂Stack : StackOver.Hom (StackOver.ofAlgSpace M₂) (StackOver.ofAlgSpace M₃))
    (hg₂_eq : g₂Stack.left = HodgeAtoms.Stack.ofPresheafHom g₂.left.hom)
    (hg₂_proper : IsProperMorphismDMStacks hM₂ hM₃ g₂Stack)
    (hg₂_birat : ∃ (U : Scheme.{u}) (j₂ : yoneda.obj U ⟶ M₂.left.obj)
      (j₃ : yoneda.obj U ⟶ M₃.left.obj),
      Nonempty U ∧
      (@IsOpenImmersion).presheaf j₂ ∧ DenseRange (Points.map j₂) ∧
      (@IsOpenImmersion).presheaf j₃ ∧ DenseRange (Points.map j₃) ∧
      j₂ ≫ g₂.left.hom = j₃) :
    ∃ (S₁ S₂ : Scheme.{u})
      (hS₁_over : S₁.Over (Spec (.of K))) (hS₂_over : S₂.Over (Spec (.of K)))
      (gS : S₁ ⟶ S₂),
      letI := hS₁_over
      letI := hS₂_over
      IsIntegral S₁ ∧ IsIntegral S₂ ∧
      IsNormalScheme S₁ ∧ IsNormalScheme S₂ ∧
      IsSeparated (S₁ ↘ Spec (.of K)) ∧
      LocallyOfFiniteType (S₁ ↘ Spec (.of K)) ∧
      QuasiCompact (S₁ ↘ Spec (.of K)) ∧
      IsSeparated (S₂ ↘ Spec (.of K)) ∧
      LocallyOfFiniteType (S₂ ↘ Spec (.of K)) ∧
      QuasiCompact (S₂ ↘ Spec (.of K)) ∧
      gS.IsOver (Spec (.of K)) ∧
      IsProper gS ∧ IsDominant gS ∧
      let S₁Alg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))
      let S₂Alg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K)))
      let S₁Stack := StackOver.ofAlgSpace S₁Alg
      let S₂Stack := StackOver.ofAlgSpace S₂Alg
      topologicalKrullDim S₁ = (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) ∧
      topologicalKrullDim S₂ = (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) ∧
      (IsDeligneMumford S₁Stack.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack S₁Stack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S₁Stack) ∧
      (IsDeligneMumford S₂Stack.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack S₂Stack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S₂Stack) ∧
      ∃ (SW₁ : IntegralClosedSubstack S₁Stack)
        (νS₁ : normalizationDatum S₁Stack SW₁)
        (SW₂ : IntegralClosedSubstack S₂Stack)
        (νS₂ : normalizationDatum S₂Stack SW₂)
        (gSStack : StackOver.Hom S₁Stack S₂Stack)
        (h₁ : S₁Alg ⟶ M₁)
        (h₁Stack : StackOver.Hom S₁Stack (StackOver.ofAlgSpace M₁))
        (h₂ : S₂Alg ⟶ M₂)
        (h₂Stack : StackOver.Hom S₂Stack (StackOver.ofAlgSpace M₂)),
        SW₁.W.objects.prop = ⊤ ∧
        SW₁.dimension = (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) ∧
        SW₂.W.objects.prop = ⊤ ∧
        SW₂.dimension = (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) ∧
        gSStack.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map gS) ∧
        (∀ (hS₁_good : IsDeligneMumford S₁Stack.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack S₁Stack ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack S₁Stack)
          (hS₂_good : IsDeligneMumford S₂Stack.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack S₂Stack ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack S₂Stack),
          IsProperMorphismDMStacks hS₁_good hS₂_good gSStack ∧
          IsProperMorphismDMStacks hS₁_good hM₁ h₁Stack ∧
          IsProperMorphismDMStacks hS₂_good hM₂ h₂Stack) ∧
        h₁Stack.left = HodgeAtoms.Stack.ofPresheafHom h₁.left.hom ∧
        h₂Stack.left = HodgeAtoms.Stack.ofPresheafHom h₂.left.hom ∧
        (∃ (U₁ : Scheme.{u}) (i₁ : U₁ ⟶ S₁) (j₁ : yoneda.obj U₁ ⟶ M₁.left.obj),
          Nonempty U₁ ∧ IsOpenImmersion i₁ ∧ DenseRange i₁ ∧
          (@IsOpenImmersion).presheaf j₁ ∧ DenseRange (Points.map j₁) ∧
          yoneda.map i₁ ≫ h₁.left.hom = j₁) ∧
        (∃ (U₂ : Scheme.{u}) (i₂ : U₂ ⟶ S₂) (j₂ : yoneda.obj U₂ ⟶ M₂.left.obj),
          Nonempty U₂ ∧ IsOpenImmersion i₂ ∧ DenseRange i₂ ∧
          (@IsOpenImmersion).presheaf j₂ ∧ DenseRange (Points.map j₂) ∧
          yoneda.map i₂ ≫ h₂.left.hom = j₂) ∧
        Nonempty (((show S₁Stack.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor from h₁Stack.left) ≫ g₁Stack.left) ≅
          (show S₁Stack.X.toSchPseudofunctor ⟶ S₂Stack.X.toSchPseudofunctor from gSStack.left) ≫
            ((show S₂Stack.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from h₂Stack.left) ≫
              g₂Stack.left)) := by
  obtain ⟨S₂, hS₂_over, hS₂_int, hS₂_norm, hS₂_sep, hS₂_lft, hS₂_qc, hS₂_dim, hS₂_good, SW₂, h₂,
    h₂Stack, hSW₂_top, hSW₂_dim, hh₂_eq, hh₂_proper, hh₂_birat⟩ :=
    chowSchemeCover_single k hk M₂ hM₂ W₂ hW₂_top hW₂_dim
  obtain ⟨S₁, hS₁_over, gS, hS₁_int, hS₁_norm, hS₁_sep, hS₁_lft, hS₁_qc, hgS_over, hgS_proper,
    hgS_dom, hS₁_dim, hS₁_good, SW₁, gSStack, h₁, h₁Stack, hSW₁_top, hSW₁_dim, hgS_eq, hprop,
    hh₁_eq, hh₁_birat, hiso⟩ :=
    chowFiberDominantLift k hk M₁ M₂ M₃ hM₁ hM₂ hM₃ hM₃_int W₁ hW₁_top hW₁_dim g₁ g₁Stack hg₁_eq
      hg₁_proper hg₁_dense g₂ g₂Stack hg₂_eq hg₂_proper hg₂_birat S₂ hS₂_over hS₂_int hS₂_good h₂
      h₂Stack hh₂_eq (hh₂_proper hS₂_good) hh₂_birat
  obtain ⟨ν₁⟩ := dmStackNormalization_exists K _ SW₁
  obtain ⟨ν₂⟩ := dmStackNormalization_exists K _ SW₂
  exact ⟨S₁, S₂, hS₁_over, hS₂_over, gS, hS₁_int, hS₂_int, hS₁_norm, hS₂_norm, hS₁_sep, hS₁_lft,
    hS₁_qc, hS₂_sep, hS₂_lft, hS₂_qc, hgS_over, hgS_proper, hgS_dom, hS₁_dim, hS₂_dim, hS₁_good,
    hS₂_good, SW₁, ν₁, SW₂, ν₂, gSStack, h₁, h₁Stack, h₂, h₂Stack, hSW₁_top, hSW₁_dim, hSW₂_top,
    hSW₂_dim, hgS_eq, fun a b => ⟨(hprop a b).1, (hprop a b).2, hh₂_proper b⟩, hh₁_eq, hh₂_eq,
    hh₁_birat, hh₂_birat, hiso⟩

end HodgeAtoms.Stack
