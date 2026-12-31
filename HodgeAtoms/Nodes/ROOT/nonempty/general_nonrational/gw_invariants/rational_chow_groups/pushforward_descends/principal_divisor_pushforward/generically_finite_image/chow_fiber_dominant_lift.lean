module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_fiber_main_component
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_dense_open_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_proper_of_stack_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_points_dense_range
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Fiber-product lift over a fixed proper birational scheme cover `h₂ : S₂ ⟶ M₂`: given integral
`M₁` of dimension `k + 1`, proper dominant `g₁ : M₁ ⟶ M₃` and proper birational
`g₂ : M₂ ⟶ M₃` with `M₃` integral, there are a normal integral separated finite-type scheme `S₁`
over `K` of dimension `k + 1`, a proper dominant morphism of schemes `g_S : S₁ ⟶ S₂` over `K` and
a proper birational `h₁ : S₁ ⟶ M₁` with `h₁ ≫ g₁ ≅ g_S ≫ (h₂ ≫ g₂)` on stacks. -/
@[blueprint "generically_finite_image.chow_fiber_dominant_lift"]
theorem chowFiberDominantLift {K : Type u} [Field K]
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
      j₂ ≫ g₂.left.hom = j₃)
    (S₂ : Scheme.{u})
    (hS₂_over : S₂.Over (Spec (.of K)))
    (hS₂_int : IsIntegral S₂)
    (hS₂_good : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))))
    (h₂ : Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))) ⟶ M₂)
    (h₂Stack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace M₂))
    (hh₂_eq : h₂Stack.left = HodgeAtoms.Stack.ofPresheafHom h₂.left.hom)
    (hh₂_proper : IsProperMorphismDMStacks hS₂_good hM₂ h₂Stack)
    (hh₂_birat : ∃ (U₂ : Scheme.{u}) (i₂ : U₂ ⟶ S₂) (j₂ : yoneda.obj U₂ ⟶ M₂.left.obj),
      Nonempty U₂ ∧ IsOpenImmersion i₂ ∧ DenseRange i₂ ∧
      (@IsOpenImmersion).presheaf j₂ ∧ DenseRange (Points.map j₂) ∧
      yoneda.map i₂ ≫ h₂.left.hom = j₂) :
    ∃ (S₁ : Scheme.{u})
      (hS₁_over : S₁.Over (Spec (.of K)))
      (gS : S₁ ⟶ S₂),
      letI := hS₁_over
      IsIntegral S₁ ∧
      IsNormalScheme S₁ ∧
      IsSeparated (S₁ ↘ Spec (.of K)) ∧
      LocallyOfFiniteType (S₁ ↘ Spec (.of K)) ∧
      QuasiCompact (S₁ ↘ Spec (.of K)) ∧
      gS.IsOver (Spec (.of K)) ∧
      IsProper gS ∧ IsDominant gS ∧
      topologicalKrullDim S₁ = (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) ∧
      let S₁Alg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))
      let S₂Alg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K)))
      let S₁Stack := StackOver.ofAlgSpace S₁Alg
      let S₂Stack := StackOver.ofAlgSpace S₂Alg
      (IsDeligneMumford S₁Stack.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack S₁Stack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S₁Stack) ∧
      ∃ (SW₁ : IntegralClosedSubstack S₁Stack)
        (gSStack : StackOver.Hom S₁Stack S₂Stack)
        (h₁ : S₁Alg ⟶ M₁)
        (h₁Stack : StackOver.Hom S₁Stack (StackOver.ofAlgSpace M₁)),
        SW₁.W.objects.prop = ⊤ ∧
        SW₁.dimension = (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) ∧
        gSStack.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map gS) ∧
        (∀ (hS₁_good : IsDeligneMumford S₁Stack.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack S₁Stack ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack S₁Stack)
          (hS₂_good' : IsDeligneMumford S₂Stack.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack S₂Stack ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack S₂Stack),
          IsProperMorphismDMStacks hS₁_good hS₂_good' gSStack ∧
          IsProperMorphismDMStacks hS₁_good hM₁ h₁Stack) ∧
        h₁Stack.left = HodgeAtoms.Stack.ofPresheafHom h₁.left.hom ∧
        (∃ (U₁ : Scheme.{u}) (i₁ : U₁ ⟶ S₁) (j₁ : yoneda.obj U₁ ⟶ M₁.left.obj),
          Nonempty U₁ ∧ IsOpenImmersion i₁ ∧ DenseRange i₁ ∧
          (@IsOpenImmersion).presheaf j₁ ∧ DenseRange (Points.map j₁) ∧
          yoneda.map i₁ ≫ h₁.left.hom = j₁) ∧
        Nonempty (((show S₁Stack.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor from h₁Stack.left) ≫ g₁Stack.left) ≅
          (show S₁Stack.X.toSchPseudofunctor ⟶ S₂Stack.X.toSchPseudofunctor from gSStack.left) ≫
            ((show S₂Stack.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from h₂Stack.left) ≫
              g₂Stack.left)) := by
  let S₂Alg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
    Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K)))
  have mapComp {A B C : SchemePresheaf.{u}} (f : A ⟶ B) (g : B ⟶ C) :
      HodgeAtoms.Stack.ofPresheafHom (f ≫ g) =
        HodgeAtoms.Stack.ofPresheafHom f ≫
          HodgeAtoms.Stack.ofPresheafHom g := by
    apply strongTrans_eq_of_pt
    intro U x
    rfl
  let b : S₂Alg ⟶ M₃ := h₂ ≫ g₂
  let bStack : StackOver.Hom (StackOver.ofAlgSpace S₂Alg) (StackOver.ofAlgSpace M₃) :=
    show (StackOver.ofAlgSpace S₂Alg).toOver ⟶ (StackOver.ofAlgSpace M₃).toOver from
      h₂Stack ≫ g₂Stack
  have hb_eq : bStack.left = HodgeAtoms.Stack.ofPresheafHom b.left.hom := by
    change h₂Stack.left ≫ g₂Stack.left =
      HodgeAtoms.Stack.ofPresheafHom (h₂.left.hom ≫ g₂.left.hom)
    rw [hh₂_eq, hg₂_eq]
    exact (mapComp h₂.left.hom g₂.left.hom).symm
  have hb_proper : IsProperMorphismDMStacks hS₂_good hM₃ bStack :=
    dmStackProperComposition hS₂_good hM₂ hM₃ h₂Stack g₂Stack hh₂_proper hg₂_proper
  obtain ⟨U₂, i₂, j₂, hU₂, hi₂, hi₂_dense, hj₂, hj₂_dense, h₂comm⟩ := hh₂_birat
  have hh₂_open : ∃ (U : Scheme.{u}) (i : yoneda.obj U ⟶ S₂Alg.left.obj)
      (j : yoneda.obj U ⟶ M₂.left.obj),
      Nonempty U ∧ (@IsOpenImmersion).presheaf i ∧ DenseRange (Points.map i) ∧
      (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧ i ≫ h₂.left.hom = j :=
    ⟨U₂, yoneda.map i₂, j₂, hU₂, MorphismProperty.relative_map hi₂,
      (schemePointsDenseRange_iff i₂).2 hi₂_dense, hj₂, hj₂_dense, h₂comm⟩
  have hb_birat := birationalDenseOpen_comp h₂.left.hom g₂.left.hom hh₂_open hg₂_birat
  obtain ⟨T, hT, W, p, q, pStack, qStack, hW_points, hW_dim, hW_full, hComm,
    hp_eq, hq_eq, hp_proper, hq_proper, hp_birat, hq_dense⟩ :=
    chowFiberMainComponent hM₁ hM₃ hM₃_int W₁
      (ClosedSubstack.pointsMap_surjective_of_objects_top W₁.W hW₁_top) g₁ g₁Stack hg₁_eq
      hg₁_proper hg₁_dense S₂ hS₂_int S₂Alg rfl hS₂_good b bStack hb_eq hb_proper hb_birat
  obtain ⟨S, hS_over, hS_int, hS_normal, hS_sep, hS_ft, hS_qc, hS_dim,
    hS_good, SW, a, aStack, hSW_top, hSW_dim, ha_eq, ha_proper, ha_birat⟩ :=
    chowSchemeCover_single k hk T hT W (hW_full hW₁_top) (hW_dim.trans hW₁_dim)
  let _ := hS_over
  let SAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
    Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))
  let gS : S ⟶ S₂ := AlgSpace.ofScheme.preimage (a ≫ q).left
  have hgS_map : AlgSpace.ofScheme.map gS = (a ≫ q).left :=
    AlgSpace.ofScheme.map_preimage (a ≫ q).left
  have hgS_over : gS.IsOver (Spec (.of K)) := by
    constructor
    apply AlgSpace.ofScheme.map_injective
    rw [Functor.map_comp, hgS_map]
    exact Over.w (a ≫ q)
  let gSStack : StackOver.Hom (StackOver.ofAlgSpace SAlg) (StackOver.ofAlgSpace S₂Alg) :=
    show (StackOver.ofAlgSpace SAlg).toOver ⟶ (StackOver.ofAlgSpace S₂Alg).toOver from
      aStack ≫ qStack
  let h₁ : SAlg ⟶ M₁ := a ≫ p
  let h₁Stack : StackOver.Hom (StackOver.ofAlgSpace SAlg) (StackOver.ofAlgSpace M₁) :=
    show (StackOver.ofAlgSpace SAlg).toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      aStack ≫ pStack
  have hgS_hom : yoneda.map gS = a.left.hom ≫ q.left.hom :=
    congrArg (fun f => f.hom) hgS_map
  have hgS_eq : gSStack.left =
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map gS) := by
    change aStack.left ≫ qStack.left = _
    rw [ha_eq, hq_eq, hgS_hom]
    exact (mapComp a.left.hom q.left.hom).symm
  have hh₁_eq : h₁Stack.left =
      HodgeAtoms.Stack.ofPresheafHom h₁.left.hom := by
    change aStack.left ≫ pStack.left =
      HodgeAtoms.Stack.ofPresheafHom (a.left.hom ≫ p.left.hom)
    rw [ha_eq, hp_eq]
    exact (mapComp a.left.hom p.left.hom).symm
  have hgSStack_proper : IsProperMorphismDMStacks hS_good hS₂_good gSStack :=
    dmStackProperComposition hS_good hT hS₂_good aStack qStack (ha_proper hS_good) hq_proper
  have hgS_proper : IsProper gS :=
    schemeProper_of_stackProper gS hS_good hS₂_good gSStack hgS_eq hgSStack_proper
  obtain ⟨V, i, j, hV, hi, hi_dense, hj, hj_dense, hacomm⟩ := ha_birat
  have hi_points := (schemePointsDenseRange_iff i).2 hi_dense
  have ha_open : ∃ (U : Scheme.{u}) (i : yoneda.obj U ⟶ SAlg.left.obj)
      (j : yoneda.obj U ⟶ T.left.obj),
      Nonempty U ∧ (@IsOpenImmersion).presheaf i ∧ DenseRange (Points.map i) ∧
      (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧ i ≫ a.left.hom = j :=
    ⟨V, yoneda.map i, j, hV, MorphismProperty.relative_map hi, hi_points, hj, hj_dense, hacomm⟩
  have ha_dense : DenseRange (Points.map a.left.hom) := by
    apply hj_dense.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨Points.map (yoneda.map i) x, (pointsMap_comp (yoneda.map i) a.left.hom x).symm.trans
      (congrArg (fun φ => Points.map φ x) hacomm)⟩
  have hgS_dominant : IsDominant gS := by
    constructor
    apply (schemePointsDenseRange_iff gS).1
    have hcomp : Points.map (yoneda.map gS) = Points.map q.left.hom ∘ Points.map a.left.hom :=
      (congrArg Points.map hgS_hom).trans (funext (pointsMap_comp a.left.hom q.left.hom))
    exact hcomp.symm ▸ (hq_dense.comp ha_dense (pointsMap_continuous q.left.hom))
  have hh₁_open := birationalDenseOpen_comp a.left.hom p.left.hom ha_open hp_birat
  obtain ⟨U, iU, jU, hU, hiU, hiU_dense, hjU, hjU_dense, hUcomm⟩ := hh₁_open
  obtain ⟨iU, rfl⟩ := yoneda.map_surjective iU
  refine ⟨S, hS_over, gS, hS_int, hS_normal, hS_sep, hS_ft, hS_qc, hgS_over,
    hgS_proper, hgS_dominant, hS_dim, hS_good, SW, gSStack, h₁, h₁Stack,
    hSW_top, hSW_dim, hgS_eq, ?_, hh₁_eq, ?_, ?_⟩
  · intro hS_good' hS₂_good'
    exact ⟨hgSStack_proper, dmStackProperComposition hS_good' hT hM₁ aStack pStack
      (ha_proper hS_good') hp_proper⟩
  · exact ⟨U, iU, jU, hU, MorphismProperty.of_relative_map hiU,
      (schemePointsDenseRange_iff iU).1 hiU_dense, hjU, hjU_dense, hUcomm⟩
  · have hSquare : h₁ ≫ g₁ = (a ≫ q) ≫ b := by
      simpa only [h₁, Category.assoc] using congrArg (fun m => a ≫ m) hComm
    have hSquareHom : h₁.left.hom ≫ g₁.left.hom =
        yoneda.map gS ≫ b.left.hom := by
      rw [hgS_hom]
      exact congrArg (fun m => m.left.hom) hSquare
    change Nonempty (((show (StackOver.ofAlgSpace SAlg).X.toSchPseudofunctor ⟶
      (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor from h₁Stack.left) ≫ g₁Stack.left) ≅
      ((show (StackOver.ofAlgSpace SAlg).X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace S₂Alg).X.toSchPseudofunctor from gSStack.left) ≫ bStack.left))
    refine ⟨eqToIso ?_⟩
    rw [hh₁_eq, hg₁_eq, hgS_eq, hb_eq]
    exact (mapComp h₁.left.hom g₁.left.hom).symm.trans
      ((congrArg (HodgeAtoms.Stack.ofPresheafHom) hSquareHom).trans
        (mapComp (yoneda.map gS) b.left.hom))

end HodgeAtoms.Stack
