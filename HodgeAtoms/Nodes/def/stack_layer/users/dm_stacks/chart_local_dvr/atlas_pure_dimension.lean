module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.PureDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.Analysis.RCLike.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Étale atlases of an integral closed substack are pure-dimensional
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `X` be a stack over `Spec K` for a field `K`, and `I` an integral closed substack of `X` of
dimension `d`. Every representable étale surjective atlas `h_T ⟶ I` has `T` of pure dimension
`d`: each irreducible component of `T` has Krull dimension `d`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension"]
theorem atlas_isPureDimensional (K : Type u) [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (I : IntegralClosedSubstack X) (d : ℕ) (hd : I.dimension = (d : WithBot ℕ∞))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) I.W.toStack)
    (hte : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t) :
    IsPureDimensional d T := by
  obtain ⟨hDM, _, hFT⟩ := closedSubstack_inherits_stack_properties X I
  let fT : T ⟶ Spec (CommRingCat.of K) :=
    (I.W.toStackOver X).str ((t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
  have hfT : LocallyOfFiniteType fT :=
    chart_locallyOfFiniteType (I.W.toStackOver X) hFT T t hte
  let : T.Over (Spec (CommRingCat.of K)) := ⟨fT⟩
  have : LocallyOfFiniteType (T ↘ Spec (CommRingCat.of K)) := hfT
  let A : SmoothAtlas I.W.toStack.toSchPseudofunctor :=
    { U := T
      map := t
      isSmooth := ⟨hte.1, hte.2.1, fun S s => by
        obtain ⟨R, π, hπ⟩ := hte.2.2 S s
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        exact ⟨R, π, inferInstance⟩⟩
      isSurjective := hts }
  have hopen : @IsOpenMap T (StackPoints I.W.toStack) inferInstance
      (StackPoints.instTopologicalSpace I.W.toStack) (StackPoints.ofScheme t) :=
    (points_atlas_and_space_agreement.2 A).2.1
  have hcomp_open : ∀ Z ∈ irreducibleComponents T,
      ∃ U : Set T, IsOpen U ∧ U.Nonempty ∧
        ∀ x ∈ U, topologicalKrullDimAt T x = topologicalKrullDim Z := by
    intro Z hZ
    let ξ : T := hZ.1.genericPoint
    have hξZ : closure {ξ} = Z :=
      hZ.1.isGenericPoint_genericPoint_closure.trans
        (isClosed_of_mem_irreducibleComponents Z hZ).closure_eq
    obtain ⟨R, g, _, y, φ, _, hy, hR⟩ := (T ↘ Spec (.of K)).exists_isOpenImmersion_finiteType ξ
    let := φ.hom.toAlgebra
    have : Algebra.FiniteType K R := hR
    have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
    let V : Set T := Set.range g
    have hV_open : IsOpen V := g.isOpenEmbedding.isOpen_range
    let S : Set (Set T) := {Z' ∈ irreducibleComponents T | Z' ≠ Z ∧ (Z' ∩ V).Nonempty}
    have hclosure_inter : ∀ Z' ∈ irreducibleComponents T, (Z' ∩ V).Nonempty →
        closure (Z' ∩ V) = Z' := by
      intro Z' hZ' hne
      refine Set.Subset.antisymm
        ((isClosed_of_mem_irreducibleComponents Z' hZ').closure_subset_iff.2 Set.inter_subset_left) ?_
      intro z hz
      rw [mem_closure_iff]
      intro W hW hzW
      obtain ⟨w, hwZ', hwW, hwV⟩ := hZ'.1.isPreirreducible W V hW hV_open ⟨z, hz, hzW⟩ hne
      exact ⟨w, hwW, hwZ', hwV⟩
    have hS_fin : S.Finite := by
      have hfin : (irreducibleComponents (Spec R)).Finite :=
        TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      have hsub : (fun Z' : Set T => g ⁻¹' Z') '' S ⊆ irreducibleComponents (Spec R) := by
        rintro _ ⟨Z', ⟨hZ'comp, _, hne⟩, rfl⟩
        have hpre_ne : (g ⁻¹' Z').Nonempty := by
          obtain ⟨_, hxZ', u, rfl⟩ := hne
          exact ⟨u, hxZ'⟩
        have hpre_preirr : IsPreirreducible (g ⁻¹' Z') := by
          intro U₁ U₂ hU₁ hU₂ ⟨u₁, hu₁Z', hu₁⟩ ⟨u₂, hu₂Z', hu₂⟩
          have h1 : IsOpen (g '' U₁) := g.isOpenEmbedding.isOpenMap U₁ hU₁
          have h2 : IsOpen (g '' U₂) := g.isOpenEmbedding.isOpenMap U₂ hU₂
          obtain ⟨x, hxZ', ⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, hv12⟩⟩ :=
            hZ'comp.1.isPreirreducible (g '' U₁) (g '' U₂) h1 h2
              ⟨g u₁, hu₁Z', u₁, hu₁, rfl⟩ ⟨g u₂, hu₂Z', u₂, hu₂, rfl⟩
          have heq : v₂ = v₁ := g.isOpenEmbedding.injective hv12
          subst heq
          exact ⟨v₂, hxZ', hv₁, hv₂⟩
        refine ⟨⟨hpre_ne, hpre_preirr⟩, fun W hW hsubW => ?_⟩
        have hcl_irr : IsIrreducible (closure (g '' W)) :=
          (hW.image g g.continuous.continuousOn).closure
        have hZ'_sub : Z' ⊆ closure (g '' W) := by
          rw [← hclosure_inter Z' hZ'comp hne]
          refine closure_mono ?_
          rintro _ ⟨hxZ', u, rfl⟩
          exact ⟨u, hsubW hxZ', rfl⟩
        have hcl_eq : closure (g '' W) = Z' :=
          Set.Subset.antisymm (hZ'comp.2 hcl_irr hZ'_sub) hZ'_sub
        intro u huW
        have hgu : g u ∈ closure (g '' W) := subset_closure ⟨u, huW, rfl⟩
        rw [hcl_eq] at hgu
        exact hgu
      have hinj : Set.InjOn (fun Z' : Set T => g ⁻¹' Z') S := by
        intro Z₁ hZ₁ Z₂ hZ₂ heq
        dsimp only at heq
        have hinter : Z₁ ∩ V = Z₂ ∩ V := by
          ext x
          constructor
          · rintro ⟨hx₁, u, rfl⟩
            have hu : u ∈ g ⁻¹' Z₂ := by rw [← heq]; exact hx₁
            exact ⟨hu, u, rfl⟩
          · rintro ⟨hx₂, u, rfl⟩
            have hu : u ∈ g ⁻¹' Z₁ := by rw [heq]; exact hx₂
            exact ⟨hu, u, rfl⟩
        rw [← hclosure_inter Z₁ hZ₁.1 hZ₁.2.2, ← hclosure_inter Z₂ hZ₂.1 hZ₂.2.2, hinter]
      exact (hfin.subset hsub).of_finite_image hinj
    let U : Set T := V \ ⋃₀ S
    have hU_open : IsOpen U :=
      hV_open.sdiff (hS_fin.isClosed_sUnion fun Z' hZ' => isClosed_of_mem_irreducibleComponents Z' hZ'.1)
    have hξU : ξ ∈ U := by
      refine ⟨⟨y, hy⟩, ?_⟩
      rintro ⟨Z', ⟨hZ'comp, hZ'ne, _⟩, hξZ'⟩
      have hsub : Z ⊆ Z' := by
        rw [← hξZ]
        exact (isClosed_of_mem_irreducibleComponents Z' hZ'comp).closure_subset_iff.2
          (Set.singleton_subset_iff.2 hξZ')
      exact hZ'ne (Set.Subset.antisymm (hZ.2 hZ'comp.1 hsub) hsub)
    refine ⟨U, hU_open, ⟨ξ, hξU⟩, fun x hx => ?_⟩
    have hunique : ∀ Z' ∈ irreducibleComponents T, x ∈ Z' → Z' = Z := by
      intro Z' hZ' hxZ'
      by_contra hne
      exact hx.2 ⟨Z', ⟨hZ', hne, ⟨x, hxZ', hx.1⟩⟩, hxZ'⟩
    have hxZ : x ∈ Z := by
      have hcomp := irreducibleComponent_mem_irreducibleComponents x
      have heq := hunique (irreducibleComponent x) hcomp mem_irreducibleComponent
      rw [← heq]
      exact mem_irreducibleComponent
    rw [topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents K x]
    refine le_antisymm (iSup₂_le fun Z' hZ' => iSup_le fun hxZ' => ?_) ?_
    · rw [hunique Z' hZ' hxZ']
    · exact le_iSup₂_of_le Z hZ (le_iSup_of_le hxZ le_rfl)
  have hetale_dim : ∀ (W : Scheme.{u}) (g : W ⟶ T) [Etale g] (w : W),
      topologicalKrullDimAt W w = topologicalKrullDimAt T (g w) := by
    intro W g _ w
    let : W.Over (Spec (CommRingCat.of K)) := ⟨g ≫ fT⟩
    have : LocallyOfFiniteType (W ↘ Spec (CommRingCat.of K)) :=
      inferInstanceAs (LocallyOfFiniteType (g ≫ fT))
    have : g.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
    have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian fT
    have : IsNoetherianRing (T.presheaf.stalk (g w)) := inferInstance
    rw [topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure K w,
      topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure K (g w),
      ← g.ringKrullDim_stalk_eq_of_etale w,
      ← height_eq_topologicalKrullDim_closure_singleton w,
      ← height_eq_topologicalKrullDim_closure_singleton (g w)]
    have hdeg : g.residueDegree w ≠ 0 :=
      (g.residueDegree_ne_zero_iff w).2 (g.finite_residueField w)
    rw [height_apply_eq_height_of_residueDegree_ne_zero K g hdeg]
  have hconst : ∀ Z₁ ∈ irreducibleComponents T, ∀ Z₂ ∈ irreducibleComponents T,
      topologicalKrullDim Z₁ = topologicalKrullDim Z₂ := by
    intro Z₁ hZ₁ Z₂ hZ₂
    obtain ⟨U₁, hU₁_open, hU₁_ne, hU₁_dim⟩ := hcomp_open Z₁ hZ₁
    obtain ⟨U₂, hU₂_open, hU₂_ne, hU₂_dim⟩ := hcomp_open Z₂ hZ₂
    let : TopologicalSpace (StackPoints I.W.toStack) :=
      StackPoints.instTopologicalSpace I.W.toStack
    have : IrreducibleSpace (StackPoints I.W.toStack) := I.irreducible
    have hV₁ : IsOpen (StackPoints.ofScheme t '' U₁) := hopen U₁ hU₁_open
    have hV₂ : IsOpen (StackPoints.ofScheme t '' U₂) := hopen U₂ hU₂_open
    have hmeet : ((StackPoints.ofScheme t '' U₁) ∩ (StackPoints.ofScheme t '' U₂)).Nonempty := by
      have h := I.irreducible.isPreirreducible_univ
        (StackPoints.ofScheme t '' U₁) (StackPoints.ofScheme t '' U₂) hV₁ hV₂
        (by rw [Set.univ_inter]; exact hU₁_ne.image (StackPoints.ofScheme t))
        (by rw [Set.univ_inter]; exact hU₂_ne.image (StackPoints.ofScheme t))
      rwa [Set.univ_inter] at h
    obtain ⟨_, ⟨x₁, hx₁, hpt₁⟩, ⟨x₂, hx₂, hpt₂⟩⟩ := hmeet
    have hxy : StackPoints.ofScheme t x₁ = StackPoints.ofScheme t x₂ := hpt₁.trans hpt₂.symm
    obtain ⟨W, a, b, w, _, ha, hb, haw, hbw, _, _⟩ :=
      pointedEtaleChartRefinement t t hte hte x₁ x₂ hxy
    rw [← hU₁_dim x₁ hx₁, ← haw, ← hetale_dim W a w, hetale_dim W b w, hbw, hU₂_dim x₂ hx₂]
  have hdimT : topologicalKrullDim T = (d : WithBot ℕ∞) :=
    (I.dimension_eq_atlas T t hte hts).trans hd
  rw [isPureDimensional_iff]
  intro Z hZ
  have hsup : topologicalKrullDim T = ⨆ C : irreducibleComponents T, topologicalKrullDim C.val :=
    topologicalKrullDim_eq_iSup_irreducibleComponents T
  rw [← hdimT, hsup]
  refine le_antisymm (le_iSup (fun C : irreducibleComponents T => topologicalKrullDim C.val) ⟨Z, hZ⟩) ?_
  exact iSup_le fun C => (hconst C.val C.2 Z hZ).le

end HodgeAtoms.Stack.IntegralSubstack
