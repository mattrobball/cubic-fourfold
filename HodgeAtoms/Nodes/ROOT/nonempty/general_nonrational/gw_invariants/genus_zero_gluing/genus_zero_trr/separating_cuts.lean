module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_effective
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)

/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- **The separating nodes are the cuts.** In a smoothing family with its stack of separating nodes,
the refined intersection of the virtual class with these nodes has the same image as the sum, over all
splittings of the class and of the additional marks, of the classes of the stable maps cut at one
node. -/
theorem TrrSeparatingAmbient.push_eq_sum_cuts {Y : SmoothProjectiveComplexVariety}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} {s : ℕ}
    (hβ : β ∈ projectiveEffectiveCurveHomology Y.over)
    (D : Finset (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)))
    (hD : ∀ δ, δ ∈ D ↔ δ ∈ projectiveEffectiveCurveHomology Y.over ∧
      β - δ ∈ projectiveEffectiveCurveHomology Y.over)
    {e : ∀ I : Finset (Fin s),
      OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3)}
    (el : ∀ (I : Finset (Fin s)) (t : Fin (I.card + 1)),
      e I (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
        (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) :
          Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ (I : Finset (Fin s)) (t : Fin (Iᶜ.card + 2)),
      e I (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
        (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
          Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    {hM : IsSeparatedDMFiniteType (stableMapDMRealization Y (s + 3) β)}
    (A : TrrSeparatingAmbient Y β s e hM)
    (C : ∀ δ I, OneNodeCut Y δ (β - δ) β (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I))
    (c : ∀ δ I, rationalChowGroup (StackOver.twoFibreProduct (C δ I).test (C δ I).ι).X
      (OneNodeCut.dim Y δ (β - δ) (I.card + 2) (Iᶜ.card + 3)))
    (hc : ∀ δ I, (C δ I).glue.IsNodeClass (c δ I)) (m : ℤ)
    (hm : m + 1 + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = m) :
    let j := cmp(A.σ,A.ambient.inc;A.S,A.ambient.total)
    let Z := StackOver.twoFibreProduct A.ambient.toTotal j
    let hZ : IsSeparatedDMFiniteType Z :=
      twoFibreProduct_dmFiniteType A.sepDM A.ambient.totalDM A.curveDM j A.ambient.toTotal
    ∀ hq : IsProperMorphismDMStacks hZ hM
        cmp((StackOver.twoFibreProductFst A.ambient.toTotal j),A.π;Z,(stableMapDMRealization Y (s + 3) β)),
      rationalChowReindex hm (chowProperPushforward ℂ _ hZ hM _ hq
        (refinedGysin A.sepDM A.ambient.totalDM A.curveDM j A.ambient.toTotal 2 A.regular _
          (rationalChowFlatPullback A.curveDM hM A.π A.flat 1 A.one (m + 1)
            (virtualFundamentalClass Y (s + 3) β (m + 1))))) =
      (∑ δ ∈ D, ∑ I ∈ (Finset.univ : Finset (Finset (Fin s))).filter
        (fun I => δ ≠ 0 ∨ 3 ≤ I.card + 2), (C δ I).push (c δ I)) m := by
  intro j Z hZ hq
  classical
  let E := D.sigma fun δ => (Finset.univ : Finset (Finset (Fin s))).filter
    fun I => δ ≠ 0 ∨ 3 ≤ I.card + 2
  have hE : ∀ x, x ∈ E ↔ x.1 ∈ D ∧ (x.1 ≠ 0 ∨ 3 ≤ x.2.card + 2) := fun x => by
    rw [Finset.mem_sigma, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  have sum : ∀ f : (δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) →
      Finset (Fin s) → rationalChowGroup (stableMapDMRealization Y (s + 3) β).X m,
      ∑ x : E, f x.1.1 x.1.2 = ∑ δ ∈ D, ∑ I ∈ (Finset.univ : Finset (Finset (Fin s))).filter
        (fun I => δ ≠ 0 ∨ 3 ≤ I.card + 2), f δ I := fun f =>
    (Finset.sum_coe_sort E fun x => f x.1 x.2).trans (Finset.sum_sigma _ _ _)
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply]
  rw [← sum fun δ I => (C δ I).push (c δ I) m]
  have dim : ∀ x : E, OneNodeCut.dim Y x.1.1 (β - x.1.1) (x.1.2.card + 2) (x.1.2ᶜ.card + 3) + 1 =
      descendantCycleDim Y (s + 3) (fun _ => 0) β := fun x => by
    refine OneNodeCut.dim_add_one Y β x.1.1 ?_
    have := Finset.card_add_card_compl x.1.2
    rw [Fintype.card_fin] at this
    omega
  by_cases hdim : m + 1 = descendantCycleDim Y (s + 3) (fun _ => 0) β
  · let f := StackOver.twoFibreProductFst A.ambient.toTotal j
    have hf := isClosedImmersion_fibrewise_fullyFaithful f.left
      (isClosedImmersion_twoFibreProductFst j A.ambient.toTotal
        ((isStackRegularClosedImmersionOfCodimension_iff 2 _).1 A.regular).1)
    have key (x : E) := A.exists_cut_map_of_degree (hc x.1.1 x.1.2) (m + 1) (by have := dim x; omega)
    choose hQ u node fu zu hd hcu using key
    have closed (x : E) : HodgeAtoms.Stack.IsClosedImmersion (u x).left :=
      A.isClosedImmersion_of_isNode (C x.1.1 x.1.2) (add_sub_cancel _ _) (by omega) (by omega) hZ f
        (fun T => (hf T).1) (u x) (node x)
    have part := exists_part_of_geometric_points _ u closed fu zu
      (fun K _ _ z => by
        obtain ⟨δ, I, h₁, h₂, h⟩ := A.exists_cut_point hf K z
        obtain ⟨e₁, s₁⟩ := effective_and_stable_of_points Y h₁
        let x : E := ⟨⟨δ, I⟩, (hE _).2 ⟨(hD δ).2 ⟨e₁, (effective_and_stable_of_points Y h₂).1⟩, s₁⟩⟩
        exact ⟨x, h (C δ I) (u x) (node x)⟩)
      (fun K _ _ x x' q q' i => by
        obtain ⟨hI, hδ⟩ := (node x).split_eq el er (node x') K q q' (i.map fun i => at(f.left,(Spec (.of K))).mapIso i)
        exact Subtype.ext (Sigma.ext hδ (heq_of_eq hI)))
    exact push_eq_sum_of_partition hZ hM _ hQ u (fun x => isProperMorphismDMStacks_of_isClosedImmersion (hQ x) hZ (u x) (closed x)) fu zu part _ hq
      (fun x => (C x.1.1 x.1.2).p) (fun x => (C x.1.1 x.1.2).proper) (fun x => A.nonempty_iso_push (node x)) hm _ _
      (fun x => c x.1.1 x.1.2) hd hcu
  · have hv : (virtualFundamentalClass Y (s + 3) β).classes (m + 1) = 0 :=
      virtualFundamentalClass_eq_zero_of_ne Y (s + 3) β (m + 1) hdim
    rw [hv, map_zero, map_zero, map_zero, map_zero]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    exact Pi.single_eq_of_ne (fun h => hdim ((congrArg (· + 1) h).trans (dim x))) _

end HodgeAtoms
