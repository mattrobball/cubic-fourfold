module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.dominant_component_frontier
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.incidence_bound
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_inter_connected_union
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.contracted_component_fibre_special_points
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.Topology.NoetherianSpace.ClosedPoints
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SubcurveFieldExtension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.graph_injective_on_closed_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.image_frontier_of_preconnected_fibres
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.connected_fibres
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.model_iso_of_geometric_fibres
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.reconstruction
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.FpqcCoequalizer
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Valuative uniqueness for stable genus-zero marked maps

For a scheme `Y` over a base scheme `S`, a discrete valuation ring `R` with fraction field `K` and
a morphism `Spec R ⟶ S`, the restriction of stable marked maps over `Spec R` to `Spec K` (the
restriction functor `markedMapPull` of the pseudofunctor of marked maps on `Sch/S` along
`Spec K ⟶ Spec R`) is fully faithful on isomorphisms: isomorphisms extend uniquely from the
generic point.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

noncomputable section

/-- For a set `M` of marks in a topological space, write `B(A) = frontier A ∪ (A ∩ M)`. If `A`
and `E` are closed, meet in at most one point, and each has at least three points in `B`, then
`A ∪ E` has at least three points in `B`. -/
private theorem three_le_encard_frontier_union_marks_union
    {X : Type*} [TopologicalSpace X] (M : Set X) {A E : Set X}
    (hA : IsClosed A) (hE : IsClosed E) (hAE : (A ∩ E).Subsingleton)
    (hBA : 3 ≤ (frontier A ∪ (A ∩ M)).encard) (hBE : 3 ≤ (frontier E ∪ (E ∩ M)).encard) :
    3 ≤ (frontier (A ∪ E) ∪ ((A ∪ E) ∩ M)).encard := by
  classical
  -- Points of `B(A)` outside a closed `E` stay in `B(A ∪ E)`.
  have key : ∀ {A E : Set X}, IsClosed A → IsClosed E →
      (frontier A ∪ (A ∩ M)) \ E ⊆ frontier (A ∪ E) ∪ ((A ∪ E) ∩ M) := by
    intro A E hA hE z hz
    obtain ⟨hz | ⟨hzA, hzM⟩, hzE⟩ := hz
    · left
      have hzA : z ∈ A := hA.frontier_subset hz
      have hzc : z ∈ closure Aᶜ := frontier_subset_closure (by rwa [frontier_compl])
      have h1 : z ∈ closure (Eᶜ ∩ Aᶜ) := hE.isOpen_compl.inter_closure ⟨hzE, hzc⟩
      have h2 : z ∈ closure (A ∪ E)ᶜ := by
        rw [Set.compl_union, Set.inter_comm]
        exact h1
      rw [closure_compl] at h2
      exact ⟨subset_closure (Or.inl hzA), h2⟩
    · right
      exact ⟨Or.inl hzA, hzM⟩
  have hBsub : ∀ {A : Set X}, IsClosed A → frontier A ∪ (A ∩ M) ⊆ A := by
    intro A hA z hz
    rcases hz with hz | hz
    · exact hA.frontier_subset hz
    · exact hz.1
  have hsmall : ∀ {A E : Set X}, IsClosed A → (A ∩ E).Subsingleton →
      ((frontier A ∪ (A ∩ M)) ∩ E).encard ≤ 1 := by
    intro A E hA hAE
    exact Set.encard_le_one_iff_subsingleton.mpr
      (hAE.anti (Set.inter_subset_inter_left _ (hBsub hA)))
  have arith : ∀ a b c d : ℕ∞, 3 ≤ a + c → c ≤ 1 → 3 ≤ b + d → d ≤ 1 → 3 ≤ a + b := by
    intro a b c d h1 h2 h3 h4
    induction a using ENat.recTopCoe with
    | top => simp
    | coe a =>
      induction b using ENat.recTopCoe with
      | top => simp
      | coe b =>
        lift c to ℕ using ne_top_of_le_ne_top ENat.one_ne_top h2
        lift d to ℕ using ne_top_of_le_ne_top ENat.one_ne_top h4
        norm_cast at h1 h2 h3 h4 ⊢
        omega
  have hdisj : Disjoint ((frontier A ∪ (A ∩ M)) \ E) ((frontier E ∪ (E ∩ M)) \ A) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact hz2.2 (hBsub hA hz1.1)
  have hunion : (frontier A ∪ (A ∩ M)) \ E ∪ (frontier E ∪ (E ∩ M)) \ A ⊆
      frontier (A ∪ E) ∪ ((A ∪ E) ∩ M) := by
    refine Set.union_subset (key hA hE) ?_
    have h := key hE hA
    rwa [Set.union_comm E A] at h
  calc (3 : ℕ∞) ≤ ((frontier A ∪ (A ∩ M)) \ E).encard + ((frontier E ∪ (E ∩ M)) \ A).encard := by
        refine arith _ _ (((frontier A ∪ (A ∩ M)) ∩ E).encard)
          (((frontier E ∪ (E ∩ M)) ∩ A).encard) ?_ (hsmall hA hAE) ?_
          (hsmall hE (by rwa [Set.inter_comm] at hAE))
        · rwa [Set.encard_sdiff_add_encard_inter]
        · rwa [Set.encard_sdiff_add_encard_inter]
    _ = ((frontier A ∪ (A ∩ M)) \ E ∪ (frontier E ∪ (E ∩ M)) \ A).encard :=
        (Set.encard_union_eq hdisj).symm
    _ ≤ _ := Set.encard_le_encard hunion

/-- For a set `M` of marks in a topological space, write `B(A) = frontier A ∪ (A ∩ M)`. Let `S`
be a finite family of closed connected sets whose union is connected. If each member has at least
three points in `B`, and meets the connected union of any subfamily of the other members in at
most one point, then the union of `S` has at least three points in `B`. -/
private theorem three_le_encard_frontier_union_marks_sUnion
    {X : Type*} [TopologicalSpace X] (M : Set X) {S : Set (Set X)} (hS : S.Finite)
    (hclosed : ∀ E ∈ S, IsClosed E) (hconn : ∀ E ∈ S, _root_.IsConnected E)
    (hU : _root_.IsConnected (⋃₀ S))
    (hB : ∀ E ∈ S, 3 ≤ (frontier E ∪ (E ∩ M)).encard)
    (hinter : ∀ E ∈ S, ∀ T ⊆ S, E ∉ T → _root_.IsConnected (⋃₀ T) → (E ∩ ⋃₀ T).Subsingleton) :
    3 ≤ (frontier (⋃₀ S) ∪ (⋃₀ S ∩ M)).encard := by
  classical
  let 𝒯 : Set (Set (Set X)) := {T | T ⊆ S ∧ _root_.IsConnected (⋃₀ T) ∧
    3 ≤ (frontier (⋃₀ T) ∪ (⋃₀ T ∩ M)).encard}
  have h𝒯fin : 𝒯.Finite := hS.finite_subsets.subset fun T hT => hT.1
  have hclosedU : ∀ T ⊆ S, IsClosed (⋃₀ T) := fun T hT =>
    (hS.subset hT).isClosed_sUnion fun E hE => hclosed E (hT hE)
  obtain ⟨z₀, hz₀⟩ := hU.nonempty
  obtain ⟨E₀, hE₀S, -⟩ := Set.mem_sUnion.mp hz₀
  have h𝒯ne : 𝒯.Nonempty :=
    ⟨{E₀}, Set.singleton_subset_iff.mpr hE₀S, by rw [Set.sUnion_singleton]; exact hconn E₀ hE₀S,
      by rw [Set.sUnion_singleton]; exact hB E₀ hE₀S⟩
  obtain ⟨T, hTmax⟩ := h𝒯fin.exists_maximal h𝒯ne
  obtain ⟨hTS, hTconn, hTB⟩ := hTmax.prop
  suffices hTeq : T = S by
    rw [← hTeq]
    exact hTB
  by_contra hne
  -- Some member outside `T` meets the union of `T`.
  obtain ⟨E, hES, hET, hEmeet⟩ : ∃ E ∈ S, E ∉ T ∧ (E ∩ ⋃₀ T).Nonempty := by
    by_contra hnone
    push Not at hnone
    obtain ⟨E₁, hE₁S, hE₁T⟩ : ∃ E ∈ S, E ∉ T := by
      by_contra h
      push Not at h
      exact hne (Set.Subset.antisymm hTS h)
    have hsplit : ⋃₀ S ⊆ ⋃₀ T ∪ ⋃₀ (S \ T) := by
      intro z hz
      obtain ⟨E, hES, hzE⟩ := Set.mem_sUnion.mp hz
      by_cases hET : E ∈ T
      · exact Or.inl (Set.mem_sUnion_of_mem hzE hET)
      · exact Or.inr (Set.mem_sUnion_of_mem hzE ⟨hES, hET⟩)
    have hpre := isPreconnected_closed_iff.mp hU.isPreconnected (⋃₀ T) (⋃₀ (S \ T))
      (hclosedU T hTS) (hclosedU (S \ T) Set.sdiff_subset) hsplit
      (by
        obtain ⟨z, hz⟩ := hTconn.nonempty
        exact ⟨z, Set.sUnion_mono hTS hz, hz⟩)
      (by
        obtain ⟨z, hz⟩ := (hconn E₁ hE₁S).nonempty
        exact ⟨z, Set.mem_sUnion_of_mem hz hE₁S, Set.mem_sUnion_of_mem hz ⟨hE₁S, hE₁T⟩⟩)
    obtain ⟨z, -, hzT, hzST⟩ := hpre
    obtain ⟨E, ⟨hES, hET⟩, hzE⟩ := Set.mem_sUnion.mp hzST
    have h := hnone E hES hET
    exact (Set.eq_empty_iff_forall_notMem.mp h) z ⟨hzE, hzT⟩
  have hins : insert E T ∈ 𝒯 := by
    refine ⟨Set.insert_subset hES hTS, ?_, ?_⟩
    · rw [Set.sUnion_insert]
      obtain ⟨z, hzE, hzT⟩ := hEmeet
      exact (hconn E hES).union ⟨z, hzE, hzT⟩ hTconn
    · rw [Set.sUnion_insert, Set.union_comm E (⋃₀ T)]
      refine three_le_encard_frontier_union_marks_union M (hclosedU T hTS) (hclosed E hES) ?_
        hTB (hB E hES)
      rw [Set.inter_comm]
      exact hinter E hES T hTS hET hTconn
  exact hET (hTmax.2 hins (Set.subset_insert E T) (Set.mem_insert E T))

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits in
/-- The total space of a prestable family over a field is reduced. -/
theorem isReduced_of_prestableFamily_field
    (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [PrestableFamily f] :
    AlgebraicGeometry.IsReduced X := by
  have hgeom : AlgebraicGeometry.GeometricallyReduced f :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
      (inferInstance : PrestableFamily f).atWorstNodalOfRelativeDimensionOne
  have : AlgebraicGeometry.IsReduced (pullback f (𝟙 (Spec (.of K)))) :=
    AlgebraicGeometry.pullback_of_geometrically hgeom.geometrically_isReduced K (𝟙 _)
  exact AlgebraicGeometry.isReduced_of_isOpenImmersion (inv (pullback.fst f (𝟙 (Spec (.of K)))))

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits in
/-- On a prestable curve over an algebraically closed field `K`, Noetherian with
`H¹(X, 𝒪_X) = 0`, the interior of every irreducible component lies in the smooth locus. -/
private theorem interior_subset_smoothLocus_of_mem_irreducibleComponents
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [PrestableFamily f] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) :
    interior E ⊆ f.smoothLocus := by
  have : AlgebraicGeometry.IsReduced X := isReduced_of_prestableFamily_field K f
  let i := X.irreducibleComponentι E hE
  let U : X.Opens := ⟨interior E, isOpen_interior⟩
  have hsurj : Surjective (pullback.snd i U.ι) := by
    refine ⟨?_⟩
    rw [← Set.range_eq_univ, Scheme.Pullback.range_snd, Stacks.AlgebraicGeometry.range_irreducibleComponentι]
    ext y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    have hy : U.ι y ∈ (U : Set X) := by
      rw [← Scheme.Opens.range_ι U]
      exact Set.mem_range_self y
    exact interior_subset (show U.ι y ∈ interior E from hy)
  have : IsIso (pullback.snd i U.ι) := isIso_of_isClosedImmersion_of_surjective _
  have hsm : Smooth (i ≫ f) := smooth_irreducibleComponent_of_prestable_genusZero K f hX hE
  have hU : Smooth (U.ι ≫ f) := by
    have h : U.ι = inv (pullback.snd i U.ι) ≫ pullback.fst i U.ι ≫ i := by
      rw [pullback.condition, IsIso.inv_hom_id_assoc]
    rw [h, Category.assoc, Category.assoc]
    infer_instance
  have hle := (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus f U).mp hU
  intro x hx
  exact hle hx

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits in
/-- For a stable genus-zero `n`-marked map and a geometric point `s`, every contracted component
`E` of the fibre over `s` has at least three points in `frontier E ∪ (E ∩ marks)`. -/
private theorem three_le_encard_frontier_union_marks_of_isContractedComponent
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q n) (hF : GenusZero F.curve.toBase) (hstab : F.IsStableMap)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    {E : Set (F.pullback s).curve.total} (hE : (F.pullback s).IsContractedComponent E) :
    3 ≤ (frontier E ∪ (E ∩ ⋃ i, Set.range ((F.pullback s).curve.marking i))).encard := by
  let C := (F.pullback s).curve
  have hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit C.total.ringCatSheaf) 1) := hF K s
  have hmem : E ∈ irreducibleComponents C.total := hE.mem_irreducibleComponents
  have : AlgebraicGeometry.IsNoetherian C.total := Stacks.AlgebraicGeometry.isNoetherian_of_isProper K C.toBase
  have hint := interior_subset_smoothLocus_of_mem_irreducibleComponents K C.toBase hX hmem
  have h3 := contractedComponent_fibre_specialPoint_ncard_ge_three F hF hstab K s hE
  set T := {x : C.total | x ∈ E ∧
    (x ∉ C.toBase.smoothLocus ∨ ∃ i : Fin n, x ∈ Set.range (C.marking i))} with hTdef
  have hsub : T ⊆ frontier E ∪ (E ∩ ⋃ i, Set.range (C.marking i)) := by
    rintro x ⟨hxE, hx | ⟨i, hi⟩⟩
    · exact Or.inl ⟨subset_closure hxE, fun hxi => hx (hint hxi)⟩
    · exact Or.inr ⟨hxE, Set.mem_iUnion.mpr ⟨i, hi⟩⟩
  have hfin : T.Finite := Set.finite_of_ncard_pos (by omega)
  calc (3 : ℕ∞) ≤ T.encard := by
        rw [← hfin.cast_ncard_eq]
        exact_mod_cast h3
    _ ≤ _ := Set.encard_le_encard hsub

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits in
/-- For a stable genus-zero `n`-marked map and a geometric point `s`, every family of contracted
components of the fibre over `s` with connected union has at least three points in
`frontier D ∪ (D ∩ marks)`, `D` the union. -/
private theorem three_le_encard_frontier_union_marks_sUnion_contracted
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q n) (hF : GenusZero F.curve.toBase) (hstab : F.IsStableMap)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    {𝒮 : Set (Set (F.pullback s).curve.total)}
    (h𝒮 : ∀ E ∈ 𝒮, (F.pullback s).IsContractedComponent E) (hconn : _root_.IsConnected (⋃₀ 𝒮)) :
    3 ≤ (frontier (⋃₀ 𝒮) ∪
      (⋃₀ 𝒮 ∩ ⋃ i, Set.range ((F.pullback s).curve.marking i))).encard := by
  let C := (F.pullback s).curve
  have hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit C.total.ringCatSheaf) 1) := hF K s
  have : AlgebraicGeometry.IsNoetherian C.total := Stacks.AlgebraicGeometry.isNoetherian_of_isProper K C.toBase
  have hcomp : ∀ E ∈ 𝒮, E ∈ irreducibleComponents C.total := fun E hE =>
    (h𝒮 E hE).mem_irreducibleComponents
  have hfin : 𝒮.Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset hcomp
  have hdim : topologicalKrullDim C.total ≤ 1 := by
    have h := (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (d := 1) C.toBase).mp
      inferInstance
    exact_mod_cast h
  refine three_le_encard_frontier_union_marks_sUnion _ hfin
    (fun E hE => isClosed_of_mem_irreducibleComponents E (hcomp E hE))
    (fun E hE => (hcomp E hE).1.isConnected) hconn
    (fun E hE => three_le_encard_frontier_union_marks_of_isContractedComponent F hF hstab K s
      (h𝒮 E hE)) ?_
  intro E hE T hT hET hTconn
  exact subsingleton_inter_sUnion_irreducibleComponents_of_isPreconnected C.toBase hdim hX
    (hcomp E hE) (fun D hD => hcomp D (hT hD)) hET hTconn.isPreconnected hTconn.nonempty
    ((hfin.subset hT).isClosed_sUnion fun D hD =>
      isClosed_of_mem_irreducibleComponents D (hcomp D (hT hD)))

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits in
/-- Let `X` be a prestable curve over an algebraically closed field `K`, Noetherian with
`H¹(X, 𝒪_X) = 0`, and `p : Z ⟶ X` proper, surjective, with geometrically connected fibres, `Z`
Noetherian of dimension at most one. For an irreducible component `E` of `X` and a closed point
`x`, the fibre `p ⁻¹' {x}` meets the closure of `p ⁻¹' (E \ {x})` in at most one point. -/
private theorem subsingleton_fibre_inter_closure_preimage_component
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [PrestableFamily f] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {Z : Scheme.{u}} (p : Z ⟶ X) [IsProper p] [Surjective p] [GeometricallyConnected p]
    [AlgebraicGeometry.IsNoetherian Z] (hdimZ : topologicalKrullDim Z ≤ 1)
    {E : Set X} (hE : E ∈ irreducibleComponents X) {x : X} (hx : IsClosed ({x} : Set X)) :
    (p ⁻¹' {x} ∩ closure (p ⁻¹' (E \ {x}))).Subsingleton := by
  classical
  let C := X.irreducibleComponent E hE
  let i : C ⟶ X := X.irreducibleComponentι E hE
  let W : Scheme.{u} := pullback p i
  let a : W ⟶ Z := pullback.fst p i
  let r : W ⟶ C := pullback.snd p i
  have hsq : ∀ w, p (a w) = i (r w) := fun w => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have hiinj : Function.Injective i := i.isClosedEmbedding.injective
  have hrange : Set.range i = E := Stacks.AlgebraicGeometry.range_irreducibleComponentι X E hE
  have harange : Set.range a = p ⁻¹' E := by
    rw [Scheme.Pullback.range_fst, hrange]
  have haemb : Topology.IsClosedEmbedding a := a.isClosedEmbedding
  -- The pullback is Noetherian of dimension at most one.
  have : AlgebraicGeometry.IsNoetherian W := Stacks.AlgebraicGeometry.isNoetherian_of_isClosedImmersion a
  have hdimW : topologicalKrullDim W ≤ 1 := by
    rw [haemb.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact (topologicalKrullDim_subspace_le _ _).trans hdimZ
  -- The component is a smooth integral curve.
  let g : C ⟶ Spec (.of K) := i ≫ f
  have : Smooth g := smooth_irreducibleComponent_of_prestable_genusZero K f hX hE
  have hpure : TauCeti.IsPureDimensional 1 X :=
    ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field (K := K) (d := 1) f).mp
      inferInstance).2
  have hdimE : topologicalKrullDim E = 1 := by
    have h := TauCeti.isPureDimensional_iff.mp hpure E hE
    exact_mod_cast h
  have hdimC : topologicalKrullDim C ≤ 1 := by
    rw [i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq, hrange,
      hdimE]
  have : RelativeDimensionLE 1 g :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field g).mpr (by exact_mod_cast hdimC)
  have : AlgebraicGeometry.IsReduced X := isReduced_of_prestableFamily_field K f
  have : AlgebraicGeometry.IsIntegral C := Hironaka.Resolution.isIntegral_irreducibleComponent_of_isReduced E hE
  -- The two points.
  rintro z₁ ⟨hz₁F, hz₁cl⟩ z₂ ⟨hz₂F, hz₂cl⟩
  have hsub : p ⁻¹' (E \ {x}) ⊆ Set.range a := by
    rw [harange]
    exact Set.preimage_mono Set.sdiff_subset
  have hcl : closure (p ⁻¹' (E \ {x})) = a '' closure (a ⁻¹' (p ⁻¹' (E \ {x}))) := by
    rw [← haemb.closure_image_eq, Set.image_preimage_eq_of_subset hsub]
  rw [hcl] at hz₁cl hz₂cl
  obtain ⟨w₁, hw₁, rfl⟩ := hz₁cl
  obtain ⟨w₂, hw₂, rfl⟩ := hz₂cl
  set c := r w₁ with hcdef
  have hc : i c = x := by
    rw [← hsq]
    exact hz₁F
  have hrw₂ : r w₂ = c := hiinj (by rw [← hsq, hc]; exact hz₂F)
  have hpre : a ⁻¹' (p ⁻¹' (E \ {x})) = (r ⁻¹' {c})ᶜ := by
    ext w
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff]
    rw [hsq w, ← hc]
    constructor
    · rintro ⟨-, hne⟩ heq
      exact hne (by rw [heq])
    · intro hne
      exact ⟨hrange ▸ Set.mem_range_self _, fun h => hne (hiinj h)⟩
  rw [hpre] at hw₁ hw₂
  have hcclosed : IsClosed ({c} : Set C) := by
    have hpt : ({c} : Set C) = i ⁻¹' {x} := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_preimage, ← hc, hiinj.eq_iff]
    rw [hpt]
    exact hx.preimage i.continuous
  have hfr : ∀ w, r w = c → w ∈ closure (r ⁻¹' {c})ᶜ → w ∈ frontier (r ⁻¹' {c}) := by
    intro w hw hwcl
    rw [closure_compl] at hwcl
    exact ⟨subset_closure hw, hwcl⟩
  by_cases hη : IsClosed ({genericPoint C} : Set C)
  · exfalso
    have hall : ∀ y : C, y = genericPoint C := by
      intro y
      have hy : y ∈ closure ({genericPoint C} : Set C) :=
        specializes_iff_mem_closure.mp ((genericPoint_spec C).specializes (Set.mem_univ y))
      rw [hη.closure_eq] at hy
      exact hy
    have hempty : (r ⁻¹' {c})ᶜ = ∅ := by
      ext w
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_not]
      rw [hall (r w), hall c]
    rw [hempty, closure_empty] at hw₁
    exact hw₁
  have heq : w₁ = w₂ :=
    subsingleton_frontier_preimage_singleton (r := r) g hdimW hdimC hη hcclosed
      (hfr w₁ rfl hw₁) (hfr w₂ hrw₂ hw₂)
  rw [heq]

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits in
/-- In the setting of `subsingleton_fibre_inter_closure_preimage_component`, the frontier of the
fibre `p ⁻¹' {x}` over a closed point `x` has at most two points, and at most one when `x` lies
in the smooth locus. -/
private theorem encard_frontier_fibre_le
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [PrestableFamily f] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {Z : Scheme.{u}} (p : Z ⟶ X) [IsProper p] [Surjective p] [GeometricallyConnected p]
    [AlgebraicGeometry.IsNoetherian Z] (hdimZ : topologicalKrullDim Z ≤ 1)
    {x : X} (hx : IsClosed ({x} : Set X)) :
    (frontier (p ⁻¹' {x})).encard ≤ 2 ∧
      (x ∈ f.smoothLocus → (frontier (p ⁻¹' {x})).encard ≤ 1) := by
  classical
  set F : Set Z := p ⁻¹' {x} with hFdef
  have hFcl : IsClosed F := hx.preimage p.continuous
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let ι := {E : Set X // E ∈ irreducibleComponents X ∧ x ∈ E}
  have : Finite ι :=
    (hfin.subset (t := {E | E ∈ irreducibleComponents X ∧ x ∈ E}) fun _ h => h.1).to_subtype
  have : Fintype ι := Fintype.ofFinite ι
  have hFc : Fᶜ = ⋃ E ∈ irreducibleComponents X, p ⁻¹' (E \ {x}) := by
    ext w
    simp only [hFdef, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_sdiff, exists_prop]
    constructor
    · intro hne
      have hw : p w ∈ ⋃₀ irreducibleComponents X := by
        rw [sUnion_irreducibleComponents]
        exact Set.mem_univ _
      obtain ⟨E, hE, hwE⟩ := Set.mem_sUnion.mp hw
      exact ⟨E, hE, hwE, hne⟩
    · rintro ⟨_, _, _, hne⟩
      exact hne
  have hcover : frontier F ⊆ ⋃ E : ι, (F ∩ closure (p ⁻¹' (E.1 \ {x}))) := by
    intro z hz
    have hzF : z ∈ F := hFcl.frontier_subset hz
    have hzcl : z ∈ closure Fᶜ := frontier_subset_closure (by rwa [frontier_compl])
    rw [hFc, hfin.closure_biUnion] at hzcl
    obtain ⟨E, hE, hzE⟩ := Set.mem_iUnion₂.mp hzcl
    have hxE : x ∈ E := by
      have hsub : closure (p ⁻¹' (E \ {x})) ⊆ p ⁻¹' E :=
        closure_minimal (Set.preimage_mono Set.sdiff_subset)
          ((isClosed_of_mem_irreducibleComponents E hE).preimage p.continuous)
      have hpz : p z ∈ E := hsub hzE
      have hpzx : p z = x := hzF
      rwa [hpzx] at hpz
    exact Set.mem_iUnion.mpr ⟨⟨E, hE, hxE⟩, hzF, hzE⟩
  have hbound : (frontier F).encard ≤ Nat.card ι := by
    calc (frontier F).encard ≤ (⋃ E : ι, (F ∩ closure (p ⁻¹' (E.1 \ {x})))).encard :=
          Set.encard_le_encard hcover
      _ ≤ ∑ E : ι, (F ∩ closure (p ⁻¹' (E.1 \ {x}))).encard :=
          Set.encard_iUnion_le_of_fintype _
      _ ≤ ∑ _E : ι, (1 : ℕ∞) := Finset.sum_le_sum fun E _ =>
          Set.encard_le_one_iff_subsingleton.mpr
            (subsingleton_fibre_inter_closure_preimage_component K f hX p hdimZ E.2.1 hx)
      _ = Nat.card ι := by simp [Nat.card_eq_fintype_card]
  let _ : X.Over (Spec (.of K)) := ⟨f⟩
  have : PrestableFamily (X ↘ Spec (.of K)) := ‹PrestableFamily f›
  obtain ⟨h2, h1⟩ := card_irreducibleComponents_through_le K (X := X) (x := x)
  exact ⟨hbound.trans (by exact_mod_cast h2), fun hs => hbound.trans (by exact_mod_cast h1 hs)⟩


/-- A closed preconnected subset with two distinct points of a Noetherian quasi-sober `T₀` space
has positive Krull dimension. -/
private theorem not_topologicalKrullDim_le_zero_of_isPreconnected
    {α : Type*} [TopologicalSpace α] [T0Space α] [TopologicalSpace.NoetherianSpace α]
    [QuasiSober α] {T : Set α} (hT : IsClosed T) (hTc : _root_.IsPreconnected T)
    (hnt : ¬ T.Subsingleton) : ¬ topologicalKrullDim T ≤ 0 := by
  intro h
  apply hnt
  have hmax := Order.krullDim_nonpos_iff_forall_isMax.mp h
  have : T1Space T := by
    rw [t1Space_iff_specializes_imp_eq]
    intro x y hxy
    let Zx : TopologicalSpace.IrreducibleCloseds T :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let Zy : TopologicalSpace.IrreducibleCloseds T :=
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hle : Zy ≤ Zx := by
      change closure {y} ⊆ closure {x}
      exact specializes_iff_closure_subset.mp hxy
    have hge : Zx ≤ Zy := hmax Zy hle
    have hyx : y ⤳ x := specializes_iff_closure_subset.mpr hge
    exact (hxy.antisymm hyx).eq
  have : QuasiSober T := hT.isClosedEmbedding_subtypeVal.quasiSober
  have : Finite T := TopologicalSpace.NoetherianSpace.finite_of_t1Space
  have : DiscreteTopology T := Finite.instDiscreteTopology
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hTc
  have hsub : (Set.univ : Set T).Subsingleton := isPreconnected_univ.subsingleton
  intro x hx z hz
  have := hsub (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ ⟨z, hz⟩)
  exact congrArg Subtype.val this

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits in
/-- Two `n`-marked prestable maps `G` and `G'` over an algebraically closed field `K`, with
`H¹(𝒪) = 0` on the source of `G` and the three-point bound on connected unions of contracted
components of `G'`, joined by a scheme `Z` with jointly monomorphic proper projections `p`, `p'`
with geometrically connected fibres (`Z` Noetherian of dimension at most one), compatible with the
maps to the target and carrying common lifts of the markings: then every fibre of `p` over a
closed point has at most one point. -/
private theorem subsingleton_preimage_of_graph
    (K : Type u) [Field K] [IsAlgClosed K] {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)} {n : ℕ}
    (G G' : PrestableMap qK n)
    (hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit G.curve.total.ringCatSheaf) 1))
    (hB : ∀ 𝒮 : Set (Set G'.curve.total), (∀ E ∈ 𝒮, G'.IsContractedComponent E) →
      _root_.IsConnected (⋃₀ 𝒮) →
      3 ≤ (frontier (⋃₀ 𝒮) ∪ (⋃₀ 𝒮 ∩ ⋃ i, Set.range (G'.curve.marking i))).encard)
    {Z : Scheme.{u}} (p : Z ⟶ G.curve.total) (p' : Z ⟶ G'.curve.total)
    [IsProper p] [GeometricallyConnected p] [IsProper p'] [GeometricallyConnected p']
    [AlgebraicGeometry.IsNoetherian Z] (hdimZ : topologicalKrullDim Z ≤ 1) [JointlyMono₂ p p']
    (hmap : p ≫ G.map = p' ≫ G'.map)
    (τ : Fin n → (Spec (.of K) ⟶ Z)) (hτ : ∀ i, τ i ≫ p = G.curve.marking i)
    (hτ' : ∀ i, τ i ≫ p' = G'.curve.marking i)
    {y : G.curve.total} (hy : IsClosed ({y} : Set G.curve.total)) :
    (p ⁻¹' {y}).Subsingleton := by
  classical
  set F0 : Set Z := p ⁻¹' {y} with hF0
  have : AlgebraicGeometry.IsNoetherian G.curve.total := Stacks.AlgebraicGeometry.isNoetherian_of_isProper K G.curve.toBase
  have : AlgebraicGeometry.IsNoetherian G'.curve.total := Stacks.AlgebraicGeometry.isNoetherian_of_isProper K G'.curve.toBase
  have hrel : p ≫ G.curve.toBase = p' ≫ G'.curve.toBase := by
    rw [← G.w, ← G'.w, reassoc_of% hmap]
  have hinj : Set.InjOn p' F0 :=
    jointlyMono₂_injOn_graph_of_isClosed p p' G.curve.toBase G'.curve.toBase hrel hy
  have hF0closed : IsClosed F0 := hy.preimage p.continuous
  have hF0conn : _root_.IsConnected F0 := p.isConnected_preimage_singleton y
  by_contra hns
  set D : Set G'.curve.total := p' '' F0 with hD
  have hDclosed : IsClosed D := p'.isClosedMap F0 hF0closed
  have hDconn : _root_.IsConnected D := hF0conn.image _ p'.continuous.continuousOn
  have hDnt : ¬ D.Subsingleton := by
    intro hs
    exact hns fun a ha b hb => hinj ha hb (hs ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  have hdim' : topologicalKrullDim G'.curve.total ≤ 1 := by
    have h := (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (d := 1)
      G'.curve.toBase).mp inferInstance
    exact_mod_cast h
  have hDdim : ¬ topologicalKrullDim D ≤ 0 :=
    not_topologicalKrullDim_le_zero_of_isPreconnected hDclosed hDconn.isPreconnected hDnt
  -- `D` is the union of the irreducible components it contains, all contracted.
  let 𝒮 : Set (Set G'.curve.total) := {E | E ∈ irreducibleComponents G'.curve.total ∧ E ⊆ D}
  have hDU : ⋃₀ 𝒮 = D := by
    apply Set.Subset.antisymm
    · rintro x ⟨E, ⟨-, hED⟩, hxE⟩
      exact hED hxE
    · intro x hx
      obtain ⟨E, hE, hED, hxE⟩ := Stacks.AlgebraicGeometry.exists_mem_irreducibleComponents_subset_of_isPreconnected
        hdim' hDclosed hDconn.isPreconnected hDdim hx
      exact ⟨E, ⟨hE, hED⟩, hxE⟩
  have hcontr : ∀ E ∈ 𝒮, G'.IsContractedComponent E := by
    rintro E ⟨hE, hED⟩
    rw [PrestableMap.isContractedComponent_iff]
    refine ⟨hE, ?_⟩
    have himg : G'.map '' D ⊆ {G.map y} := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz' : p z = y := hz
      rw [Set.mem_singleton_iff, ← Scheme.Hom.comp_apply, ← hmap, Scheme.Hom.comp_apply, hz']
    exact (Set.subsingleton_singleton.anti himg).anti (Set.image_mono hED)
  have h3 := hB 𝒮 hcontr (by rw [hDU]; exact hDconn)
  rw [hDU] at h3
  -- Upper bound.
  let extra : Set G'.curve.total :=
    {m | ∃ (i : Fin n) (a : Spec (.of K)), m = p' (τ i a) ∧ τ i a ∈ F0}
  have hmark : ∀ (i : Fin n) (a : Spec (.of K)), G'.curve.marking i a = p' (τ i a) := by
    intro i a
    rw [← hτ' i, Scheme.Hom.comp_apply]
  have hmark0 : ∀ (i : Fin n) (a : Spec (.of K)), G.curve.marking i a = p (τ i a) := by
    intro i a
    rw [← hτ i, Scheme.Hom.comp_apply]
  have hfib : ∀ x, _root_.IsPreconnected (p' ⁻¹' {x}) := fun x =>
    (p'.isConnected_preimage_singleton x).isPreconnected
  have hBsub : frontier D ∪ (D ∩ ⋃ i, Set.range (G'.curve.marking i)) ⊆
      p' '' frontier F0 ∪ extra := by
    rintro m (hm | ⟨hmD, hmM⟩)
    · exact Or.inl (frontier_image_subset_image_frontier p'.isClosedMap p'.surjective hfib
        hF0closed hm)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmM
      obtain ⟨a, rfl⟩ := hi
      by_cases ht : τ i a ∈ F0
      · exact Or.inr ⟨i, a, hmark i a, ht⟩
      · refine Or.inl (image_inter_image_closure_compl_subset_image_frontier hfib ⟨hmD, ?_⟩)
        exact ⟨τ i a, subset_closure ht, (hmark i a).symm⟩
  have hupper : (frontier D ∪ (D ∩ ⋃ i, Set.range (G'.curve.marking i))).encard ≤
      (frontier F0).encard + extra.encard :=
    (Set.encard_le_encard hBsub).trans ((Set.encard_union_le _ _).trans
      (add_le_add (Set.encard_image_le _ _) le_rfl))
  obtain ⟨h2, h1⟩ := encard_frontier_fibre_le K G.curve.toBase hX p hdimZ hy
  by_cases hys : y ∈ G.curve.toBase.smoothLocus
  · have hextra : extra.encard ≤ 1 := by
      refine Set.encard_le_one_iff_subsingleton.mpr ?_
      rintro _ ⟨i, a, rfl, hia⟩ _ ⟨j, b, rfl, hjb⟩
      have hab : a = b := Subsingleton.elim a b
      subst hab
      by_cases hij : i = j
      · subst hij
        rfl
      · exfalso
        have hi : p (τ i a) = y := hia
        have hj : p (τ j a) = y := hjb
        exact G.curve.marking_apply_ne hij a (by rw [hmark0, hmark0, hi, hj])
    have := h3.trans (hupper.trans (add_le_add (h1 hys) hextra))
    exact absurd this (by decide)
  · have hextra : extra = ∅ := by
      ext m
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, a, -, hia⟩
      have hi : p (τ i a) = y := hia
      apply hys
      rw [← hi, ← hmark0]
      exact G.curve.range_marking_subset_smoothLocus i ⟨a, rfl⟩
    rw [hextra, Set.encard_empty, add_zero] at hupper
    have := h3.trans (hupper.trans h2)
    exact absurd this (by decide)

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits in
/-- Let `P`, `P'` be genus-zero `n`-marked prestable maps over `Spec R` to `Y ×_S Spec R`, with
`P'` stable, and `Z` proper over `Spec R` of relative dimension at most one with jointly
monomorphic proper maps `a`, `b` to their source curves with geometrically connected fibres,
lying over `Spec R`, compatible with the maps to the target and carrying common lifts of the
markings. Then after every base change to an algebraically closed field the base change of `a`
has at most one point over each closed point. -/
private theorem baseChange_injOn_closed_fibre_of_graph
    {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ} {R : Type u} [CommRing R]
    {sR : Spec (.of R) ⟶ S}
    (P P' : PrestableMap (pullback.snd sY sR) n)
    (hP : GenusZero P.curve.toBase) (hP' : GenusZero P'.curve.toBase) (hstab' : P'.IsStableMap)
    {Z : Scheme.{u}} (zR : Z ⟶ Spec (.of R)) [IsProper zR] [RelativeDimensionLE 1 zR]
    (a : Z ⟶ P.curve.total) (b : Z ⟶ P'.curve.total)
    [IsProper a] [GeometricallyConnected a] [IsProper b] [GeometricallyConnected b]
    (ha : a ≫ P.curve.toBase = zR) (hb : b ≫ P'.curve.toBase = zR)
    [JointlyMono₂ a b] (hmap : a ≫ P.map = b ≫ P'.map)
    (σ : Fin n → (Spec (.of R) ⟶ Z)) (hσ : ∀ i, σ i ≫ a = P.curve.marking i)
    (hσ' : ∀ i, σ i ≫ b = P'.curve.marking i)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of R))
    (y : ↥(pullback P.curve.toBase s : Scheme.{u}))
    (hy : IsClosed ({y} : Set ↥(pullback P.curve.toBase s : Scheme.{u})))
    (x₁ x₂ : ↥(pullback zR s : Scheme.{u}))
    (h₁ : Stacks.AlgebraicGeometry.baseChangeHom a zR P.curve.toBase s ha x₁ = y)
    (h₂ : Stacks.AlgebraicGeometry.baseChangeHom a zR P.curve.toBase s ha x₂ = y) : x₁ = x₂ := by
  classical
  let p : pullback zR s ⟶ pullback P.curve.toBase s := Stacks.AlgebraicGeometry.baseChangeHom a zR P.curve.toBase s ha
  let p' : pullback zR s ⟶ pullback P'.curve.toBase s := Stacks.AlgebraicGeometry.baseChangeHom b zR P'.curve.toBase s hb
  have hp_fst : p ≫ pullback.fst P.curve.toBase s = pullback.fst zR s ≫ a :=
    pullback.lift_fst _ _ _
  have hp_snd : p ≫ pullback.snd P.curve.toBase s = pullback.snd zR s :=
    pullback.lift_snd _ _ _
  have hp'_fst : p' ≫ pullback.fst P'.curve.toBase s = pullback.fst zR s ≫ b :=
    pullback.lift_fst _ _ _
  have hp'_snd : p' ≫ pullback.snd P'.curve.toBase s = pullback.snd zR s :=
    pullback.lift_snd _ _ _
  have hpb : IsPullback p (pullback.fst zR s) (pullback.fst P.curve.toBase s) a :=
    IsPullback.of_right (by rw [hp_snd, ha]; exact (IsPullback.of_hasPullback zR s).flip)
      hp_fst (IsPullback.of_hasPullback P.curve.toBase s).flip
  have hpb' : IsPullback p' (pullback.fst zR s) (pullback.fst P'.curve.toBase s) b :=
    IsPullback.of_right (by rw [hp'_snd, hb]; exact (IsPullback.of_hasPullback zR s).flip)
      hp'_fst (IsPullback.of_hasPullback P'.curve.toBase s).flip
  have : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) hpb.flip inferInstance
  have : GeometricallyConnected p :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hpb.flip inferInstance
  have : IsProper p' := MorphismProperty.of_isPullback (P := @IsProper) hpb'.flip inferInstance
  have : GeometricallyConnected p' :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hpb'.flip inferInstance
  have : AlgebraicGeometry.IsNoetherian (pullback zR s) := Stacks.AlgebraicGeometry.isNoetherian_of_isProper Ω (pullback.snd zR s)
  have hdimZ : topologicalKrullDim ↥(pullback zR s : Scheme.{u}) ≤ 1 := by
    have h := (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (d := 1)
      (pullback.snd zR s)).mp inferInstance
    exact_mod_cast h
  have : JointlyMono₂ p p' := ⟨fun T f g h1 h2 => by
    apply pullback.hom_ext
    · apply JointlyMono₂.right_cancellation (p₁ := a) (p₂ := b)
      · rw [Category.assoc, Category.assoc, ← hp_fst, reassoc_of% h1]
      · rw [Category.assoc, Category.assoc, ← hp'_fst, reassoc_of% h2]
    · rw [← hp_snd, reassoc_of% h1]⟩
  -- The base-changed maps to the target, typed on the chosen fibre products.
  let μ : pullback P.curve.toBase s ⟶ pullback (pullback.snd sY sR) s := (P.pullback s).map
  let μ' : pullback P'.curve.toBase s ⟶ pullback (pullback.snd sY sR) s := (P'.pullback s).map
  have hμfst : μ ≫ pullback.fst (pullback.snd sY sR) s = pullback.fst P.curve.toBase s ≫ P.map :=
    P.pullback_map_fst s
  have hμ'fst : μ' ≫ pullback.fst (pullback.snd sY sR) s =
      pullback.fst P'.curve.toBase s ≫ P'.map :=
    P'.pullback_map_fst s
  have hμsnd : μ ≫ pullback.snd (pullback.snd sY sR) s = pullback.snd P.curve.toBase s :=
    (P.pullback s).w
  have hμ'snd : μ' ≫ pullback.snd (pullback.snd sY sR) s = pullback.snd P'.curve.toBase s :=
    (P'.pullback s).w
  have hmapK : p ≫ μ = p' ≫ μ' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hμfst, hμ'fst, reassoc_of% hp_fst,
        reassoc_of% hp'_fst, hmap]
    · rw [Category.assoc, Category.assoc, hμsnd, hμ'snd]
      exact hp_snd.trans hp'_snd.symm
  have hσR : ∀ i, σ i ≫ zR = 𝟙 _ := fun i => by
    rw [← ha, reassoc_of% (hσ i), P.curve.marking_comp_toBase]
  let τ : Fin n → (Spec (.of Ω) ⟶ pullback zR s) := fun i =>
    pullback.lift (s ≫ σ i) (𝟙 _) (by rw [Category.assoc, hσR i, Category.comp_id,
      Category.id_comp])
  have hτ0 : ∀ i, τ i ≫ p = pullback.lift (s ≫ P.curve.marking i) (𝟙 _)
      (by rw [Category.assoc, P.curve.marking_comp_toBase, Category.comp_id,
        Category.id_comp]) := by
    intro i
    apply pullback.hom_ext
    · rw [Category.assoc, hp_fst, pullback.lift_fst_assoc, Category.assoc, hσ i,
        pullback.lift_fst]
    · rw [Category.assoc, hp_snd, pullback.lift_snd, pullback.lift_snd]
  have hτ0' : ∀ i, τ i ≫ p' = pullback.lift (s ≫ P'.curve.marking i) (𝟙 _)
      (by rw [Category.assoc, P'.curve.marking_comp_toBase, Category.comp_id,
        Category.id_comp]) := by
    intro i
    apply pullback.hom_ext
    · rw [Category.assoc, hp'_fst, pullback.lift_fst_assoc, Category.assoc, hσ' i,
        pullback.lift_fst]
    · rw [Category.assoc, hp'_snd, pullback.lift_snd, pullback.lift_snd]
  -- Hand the data to the core lemma with the types it states.
  let q : pullback zR s ⟶ (P.pullback s).curve.total := p
  let q' : pullback zR s ⟶ (P'.pullback s).curve.total := p'
  have : IsProper q := ‹IsProper p›
  have : GeometricallyConnected q := ‹GeometricallyConnected p›
  have : IsProper q' := ‹IsProper p'›
  have : GeometricallyConnected q' := ‹GeometricallyConnected p'›
  have : JointlyMono₂ q q' := ‹JointlyMono₂ p p'›
  have hmapq : q ≫ (P.pullback s).map = q' ≫ (P'.pullback s).map := hmapK
  have hτq : ∀ i, τ i ≫ q = (P.pullback s).curve.marking i := hτ0
  have hτq' : ∀ i, τ i ≫ q' = (P'.pullback s).curve.marking i := hτ0'
  exact subsingleton_preimage_of_graph Ω (P.pullback s) (P'.pullback s) (hP Ω s)
    (fun 𝒮 h𝒮 hc => three_le_encard_frontier_union_marks_sUnion_contracted P' hP' hstab' Ω s h𝒮 hc)
    q q' hdimZ hmapq τ hτq hτq' hy h₁ h₂

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits in
/-- **Existence of the extension.** For stable genus-zero marked maps `ξ`, `ξ'` over `Spec R`
and an isomorphism `ι` of their restrictions to `Spec K`, there is an isomorphism `ξ ≅ ξ'` whose
restriction is `ι`. Both projections of the common refinement of the two source curves are
isomorphisms of models (their geometric fibres over closed points are single points, by
`baseChange_injOn_closed_fibre_of_graph`), and the composite of the inverse of the first with the
second is the required curve isomorphism. -/
private theorem stableMap_valuative_existence {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    [AlgebraicGeometry.IsIntegral Y] [Smooth sY] [IsGrothendieckProjective sY]
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (sR : Spec (CommRingCat.of R) ⟶ S)
    (ξ ξ' : ObjectProperty.FullSubcategory
      (fun ξ : MarkedMapObject sY sR n =>
        TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.of.obj))
    (ι : (markedMapPull sY n (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)).obj
            ξ.obj ≅
        (markedMapPull sY n (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)).obj
            ξ'.obj) :
    ∃ φ : ξ ≅ ξ', (markedMapPull sY n
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)).mapIso
          ((ObjectProperty.ι _).mapIso φ) = ι := by
  classical
  have : IsSeparated sY := inferInstance
  let jK : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
  obtain ⟨hsec, hmapY⟩ := valuative_commonRefinement_compat sY n R K sR ξ.obj ξ'.obj ι
  let P := ξ.obj.of.obj
  let P' := ξ'.obj.of.obj
  let M := TauCeti.Model.ofIsPullback (R := R) (K := K) P.curve.toBase
    (IsPullback.of_hasPullback P.curve.toBase jK)
  let N := TauCeti.Model.ofIsPullback (R := R) (K := K) P'.curve.toBase
    (valuative_genericCurve_isPullback sY n R K sR ξ.obj ξ'.obj ι)
  let XK := (markedMapPull sY n
    (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)).obj ξ.obj
  have : M.IsProper := isProper_modelOfIsPullback _ _
  have : N.IsProper := isProper_modelOfIsPullback _ _
  have : IsSeparated M.toBase := inferInstanceAs (IsSeparated P.curve.toBase)
  have : IsSeparated N.toBase := inferInstanceAs (IsSeparated P'.curve.toBase)
  have hgeom : ∀ (Q : PrestableMap (pullback.snd sY sR) n),
      AlgebraicGeometry.GeometricallyReduced Q.curve.toBase := fun Q =>
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
      (inferInstance : PrestableFamily Q.curve.toBase).atWorstNodalOfRelativeDimensionOne
  have hredM : AlgebraicGeometry.IsReduced (M.toBase.fiber (IsLocalRing.closedPoint (CommRingCat.of R))) :=
    @AlgebraicGeometry.instIsReducedFiberOfGeometricallyReduced _ _ M.toBase _ (hgeom P)
  have hredN : AlgebraicGeometry.IsReduced (N.toBase.fiber (IsLocalRing.closedPoint (CommRingCat.of R))) :=
    @AlgebraicGeometry.instIsReducedFiberOfGeometricallyReduced _ _ N.toBase _ (hgeom P')
  let G := M.commonRefinement N
  let Fst : G ⟶ M := TauCeti.Model.commonRefinementFst M N
  let Snd : G ⟶ N := TauCeti.Model.commonRefinementSnd M N
  have hFst : Fst.hom = M.commonRefinementι N ≫ pullback.fst M.toBase N.toBase :=
    TauCeti.Model.commonRefinementFst_hom M N
  have hSnd : Snd.hom = M.commonRefinementι N ≫ pullback.snd M.toBase N.toBase :=
    TauCeti.Model.commonRefinementSnd_hom M N
  have : IsProper G.toBase := (inferInstance : G.IsProper)
  have : IsProper (Fst.hom ≫ M.toBase) := by
    rw [Fst.overBase]
    infer_instance
  have : IsProper (Snd.hom ≫ N.toBase) := by
    rw [Snd.overBase]
    infer_instance
  have hpFst : IsProper Fst.hom := IsProper.of_comp Fst.hom M.toBase
  have hpSnd : IsProper Snd.hom := IsProper.of_comp Snd.hom N.toBase
  have hcFst : GeometricallyConnected Fst.hom :=
    (geometricallyConnected_surjective_of_isReduced_specialFiber Fst).1
  have hcSnd : GeometricallyConnected Snd.hom :=
    (geometricallyConnected_surjective_of_isReduced_specialFiber Snd).1
  have : RelativeDimensionLE 1 G.toBase := inferInstance
  -- The two projections, typed on the source curves.
  let a : G.total ⟶ P.curve.total := Fst.hom
  let b : G.total ⟶ P'.curve.total := Snd.hom
  have : IsProper a := hpFst
  have : IsProper b := hpSnd
  have : GeometricallyConnected a := hcFst
  have : GeometricallyConnected b := hcSnd
  have ha : a ≫ P.curve.toBase = G.toBase := Fst.overBase
  have hb : b ≫ P'.curve.toBase = G.toBase := Snd.overBase
  have hjm : ∀ {T : Scheme.{u}} (f g : T ⟶ G.total), f ≫ a = g ≫ a →
      f ≫ b = g ≫ b → f = g := by
    intro T f g h1 h2
    have h1' : f ≫ Fst.hom = g ≫ Fst.hom := h1
    have h2' : f ≫ Snd.hom = g ≫ Snd.hom := h2
    rw [hFst] at h1'
    rw [hSnd] at h2'
    have h : f ≫ M.commonRefinementι N = g ≫ M.commonRefinementι N :=
      pullback.hom_ext (by simpa only [Category.assoc] using h1')
        (by simpa only [Category.assoc] using h2')
    exact (cancel_mono _).mp h
  have : JointlyMono₂ a b := ⟨fun _ f g h1 h2 => hjm f g h1 h2⟩
  have : JointlyMono₂ b a := ⟨fun _ f g h1 h2 => hjm f g h2 h1⟩
  have hmapV : a ≫ P.map = b ≫ P'.map := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      exact hmapY
    · rw [Category.assoc, Category.assoc, PrestableMap.w, PrestableMap.w, ha, hb]
  let σ : Fin n → (Spec (.of R) ⟶ G.total) := fun i =>
    G.extendSection (XK.of.obj.curve.marking i) (XK.of.obj.curve.marking_comp_toBase i)
  have hσ : ∀ i, σ i ≫ a = P.curve.marking i := fun i => (hsec i).1
  have hσ' : ∀ i, σ i ≫ b = P'.curve.marking i := fun i => (hsec i).2
  have hIsoFst : IsIso Fst := @isIso_model_of_subsingleton_geometric_fibres _ _ _ _ _ _ _ _ _ _
    _ _ Fst hpFst inferInstance hredM
    (fun Ω _ _ s y hy x₁ x₂ h₁ h₂ =>
      baseChange_injOn_closed_fibre_of_graph P P' ξ.obj.of.property ξ'.obj.of.property
        ξ'.property G.toBase a b ha hb hmapV σ hσ hσ' Ω s y hy x₁ x₂ h₁ h₂)
  have hIsoSnd : IsIso Snd := @isIso_model_of_subsingleton_geometric_fibres _ _ _ _ _ _ _ _ _ _
    _ _ Snd hpSnd inferInstance hredN
    (fun Ω _ _ s y hy x₁ x₂ h₁ h₂ =>
      baseChange_injOn_closed_fibre_of_graph P' P ξ'.obj.of.property ξ.obj.of.property
        ξ.property G.toBase b a hb ha hmapV.symm σ hσ' hσ Ω s y hy x₁ x₂ h₁ h₂)
  let eM : M ≅ N := (asIso Fst).symm ≪≫ asIso Snd
  let e : P.curve.total ≅ P'.curve.total :=
    { hom := eM.hom.hom
      inv := eM.inv.hom
      hom_inv_id := (TauCeti.Model.comp_hom eM.hom eM.inv).symm.trans
        ((congrArg TauCeti.Model.Hom.hom eM.hom_inv_id).trans (TauCeti.Model.id_hom M))
      inv_hom_id := (TauCeti.Model.comp_hom eM.inv eM.hom).symm.trans
        ((congrArg TauCeti.Model.Hom.hom eM.inv_hom_id).trans (TauCeti.Model.id_hom N)) }
  have he_over : e.hom ≫ P'.curve.toBase = P.curve.toBase := eM.hom.overBase
  have hgen : M.genericι ≫ eM.hom.hom = N.genericι := TauCeti.Model.genericι_hom eM.hom
  have hgM : M.genericι = pullback.fst P.curve.toBase jK := by
    have h := TauCeti.Model.genericι_ofIsPullback (R := R) (K := K) P.curve.toBase
      (IsPullback.of_hasPullback P.curve.toBase jK)
    exact h.trans (Category.comp_id _)
  have hgN : N.genericι = ι.hom.iso.hom.hom.curve.hom ≫ pullback.fst P'.curve.toBase jK := by
    have h := TauCeti.Model.genericι_ofIsPullback (R := R) (K := K) P'.curve.toBase
      (valuative_genericCurve_isPullback sY n R K sR ξ.obj ξ'.obj ι)
    exact h.trans (Category.comp_id _)
  have hgen' : pullback.fst P.curve.toBase jK ≫ e.hom =
      ι.hom.iso.hom.hom.curve.hom ≫ pullback.fst P'.curve.toBase jK := by
    rw [← hgM, ← hgN]
    exact hgen
  have hc : ι.hom.iso.hom.hom.curve.hom ≫ pullback.snd P'.curve.toBase jK =
      pullback.snd P.curve.toBase jK :=
    ι.hom.iso.hom.hom.curve.hom_comp_toBase
  have he_pull : pullback.map P.curve.toBase jK P'.curve.toBase jK e.hom (𝟙 _) (𝟙 _)
      (by simp [he_over]) (by simp) = ι.hom.iso.hom.hom.curve.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact hgen'
    · rw [pullback.lift_snd, Category.comp_id]
      exact hc.symm
  exact stableMap_valuative_uniqueness_reconstruction sY n R K sR ξ ξ'
    (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl) rfl ι e he_over he_pull

/-- Valuative uniqueness for stable genus-zero `n`-marked maps to `Y` (smooth, integral and
projective over the base `S`): for a discrete valuation ring `R` with fraction field `K` and
`sR : Spec R ⟶ S`, let `res` be the restriction of marked maps along `j : Spec K ⟶ Spec R` (over
`S`) and `StR` the full subcategory of stable marked maps over `Spec R`. Every isomorphism between
the restrictions of two objects of `StR` is the restriction of exactly one isomorphism in `StR`, and
an automorphism of an object of `StR` whose restriction is the identity is the identity. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness"]
theorem stableMap_valuative_uniqueness {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    [AlgebraicGeometry.IsIntegral Y] [Smooth sY] [IsGrothendieckProjective sY]
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (sR : Spec (CommRingCat.of R) ⟶ S) :
    let j : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl
    -- restriction `ξ ↦ ξ|_K` of marked maps along `j`
    let res := markedMapPull sY n j
    -- `St_(Y,n)(Spec R)`: stable marked maps over `Spec R`
    let StR := ObjectProperty.FullSubcategory
      (fun ξ : MarkedMapObject sY sR n => TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.of.obj)
    (∀ (ξ ξ' : StR) (ι : res.obj ξ.obj ≅ res.obj ξ'.obj),
      ∃! φ : ξ ≅ ξ', res.mapIso ((ObjectProperty.ι _).mapIso φ) = ι) ∧
    (∀ (ξ : StR) (φ : ξ ≅ ξ),
      res.mapIso ((ObjectProperty.ι _).mapIso φ) = Iso.refl (res.obj ξ.obj) →
        φ = Iso.refl ξ) := by
  set j0 : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl with hj0
  obtain ⟨hinj, haut⟩ := stableMap_valuative_uniqueness_injective sY n R K sR
  refine ⟨?_, ?_⟩
  · intro ξ ξ' ι
    -- Existence of the extension: isomorphisms of stable maps over `Spec K` extend to
    -- `Spec R` (`stableMap_valuative_existence`).
    obtain ⟨φ, hφ⟩ : ∃ φ : ξ ≅ ξ',
        (markedMapPull sY n j0).mapIso ((ObjectProperty.ι _).mapIso φ) = ι :=
      stableMap_valuative_existence sY n R K sR ξ ξ' ι
    exact ⟨φ, hφ, fun ψ hψ => hinj ξ ξ' ψ φ (hψ.trans hφ.symm)⟩
  · intro ξ φ hφ
    exact haut ξ φ hφ

end

end HodgeAtoms.Stack
