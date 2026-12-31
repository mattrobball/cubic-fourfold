module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.node_branch_values_agree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.component_maps_generic_iso
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack

/-- **Regluing nodal models of the components.** Let `sY : Y ⟶ S` be a separated morphism, `R` a
discrete valuation ring with fraction field `K`, `sR : Spec R ⟶ S`, and `ξ` a genus-zero `n`-marked
prestable map to `Y` over `Spec K`, with source curve `C`. Let `ν i : ℙ¹_K ⟶ C` (`i < m`) be a
split normalization of `C` over `K` (finite, jointly surjective, jointly injective and open
immersions over the smooth locus, every branch point over a node `K`-rational). Call a
`K`-rational point `p` of `ℙ¹_K` special for `i` when `ν i (p)` is a node of `C` or a marking of
`ξ`. Let `N i` be proper at-worst-nodal models of `ℙ¹_K` over `R` with morphisms `g i : N i ⟶ Y`
over `S` extending `ν i` followed by the map of `ξ`, on which the sections extending the special
points of `i` lie in the smooth locus and have pairwise disjoint images. Then there is a genus-zero
`n`-marked prestable map `ζ` to `Y` over `Spec R` whose restriction to `Spec K` is isomorphic to
`ξ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes"]
theorem reglue_componentModels {S Y : Scheme.{u}} (sY : Y ⟶ S) [IsSeparated sY] (n : ℕ)
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (sR : Spec (.of R) ⟶ S)
    (ξ : MarkedMapObject sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) n)
    {m : ℕ} (ν : Fin m → (projectiveLine K ⟶ ξ.of.obj.curve.total))
    (hν : ∀ i, ν i ≫ ξ.of.obj.curve.toBase = projectiveLine K ↘ Spec (.of K))
    (hfin : ∀ i, IsFinite (ν i))
    (hsurj : ∀ x : ξ.of.obj.curve.total, ∃ i y, ν i y = x)
    (hinj : ∀ i i' y y', ν i y = ν i' y' → ν i y ∈ ξ.of.obj.curve.toBase.smoothLocus →
      i = i' ∧ y = y')
    (hopen : ∀ i, IsOpenImmersion ((ν i) ∣_ ξ.of.obj.curve.toBase.smoothLocus))
    (hbranch : ∀ i y, ν i y ∉ ξ.of.obj.curve.toBase.smoothLocus →
      ∃ p : Spec (.of K) ⟶ projectiveLine K,
        p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ ∧ y ∈ Set.range p)
    (N : Fin m → TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K)))
    [∀ i, (N i).IsProper]
    (hnodal : ∀ i, AtWorstNodalOfRelativeDimensionOne (N i).toBase)
    (g : ∀ i, (N i).total ⟶ Y) (hg : ∀ i, g i ≫ sY = (N i).toBase ≫ sR)
    (hgen : ∀ i, (N i).genericι ≫ g i =
      ν i ≫ ξ.of.obj.map ≫ pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
    (hspecial : ∀ i (p p' : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      (¬ Set.range (p ≫ ν i) ⊆ ξ.of.obj.curve.toBase.smoothLocus ∨
        ∃ l, p ≫ ν i = ξ.of.obj.curve.marking l) →
      (¬ Set.range (p' ≫ ν i) ⊆ ξ.of.obj.curve.toBase.smoothLocus ∨
        ∃ l, p' ≫ ν i = ξ.of.obj.curve.marking l) →
      Set.range ((N i).extendSection p hp) ⊆ (N i).toBase.smoothLocus ∧
        (p ≠ p' → Disjoint (Set.range ((N i).extendSection p hp))
          (Set.range ((N i).extendSection p' hp')))) :
    let jj : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl
    ∃ ζ : MarkedMapObject sY sR n,
      Nonempty (((markedMapSlicePseudofunctor sY n).map jj.op.toLoc).toFunctor.obj ζ ≅ ξ) := by
  classical
  let κ := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let C := ξ.of.obj.curve
  obtain ⟨P, ι, e, ιK, hPgenus, hιbase, hιgeneric, hιC, _hιnode, hdetect, hunique, hdesc⟩ :=
    sourceCurvePushout C ξ.of.property ν hν hfin hsurj hinj hopen hbranch N hnodal hspecial
  have hsections : ∀ i j (p p' : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      (hnode : p ≫ ν i = p' ≫ ν j) →
      (hni : ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus) →
      (hnj : ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus) →
      (N i).extendSection p hp ≫ g i = (N j).extendSection p' hp' ≫ g j := by
    intro i j p p' hp hp' hnode hni hnj
    exact reglueNodeBranchValuesAgree sY n sR ξ ν N g hg hgen p p' hp hp' hnode
  let maps : ∀ i, (N i).total ⟶ pullback sY sR := fun i =>
    pullback.lift (g i) (N i).toBase (hg i)
  have hcompatible : ∀ i j (p p' : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      (hnode : p ≫ ν i = p' ≫ ν j) →
      (hni : ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus) →
      (hnj : ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus) →
      (N i).extendSection p hp ≫ maps i =
        (N j).extendSection p' hp' ≫ maps j := by
    intro i j p p' hp hp' hnode hni hnj
    apply pullback.hom_ext
    · simpa [maps, Category.assoc, pullback.lift_fst] using
        hsections i j p p' hp hp' hnode hni hnj
    · simp [maps, Category.assoc]
  obtain ⟨φ, hfactor⟩ := hdesc (pullback sY sR) maps hcompatible
  have hrestr : ∀ i, ι i ≫ (φ ≫ pullback.snd sY sR) = ι i ≫ P.toBase := by
    intro i
    calc
      ι i ≫ (φ ≫ pullback.snd sY sR) = (ι i ≫ φ) ≫ pullback.snd sY sR := by
        simp [Category.assoc]
      _ = maps i ≫ pullback.snd sY sR := by rw [hfactor]
      _ = ι i ≫ P.toBase := by
        simp [maps, hιbase]
  have hφ : φ ≫ pullback.snd sY sR = P.toBase :=
    hunique (Spec (.of R)) (φ ≫ pullback.snd sY sR) P.toBase hrestr
  let F : PrestableMap (pullback.snd sY sR) n := { curve := P, map := φ, w := hφ }
  let ζ : MarkedMapObject sY sR n := ⟨⟨F, hPgenus⟩⟩
  obtain ⟨ε⟩ := componentMapsGenericIso sY sR ξ.of.obj ν N g hg hgen P ι e ιK
    hιgeneric hιC hdetect φ hφ hfactor
  let jj : Over.mk (κ ≫ sR) ⟶ Over.mk sR := Over.homMk κ rfl
  refine ⟨ζ, ?_⟩
  change Nonempty ((markedMapPull sY n jj).obj ζ ≅ ξ)
  exact ⟨Core.isoMk (ObjectProperty.isoMk _ ε)⟩

end HodgeAtoms.Stack
