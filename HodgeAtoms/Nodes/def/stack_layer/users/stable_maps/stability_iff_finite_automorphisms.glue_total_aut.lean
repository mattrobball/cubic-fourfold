module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.AlgebraicGeometry.Normalization
public import StacksFrontier.Topology.Dimension.Equidimensional
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.Geometric
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_normalization_aut»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.component_normalization_iso»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.intersection»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.closed_glue»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.at_worst_nodal_spec_iff
import StacksFrontier.AlgebraicGeometry.GenericFlatness.ImageStratification
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Quot.CurvesStableOpenOfDualizing
import StacksFrontier.AlgebraicGeometry.Quot.StableLocusOpenSchemes
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecialFibreDimension
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalTails.RationalTail
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Gluing a component normalization automorphism to a marked-map automorphism

Step of `def.stack_layer.users.stable_maps.stability_iff_finite_automorphisms` (converse of
clause (1)). For a genus-zero marked map `ξ` over an algebraically closed field and a
contracted irreducible component `E` of its source curve, an automorphism of the normalization
of `E` over `Spec K` fixing every special point is carried to the reduced component, glued with
the identity on the complementary curve, and packaged as an automorphism of `ξ` lying over it
along the normalization map.
-/

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

noncomputable section

universe u

/-- A prestable family over an algebraically closed field has total space of topological
Krull dimension one and equidimensional: its global functions are constant (reduced, connected
and proper), so the Stacks nodal-curve results apply. -/
theorem topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [PrestableFamily p] :
    topologicalKrullDim X = 1 ∧ Stacks.TopologicalSpace.Equidimensional X := by
  have := isReduced_of_prestableFamily_field K p
  let : X.Over (Spec (.of K)) := ⟨p⟩
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton (f := p)
  have : UniversallyClosed (X ↘ Spec (.of K)) := inferInstanceAs (UniversallyClosed p)
  have hglob : Function.Bijective p.appTop :=
    Scheme.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace X K
  have hnod : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne p :=
    (atWorstNodal_spec_iff p).mp
      (inferInstance : PrestableFamily p).atWorstNodalOfRelativeDimensionOne
  obtain ⟨hdim, hnodal⟩ :=
    Stacks.AlgebraicGeometry.topologicalKrullDim_eq_one_and_hasAtWorstNodalSingularities_of_isAtWorstNodal K p hnod hglob
  obtain ⟨-, heq, -⟩ :=
    Stacks.AlgebraicGeometry.CurveFibres.isGorenstein_and_equidimensional_of_hasAtWorstNodalSingularities p hdim hglob
      hnodal
  exact ⟨hdim, heq⟩

/-- The normalization of an irreducible component of a genus-zero prestable curve over an
algebraically closed field is isomorphic over `X` to the component with its reduced induced
structure (the vanishing ideal of the component). -/
theorem exists_normalizationIso_vanishingIdeal_component
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [PrestableFamily p] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) :
    ∃ e : (X.fromSpecResidueField hE.1.genericPoint).normalization ≅
        (Stacks.AlgebraicGeometry.irreducibleComponentIdeal ⟨E, hE⟩).subscheme,
      e.hom ≫ (Stacks.AlgebraicGeometry.irreducibleComponentIdeal ⟨E, hE⟩).subschemeι =
        (X.fromSpecResidueField hE.1.genericPoint).fromNormalization := by
  obtain ⟨e, he⟩ := exists_normalizationIso_irreducibleComponent K p hX hE
  have : Smooth (X.irreducibleComponentι E hE ≫ p) :=
    smooth_irreducibleComponent_of_prestable_genusZero K p hX hE
  have : TauCeti.AlgebraicGeometry.IsRegular (X.irreducibleComponent E hE) :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth (X.irreducibleComponentι E hE ≫ p)
  have : AlgebraicGeometry.IsReduced (X.irreducibleComponentIdeal E hE).subscheme :=
    (inferInstance : AlgebraicGeometry.IsReduced (X.irreducibleComponent E hE))
  have hI : X.irreducibleComponentIdeal E hE = Stacks.AlgebraicGeometry.irreducibleComponentIdeal ⟨E, hE⟩ :=
    Stacks.AlgebraicGeometry.Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _
      (TopologicalSpace.Closeds.ext rfl)
  have hφ := Scheme.IdealSheafData.eqToHom_subschemeι hI
  exact ⟨e ≪≫ eqToIso (congrArg Scheme.IdealSheafData.subscheme hI),
    (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) hφ).trans he)⟩

/-- The reduced component subscheme of an irreducible component is connected and nonempty. -/
theorem connectedSpace_vanishingIdeal_component {X : Scheme.{u}} {E : Set X}
    (hE : E ∈ irreducibleComponents X) :
    ConnectedSpace (Stacks.AlgebraicGeometry.irreducibleComponentIdeal ⟨E, hE⟩).subscheme := by
  have hsupp : (((Stacks.AlgebraicGeometry.irreducibleComponentIdeal ⟨E, hE⟩).support : Set X)) = E := by
    have h := Stacks.GenericFlatness.support_vanishingIdeal
      (⟨E, isClosed_of_mem_irreducibleComponents E hE⟩ : TopologicalSpace.Closeds X)
    exact congrArg (fun Cl : TopologicalSpace.Closeds X => (Cl : Set X)) h
  have : ConnectedSpace (((Stacks.AlgebraicGeometry.irreducibleComponentIdeal ⟨E, hE⟩).support : Set X)) :=
    Subtype.connectedSpace (by rw [hsupp]; exact hE.1.isConnected)
  exact (Stacks.Chow.subschemeHomeoSupport _).symm.surjective.connectedSpace
    (Stacks.Chow.subschemeHomeoSupport _).symm.continuous

/-- **A normalization automorphism fixing the special points glues to a curve automorphism.**
Let `X` be a genus-zero prestable curve over an algebraically closed field `K` with markings
`m`, `g : X ⟶ W` a map, `E` an irreducible component of `X` on which `g` takes at most one
value, and `σ` an automorphism of the normalization `ν : Ẽ ⟶ X` of `E` over `K` fixing every
point over a non-smooth point of `X` or over a marking. Then there is an automorphism `β` of
`X` with `ν ≫ β = σ ≫ ν`, lying over `K`, preserving `g` and every marking: `σ` is carried to
the reduced component, glued with the identity on the complementary curve
(`existsUnique_closedGlueAut`), and the invariances are `closedGlue_comp_eq_of_invariant` and
`marking_comp_eq_of_glue`. -/
theorem exists_totalAut_of_normalizationAut_pointwiseFixing
    {K : Type u} [Field K] [IsAlgClosed K] {X W : Scheme.{u}} [X.Over (Spec (.of K))]
    [PrestableFamily (X ↘ Spec (.of K))] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {n : ℕ} (m : Fin n → (Spec (.of K) ⟶ X)) (hm : ∀ i, m i ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : X ⟶ W) {E : Set X} (hE : E ∈ irreducibleComponents X)
    (hg : (g '' E).Subsingleton)
    (σ : (X.fromSpecResidueField hE.1.genericPoint).normalization ≅
      (X.fromSpecResidueField hE.1.genericPoint).normalization)
    (hσK : σ.hom ≫ ((X.fromSpecResidueField hE.1.genericPoint).fromNormalization ≫
        (X ↘ Spec (.of K))) =
      (X.fromSpecResidueField hE.1.genericPoint).fromNormalization ≫ (X ↘ Spec (.of K)))
    (hσfix : ∀ x ∈ {x : (X.fromSpecResidueField hE.1.genericPoint).normalization |
        (X.fromSpecResidueField hE.1.genericPoint).fromNormalization x ∉
          (X ↘ Spec (.of K)).smoothLocus ∨
        ∃ i : Fin n, (X.fromSpecResidueField hE.1.genericPoint).fromNormalization x ∈
          Set.range (m i)}, σ.hom x = x) :
    ∃ β : Aut X,
      (X.fromSpecResidueField hE.1.genericPoint).fromNormalization ≫ β.asIso.hom =
        σ.hom ≫ (X.fromSpecResidueField hE.1.genericPoint).fromNormalization ∧
      β.asIso.hom ≫ (X ↘ Spec (.of K)) = (X ↘ Spec (.of K)) ∧
      β.asIso.hom ≫ g = g ∧
      ∀ i, m i ≫ β.asIso.hom = m i := by
  classical
  set I := Stacks.AlgebraicGeometry.irreducibleComponentIdeal ⟨E, hE⟩ with hIdef
  obtain ⟨e, he₀⟩ := exists_normalizationIso_vanishingIdeal_component K (X ↘ Spec (.of K)) hX hE
  have he : e.hom ≫ I.subschemeι =
      (X.fromSpecResidueField hE.1.genericPoint).fromNormalization := he₀
  clear he₀
  set ν := (X.fromSpecResidueField hE.1.genericPoint).fromNormalization with hνdef
  have : AlgebraicGeometry.IsReduced X := isReduced_of_prestableFamily_field K (X ↘ Spec (.of K))
  obtain ⟨hdim, heq⟩ :=
    topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily (X ↘ Spec (.of K))
  have hsupp : ((I.support : Set X)) = E := by
    have h := Stacks.GenericFlatness.support_vanishingIdeal
      (⟨E, isClosed_of_mem_irreducibleComponents E hE⟩ : TopologicalSpace.Closeds X)
    exact congrArg (fun Cl : TopologicalSpace.Closeds X => (Cl : Set X)) h
  let α : Aut I.subscheme := .of (e.symm ≪≫ σ ≪≫ e)
  have hαhom : α.asIso.hom = e.inv ≫ σ.hom ≫ e.hom := by
    simp [α, Iso.trans_hom, Iso.symm_hom]
  have hαK : α.asIso.hom ≫ I.subschemeι ≫ (X ↘ Spec (.of K)) =
      I.subschemeι ≫ (X ↘ Spec (.of K)) := by
    rw [hαhom, Category.assoc, Category.assoc, ← Category.assoc e.hom, he, hσK,
      ← Category.assoc, ← he, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hαfix : ∀ y : I.subscheme,
      e.inv y ∈ {x | ν x ∉ (X ↘ Spec (.of K)).smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (m i)} → α.asIso.hom y = y :=
    fun y hy => isoConjugate_apply_eq_of_normalization_mem e σ hσfix hy
  have hν : ∀ y : I.subscheme, ν (e.inv y) = I.subschemeι y := by
    intro y
    have h := congrArg (fun φ : _ ⟶ X => φ (e.inv y)) he
    simp only [Scheme.Hom.comp_apply] at h
    have hee : e.hom (e.inv y) = y := by simp
    rw [← h, hee]
  have hfix : ∀ y : I.subscheme,
      I.subschemeι y ∉ (X ↘ Spec (.of K)).smoothLocus → α.asIso.hom y = y := by
    intro y hy
    apply hαfix y
    left
    rw [Set.mem_ofPred_eq] at *
    rw [hν]
    exact hy
  obtain ⟨β, ⟨hβJ, hβI⟩, -⟩ := existsUnique_closedGlueAut I α
    (inclusion_intersectionWithComplementaryCurve_comp_eq_of_pointwiseFixing_irreducibleComponentIdeal
      hdim heq (inferInstance : PrestableFamily (X ↘ Spec (.of K))).atWorstNodalOfRelativeDimensionOne
      ⟨E, hE⟩ α hαK hfix)
  have hβK : β.asIso.hom ≫ (X ↘ Spec (.of K)) = (X ↘ Spec (.of K)) :=
    closedGlue_comp_eq_of_invariant I hβJ hβI _ hαK
  have hgsub : ((I.subschemeι ≫ g) '' Set.univ).Subsingleton := by
    have himg : ((I.subschemeι ≫ g) '' Set.univ) = g '' E := by
      have hcomp : ((I.subschemeι ≫ g) : I.subscheme → W) = g ∘ I.subschemeι := by
        funext y
        exact Scheme.Hom.comp_apply _ _ y
      rw [hcomp, Set.image_comp, Set.image_univ, I.range_subschemeι, hsupp]
    rw [himg]
    exact hg
  have : ConnectedSpace I.subscheme := connectedSpace_vanishingIdeal_component hE
  have : Nonempty I.subscheme := by
    have hη : hE.1.genericPoint ∈ Set.range I.subschemeι := by
      rw [I.range_subschemeι, hsupp]
      exact (hE.1.isGenericPoint_genericPoint
        (isClosed_of_mem_irreducibleComponents E hE)).mem
    obtain ⟨y, -⟩ := hη
    exact ⟨y⟩
  have hgα : α.asIso.hom ≫ I.subschemeι ≫ g = I.subschemeι ≫ g :=
    hom_comp_subschemeι_comp_eq_of_subsingleton_image (X ↘ Spec (.of K)) I g hgsub α hαK
  refine ⟨β, ?_, hβK, closedGlue_comp_eq_of_invariant I hβJ hβI g hgα,
    marking_comp_eq_of_glue hm I e he α hαfix β hβI hβJ hβK⟩
  rw [← he, Category.assoc, hβI, ← Category.assoc, ← Category.assoc, hαhom]
  simp

/-- The normalization map of an irreducible component of a genus-zero prestable curve over an
algebraically closed field is a monomorphism: it is an isomorphism onto the reduced component
followed by a closed immersion. -/
theorem mono_fromNormalization_of_prestable
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [PrestableFamily p] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) :
    Mono (X.fromSpecResidueField hE.1.genericPoint).fromNormalization := by
  obtain ⟨e, he⟩ := exists_normalizationIso_vanishingIdeal_component K p hX hE
  rw [← he]
  infer_instance

/-- The total space of the source curve of a marked map over a field is Noetherian. -/
theorem isNoetherian_markedMap_curve_total {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] (k : Spec (.of K) ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY k n) :
    AlgebraicGeometry.IsNoetherian ξ.of.obj.curve.total := by
  have : IsLocallyNoetherian ξ.of.obj.curve.total :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian ξ.of.obj.curve.toBase
  have : CompactSpace ξ.of.obj.curve.total := inferInstance
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The normalization map of an irreducible component of the source curve of a genus-zero
marked map over an algebraically closed field is a monomorphism. -/
theorem mono_markedMap_fromNormalization {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) {E : Set ξ.of.obj.curve.total}
    (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total) :
    Mono (ξ.of.obj.curve.total.fromSpecResidueField hE.1.genericPoint).fromNormalization := by
  let : ξ.of.obj.curve.total.Over (Spec (.of K)) := ⟨ξ.of.obj.curve.toBase⟩
  have := isNoetherian_markedMap_curve_total sY k n ξ
  exact mono_fromNormalization_of_prestable K ξ.of.obj.curve.toBase
    (HodgeAtoms.genusZeroCurve_structure_sheaf_h1_vanishing ξ.of.property) hE

/-- **A normalization automorphism fixing the special points lifts to a marked-map
automorphism.** Let `ξ` be a genus-zero marked map over an algebraically closed field `K`,
`E` a contracted irreducible component of its source curve, and `σ` an automorphism of the
normalization `ν` of `E` over `Spec K` fixing every special point (over a non-smooth point of
the curve or over a marking). Then some automorphism `g` of `ξ` has total-space morphism lying
over `σ` along `ν`. The curve automorphism is
`exists_totalAut_of_normalizationAut_pointwiseFixing`; it is an automorphism of `ξ` by
`PointedPrestableFamily.isoMk` and `PrestableMap.isoMk`. -/
theorem exists_markedMapAut_of_normalizationAut_pointwiseFixing
    {S Y : Scheme.{u}} (sY : Y ⟶ S) {K : Type u} [Field K] [IsAlgClosed K]
    (k : Spec (.of K) ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY k n)
    {E : Set ξ.of.obj.curve.total} (hE : ξ.of.obj.IsContractedComponent E)
    (σ : (ξ.of.obj.curve.total.fromSpecResidueField
        hE.mem_irreducibleComponents.1.genericPoint).normalization ≅
      (ξ.of.obj.curve.total.fromSpecResidueField
        hE.mem_irreducibleComponents.1.genericPoint).normalization)
    (hσK : σ.hom ≫ ((ξ.of.obj.curve.total.fromSpecResidueField
        hE.mem_irreducibleComponents.1.genericPoint).fromNormalization ≫
        ξ.of.obj.curve.toBase) =
      (ξ.of.obj.curve.total.fromSpecResidueField
        hE.mem_irreducibleComponents.1.genericPoint).fromNormalization ≫
        ξ.of.obj.curve.toBase)
    (hσfix : ∀ x ∈ {x : (ξ.of.obj.curve.total.fromSpecResidueField
        hE.mem_irreducibleComponents.1.genericPoint).normalization |
        (ξ.of.obj.curve.total.fromSpecResidueField
          hE.mem_irreducibleComponents.1.genericPoint).fromNormalization x ∉
          ξ.of.obj.curve.toBase.smoothLocus ∨
        ∃ i : Fin n, (ξ.of.obj.curve.total.fromSpecResidueField
          hE.mem_irreducibleComponents.1.genericPoint).fromNormalization x ∈
          Set.range (ξ.of.obj.curve.marking i)}, σ.hom x = x) :
    ∃ g : Aut ξ,
      (ξ.of.obj.curve.total.fromSpecResidueField
        hE.mem_irreducibleComponents.1.genericPoint).fromNormalization ≫
          g.asIso.hom.iso.hom.hom.curve.hom =
        σ.hom ≫ (ξ.of.obj.curve.total.fromSpecResidueField
          hE.mem_irreducibleComponents.1.genericPoint).fromNormalization := by
  let : ξ.of.obj.curve.total.Over (Spec (.of K)) := ⟨ξ.of.obj.curve.toBase⟩
  have : PrestableFamily (ξ.of.obj.curve.total ↘ Spec (.of K)) :=
    inferInstanceAs (PrestableFamily ξ.of.obj.curve.toBase)
  have := isNoetherian_markedMap_curve_total sY k n ξ
  obtain ⟨β, hβν, hβK, hβg, hβm⟩ := exists_totalAut_of_normalizationAut_pointwiseFixing
    (HodgeAtoms.genusZeroCurve_structure_sheaf_h1_vanishing ξ.of.property)
    ξ.of.obj.curve.marking (fun i => ξ.of.obj.curve.marking_comp_toBase i) ξ.of.obj.map
    hE.mem_irreducibleComponents hE.subsingleton_image σ hσK hσfix
  refine ⟨Aut.of (Core.isoMk (ObjectProperty.isoMk _
    (PrestableMap.isoMk (PointedPrestableFamily.isoMk β.asIso hβK hβm) ?_))), ?_⟩
  · erw [PointedPrestableFamily.isoMk_hom_hom]
    exact hβg
  · simp only [Core.isoMk_hom_iso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
      PrestableMap.isoMk_hom_curve]
    erw [PointedPrestableFamily.isoMk_hom_hom]
    exact hβν

end

end HodgeAtoms.Stack
