module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.smooth_proper_genus_zero_curve_is_projective_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_genus_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_component_h1_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.genus_zero_node_edges_are_bridges
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.generic_points.geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.generic_points.nodal_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.generic_points.component_open_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_inclusion_open
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.fibre_iso.cohomology_iso
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference
public import Hironaka.AnalyticSpace.KSpace
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum

attribute [local instance] MvPolynomial.gradedAlgebra

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

noncomputable section

/-- For every algebraically closed `ℂ`-field `K` and every nonempty connected proper reduced
pure one-dimensional nodal `K`-scheme `D` whose arithmetic genus is zero, form the actual
normalization `ν : N ⟶ D` of `D` in its scheme of generic points. The normalization genus formula
is `0 = pₐ(D) = Σᵥ dim_K H¹(Nᵥ, O_Nᵥ) + #nodes - #components + 1`; the vanishing of each
component's first structure-sheaf cohomology makes every actual normalized component
isomorphic over `K` to `P¹_K`. The actual multigraph has the irreducible components of `D` as
vertices and its ordinary nodes as edges, attached to the two actual normalization branches.
It is connected and every edge is a bridge, hence it is a tree: there are no self-nodes and no
distinct nodes with the same pair of component endpoints. These are conclusions about the
given curve; no family or graph condition is assumed. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization"]
theorem genus_zero_normalization
    (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (D : Scheme.{0}) [D.Over (Spec (CommRingCat.of K))]
    [IsProper (D ↘ Spec (CommRingCat.of K))]
    [ConnectedSpace D] [Nonempty D] [IsReduced D]
    (hD : TauCeti.IsPureDimensional 1 D)
    (hnodal : ∀ q : D, IsClosed ({q} : Set D) →
      Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk q))
        (D.presheaf.stalk q) ≃ₐ[K] PowerSeries K) ∨
      q ∈ Set.range (fun p : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D (D ↘ Spec (CommRingCat.of K)) => p.1))
    (hpa : arithmeticGenus K D (pure_dimension_one_bound D hD) = 0) :
    let ρ : D ⟶ Spec (CommRingCat.of K) := D ↘ Spec (CommRingCat.of K)
    have hDim : ∀ Z ∈ irreducibleComponents D, topologicalKrullDim Z = 1 :=
      TauCeti.isPureDimensional_iff.mp hD
    let V := irreducibleComponents D
    let g := D.fromGenericPointScheme
    have hgeom := generic_point_normalization_geometry K D ρ hDim
    letI : QuasiCompact g := hgeom.choose
    letI : QuasiSeparated g := hgeom.choose_spec.choose
    let N := g.normalization
    let ν := g.fromNormalization
    letI : IsNoetherian N := hgeom.choose_spec.choose_spec.choose
    let G := dualGraph K D ρ hDim (by
      intro x hx _ A hA
      subst hA
      simpa only [nonempty_algEquiv_completedNodeAlgebra_zero_iff] using
        (nodalPoint_alternatives_iff K D hD x hx).mp (hnodal x hx))
    let Q := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D ρ
    let W := {Z : Set N // Z ∈ irreducibleComponents N}
    letI : Finite W := finite_irreducibleComponents_of_isNoetherian
    letI : Finite Q := by
      have hfin := (finite_normalization_geometry K D ρ hDim (by
        intro x hx _ A hA
        subst hA
        simpa only [nonempty_algEquiv_completedNodeAlgebra_zero_iff] using
          (nodalPoint_alternatives_iff K D hD x hx).mp (hnodal x hx))).1
      have : Finite (Set.range fun q : Q => q.1) := hfin
      exact Finite.of_injective (Set.rangeFactorization fun q : Q => q.1)
        (Set.rangeFactorization_injective.mpr Subtype.val_injective)
    letI : Fintype W := Fintype.ofFinite W
    letI : HasFiniteBiproducts D.Modules := Abelian.hasFiniteBiproducts
    letI : HasBiproduct (fun q : Q => D.skyscraperResidueField q.1) := HasBiproduct.of_hasProduct _
    let source : D.Modules :=
      (Scheme.Modules.pushforward ν).obj (SheafOfModules.unit N.ringCatSheaf)
    let u : SheafOfModules.unit D.ringCatSheaf ⟶ source :=
      SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom
    let Qsh : D.Modules :=
      ⨁ fun q : Q => D.skyscraperResidueField q.1
    (∃ (e : ∀ q : Q, Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1)
      (hbij : ∀ q j, Function.Bijective
        (((D.residueFieldCongr (e q j).property).inv ≫ ν.residueFieldMap (e q j).val).hom)),
      let δ : source ⟶ Qsh :=
        branchDifference ν (fun q => q.1) (fun q j => (e q j).val)
          (fun q j => (e q j).property) hbij
      let QshS : SheafOfModules D.ringCatSheaf := Qsh
      let δS : (source : SheafOfModules D.ringCatSheaf) ⟶ QshS := δ
      ∃ w : u ≫ δS = 0,
        (ShortComplex.mk (C := SheafOfModules D.ringCatSheaf) u δS w).ShortExact) ∧
      (0 =
        (∑ Z : W,
          let C := (N.irreducibleComponentOpen Z.1).toScheme
          let ρC : C ⟶ Spec (CommRingCat.of K) :=
            (N.irreducibleComponentOpen Z.1).ι ≫ ν ≫ ρ
          letI : C.Over (Spec (.of K)) := ⟨ρC⟩
          letI : IsProper (C ↘ Spec (.of K)) :=
            (hgeom.choose_spec.choose_spec.choose_spec.2.2 Z.1 Z.2).2.2.2
          have hdimC : topologicalKrullDim C ≤ 1 := by
            have hZ := hgeom.choose_spec.choose_spec.choose_spec.2.2 Z.1 Z.2
            have : Nonempty C := hZ.2.1.nonempty
            have : SmoothOfRelativeDimension 1 ρC := hZ.2.2.1
            exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
              ρC (n := 1)).le
          letI : Module K
            (Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) :=
              Scheme.Modules.cohomologyBaseModule K C
                (SheafOfModules.unit C.ringCatSheaf) 1
          letI : FiniteDimensional K
            (Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) :=
              (native_structure_cohomology K C hdimC).1 1
          (Module.finrank K (Scheme.Modules.Cohomology
            (SheafOfModules.unit C.ringCatSheaf) 1) : ℤ)) +
          (Nat.card Q : ℤ) - (Nat.card V : ℤ) + 1) ∧
      (∀ (v : V) (Z : Set N), Z ∈ irreducibleComponents N → closure (ν '' Z) = v.1 →
        Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit (N.irreducibleComponentOpen Z).toScheme.ringCatSheaf) 1)) ∧
      (∀ v : V, ∃ Z ∈ irreducibleComponents N,
          closure (ν '' Z) = v.1 ∧
          (N.irreducibleComponentOpen Z : Set N) = Z ∧
          ConnectedSpace (N.irreducibleComponentOpen Z).toScheme ∧
          SmoothOfRelativeDimension 1 ((N.irreducibleComponentOpen Z).ι ≫ ν ≫ ρ) ∧
          IsProper ((N.irreducibleComponentOpen Z).ι ≫ ν ≫ ρ) ∧
          IsIntegral (N.irreducibleComponentOpen Z).toScheme ∧
          ∃ e : (N.irreducibleComponentOpen Z).toScheme ≅
              Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
            e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
              (N.irreducibleComponentOpen Z).ι ≫ ν ≫ ρ) ∧
      incidenceGraphIsTree G := by
  classical
  intro ρ hDim V g hgeom N ν G Q W source u Qsh
  -- The existing lemmas use the generic points indexed by the irreducible components.
  have hnodal' := fun q hq => by
    simpa only [nonempty_algEquiv_completedNodeAlgebra_zero_iff] using
      (nodalPoint_alternatives_iff K D hD q hq).mp (hnodal q hq)
  let g₀ := Sigma.desc fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint
  have hqc₀ : QuasiCompact g₀ := generic_residue_field_coproduct_quasi_compact K D ρ
  have hqs₀ : QuasiSeparated g₀ := generic_residue_field_coproduct_quasi_separated K D ρ
  have hqc : QuasiCompact g := hgeom.choose
  have hqs : QuasiSeparated g := hgeom.choose_spec.choose
  have hN : IsNoetherian N := hgeom.choose_spec.choose_spec.choose
  have hfin : IsFinite ν := hgeom.choose_spec.choose_spec.choose_spec.1
  have hbijOn : Set.BijOn (fun Z : Set N => closure (ν '' Z))
      (irreducibleComponents N) (irreducibleComponents D) :=
    hgeom.choose_spec.choose_spec.choose_spec.2.1
  have hcomp := hgeom.choose_spec.choose_spec.choose_spec.2.2
  let N₀ := g₀.normalization
  let ν₀ : N₀ ⟶ D := g₀.fromNormalization
  have hfin₀ : IsFinite ν₀ := normalization_finite_at_generic_residue_field_coproduct K D ρ
  have hN₀ : IsNoetherian N₀ := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (ν₀ ≫ ρ)
    __ := QuasiCompact.compactSpace_of_compactSpace (ν₀ ≫ ρ) }
  obtain ⟨φ, hφ⟩ : ∃ φ : N₀ ≅ N, φ.hom ≫ ν = ν₀ := by
    obtain ⟨φ, hφ⟩ := exists_fromGenericPointScheme_normalization_iso D
    exact ⟨φ.symm, φ.inv_comp_eq.mpr hφ.symm⟩
  have hφ_apply (x : N₀) : ν (φ.hom x) = ν₀ x := by
    rw [← Scheme.Hom.comp_apply, hφ]
  have hH1 : ∀ (v : V) (Z : Set N), Z ∈ irreducibleComponents N → closure (ν '' Z) = v.1 →
      Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit (N.irreducibleComponentOpen Z).toScheme.ringCatSheaf) 1) := by
    intro v Z hZ hv
    obtain ⟨hZ₀, a, ha⟩ := exists_irreducibleComponentOpen_iso φ hZ
    have himage : ν₀ '' (φ.hom ⁻¹' Z) = ν '' Z := by
      ext d
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨φ.hom x, hx, hφ_apply x⟩
      · rintro ⟨x, hx, rfl⟩
        have hxx : φ.hom (φ.inv x) = x := by
          rw [← Scheme.Hom.comp_apply, φ.inv_hom_id]
          rfl
        exact ⟨φ.inv x, by change φ.hom (φ.inv x) ∈ Z; rwa [hxx], by rw [← hφ_apply, hxx]⟩
    have h₀ : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit
        (N₀.irreducibleComponentOpen (φ.hom ⁻¹' Z)).toScheme.ringCatSheaf) 1) :=
      normalization_component_h1_zero K D hD hnodal' hpa v (φ.hom ⁻¹' Z) hZ₀
        ((congrArg closure himage).trans hv)
    let : (N.irreducibleComponentOpen Z).toScheme.Over (Spec (.of K)) :=
      ⟨(N.irreducibleComponentOpen Z).ι ≫ ν ≫ ρ⟩
    let : (N₀.irreducibleComponentOpen (φ.hom ⁻¹' Z)).toScheme.Over (Spec (.of K)) :=
      ⟨a.hom ≫ (N.irreducibleComponentOpen Z).ι ≫ ν ≫ ρ⟩
    have : a.hom.IsOver (Spec (.of K)) := ⟨rfl⟩
    obtain ⟨l⟩ := nonempty_cohomology_trivial_linearEquiv_of_iso K a 1
    have hunit (X : Scheme.{0}) : Subsingleton (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial X).obj 1) ↔
        Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      ((Scheme.Modules.cohomologyFunctor X 1).mapIso
        (InvertibleSheaf.trivialObjIsoUnit X)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr
    exact (hunit _).mp (l.toEquiv.subsingleton_congr.mp ((hunit _).mpr h₀))
  have hFinQ : Finite Q := by
    have hfin := (finite_normalization_geometry K D ρ hDim (by
      intro x hx _ A hA
      subst hA
      exact hnodal' x hx)).1
    have : Finite (Set.range fun q : Q => q.1) := hfin
    exact Finite.of_injective (Set.rangeFactorization fun q : Q => q.1)
      (Set.rangeFactorization_injective.mpr Subtype.val_injective)
  refine ⟨?_, ?_, hH1, ?_, ?_⟩
  · have : HasFiniteBiproducts D.Modules := Abelian.hasFiniteBiproducts
    let ψ (q : Q) : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g₀ q.1 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1 :=
      (Scheme.homeoOfIso φ).toEquiv.subtypeEquiv fun x => by
        change ν₀ x = q.1 ↔ ν (φ.hom x) = q.1
        rw [hφ_apply]
    let e₀ (q : Q) : Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g₀ q.1 :=
      Classical.choice ((two_branches_and_residue_maps K D ρ q).2.1)
    let e (q : Q) : Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1 := (e₀ q).trans (ψ q)
    obtain ⟨_, hseq⟩ := individual_curve_normalization_exact_sequence K D hD hnodal
    obtain ⟨hbij, w, hw⟩ := hseq e
    exact ⟨e, hbij, w, hw⟩
  · have hopen₀ : ∀ Z ∈ irreducibleComponents N₀,
        (N₀.irreducibleComponentOpen Z : Set N₀) = Z := by
      intro Z hZ
      obtain ⟨hZ', a, ha⟩ := exists_irreducibleComponentOpen_iso φ.symm hZ
      have hr : Set.range (a.hom ≫ (N₀.irreducibleComponentOpen Z).ι) =
          Set.range (N₀.irreducibleComponentOpen Z).ι := by
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          Set.range_eq_univ.mpr a.hom.surjective, Set.image_univ]
      rw [← Scheme.Opens.range_ι, ← hr, ha, Scheme.Hom.comp_base, TopCat.coe_comp,
        Set.range_comp, Scheme.Opens.range_ι, (hcomp _ hZ').1]
      exact Set.image_preimage_eq Z φ.symm.hom.surjective
    have hzero (E : Type) (i₁ : AddCommGroup E) (i₂ : Module K E) (_ : Subsingleton E) :
        (Module.finrank K E : ℤ) = 0 :=
      Int.natCast_eq_zero.mpr Module.finrank_zero_of_subsingleton
    refine (hpa.symm.trans (normalization_genus_formula K D hD hnodal')).trans
      (congrArg (fun t : ℤ => t + (Nat.card Q : ℤ) - (Nat.card V : ℤ) + 1)
        ((Finset.sum_eq_zero ?_).trans (Finset.sum_eq_zero ?_).symm))
    · intro Z _
      have hop : ∀ U : N₀.Opens, (U : Set N₀) = Z.1 → Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit U.toScheme.ringCatSheaf) 1) := by
        intro U hU
        obtain rfl : U = N₀.irreducibleComponentOpen Z.1 :=
          TopologicalSpace.Opens.ext (hU.trans (hopen₀ Z.1 Z.2).symm)
        have hmem : closure (ν₀ '' Z.1) ∈ irreducibleComponents D :=
          (normalization_component_bijection K D ρ).mapsTo Z.2
        exact normalization_component_h1_zero K D hD hnodal' hpa ⟨_, hmem⟩ Z.1 Z.2 rfl
      have : IsOpenImmersion (N₀.irreducibleComponentι Z.1 Z.2) :=
        component_inclusion_open K D ρ Z.1 Z.2
      have hsub := hop (N₀.irreducibleComponentι Z.1 Z.2).opensRange
        ((Scheme.IdealSheafData.range_subschemeι
          (I := N₀.irreducibleComponentIdeal Z.1 Z.2)).trans rfl)
      exact hzero _ _ _ hsub
    · intro Z _
      have hsub := hH1 ⟨closure (ν '' Z.1), hbijOn.mapsTo Z.2⟩ Z.1 Z.2 rfl
      exact hzero _ _ _ hsub
  · intro v
    obtain ⟨Z, hZ, hclosure⟩ := hbijOn.surjOn v.property
    obtain ⟨hcarrier, hint, hsm, hprop⟩ := hcomp Z hZ
    let C := (N.irreducibleComponentOpen Z).toScheme
    let ρC : C ⟶ Spec (CommRingCat.of K) := (N.irreducibleComponentOpen Z).ι ≫ ν ≫ ρ
    have hsmC : SmoothOfRelativeDimension 1 ρC := hsm
    have : Smooth ρC := hsmC.smooth
    have : IsProper ρC := hprop
    have : IsIntegral C := hint
    have : Nonempty C := inferInstance
    have hconn : ConnectedSpace C := inferInstance
    refine ⟨Z, hZ, hclosure, hcarrier, hconn, hsm, hprop, hint, ?_⟩
    rw [Proj.toSpecCoeff_def]
    exact smooth_proper_genus_zero_curve_is_projective_line K C ρC
      (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension ρC (n := 1))
      (hH1 v Z hZ hclosure)
  · have hconn := dualGraphConnected K D ρ inferInstance isConnected_univ hDim (by
      intro x hx _ A hA
      subst hA
      exact hnodal' x hx)
    exact ⟨fun v w _ _ => hconn.2.2.2 v w, genusZeroNodeEdgesAreBridges K D hD hnodal' hpa⟩

end

end HodgeAtoms
