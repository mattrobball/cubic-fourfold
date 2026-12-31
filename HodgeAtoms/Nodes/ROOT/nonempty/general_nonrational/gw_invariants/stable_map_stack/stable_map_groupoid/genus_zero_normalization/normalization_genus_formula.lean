module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.base_ring_to_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.branch_difference_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_genus_formula.component_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_genus_formula.skyscraper_euler
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps
public import Hironaka.AnalyticSpace.KSpace
import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
public import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules
open Module (finrank)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

noncomputable section

/-- For every algebraically closed field K with a specified algebra structure over C and every
nonempty connected proper reduced nodal K-scheme D of pure dimension one, let `ν : D̃ ⟶ D` be
the actual normalization constructed from the coproduct of residue-field spectra of the generic
points of the irreducible components of D. Use the canonical normalized irreducible-component
subschemes, which `finite_normalization_geometry` proves are open and closed, and the canonical
component correspondence sending each component of D̃ to the closure of its image under `ν`.
If Q is the actual ordinary-node locus `«def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D ρ`, then the arithmetic genus is the sum
of the K-dimensions of the native first structure-sheaf cohomology of these components, plus the
number of nodes, minus the number of irreducible components of D, plus one. The dimensions and
cardinalities are finite by `native_structure_cohomology` and `finite_normalization_geometry`.
This includes the empty node-locus case and assumes no genus-zero, rationality, or tree condition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_genus_formula"]
theorem normalization_genus_formula
    (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (D : Scheme.{0}) [D.Over (Spec (CommRingCat.of K))]
    [IsProper (D ↘ Spec (CommRingCat.of K))]
    [ConnectedSpace D] [Nonempty D] [IsReduced D]
    (hD : TauCeti.IsPureDimensional 1 D)
    (hnodal : ∀ q : D, IsClosed ({q} : Set D) →
      let R := D.presheaf.stalk q
      letI : ((D ↘ Spec (CommRingCat.of K)) q).asIdeal.IsPrime :=
        ((D ↘ Spec (CommRingCat.of K)) q).isPrime
      letI : Algebra K R :=
        RingHom.toAlgebra (((D ↘ Spec (CommRingCat.of K)).stalkMap q).hom.comp
          ((Spec.stalkIso (CommRingCat.of K)
              ((D ↘ Spec (CommRingCat.of K)) q)).inv.hom.comp
            (algebraMap K (Localization.AtPrime
              ((D ↘ Spec (CommRingCat.of K)) q).asIdeal))))
      let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
      Nonempty (AlgEquiv K C (PowerSeries K)) ∨
        Nonempty
          (AlgEquiv K C
            (MvPowerSeries (Fin 2) K ⧸
              Ideal.span
                ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
                  MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
                  Set (MvPowerSeries (Fin 2) K))))) :
    let ρ : D ⟶ Spec (CommRingCat.of K) := D ↘ Spec (CommRingCat.of K)
    let hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1 := by
        intro Z hZ
        change topologicalKrullDim Z = 1
        exact (TauCeti.isPureDimensional_iff.mp hD) Z hZ
    let hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
        ∀ [_hPrime : (ρ x).asIdeal.IsPrime]
          [A : Algebra K (D.presheaf.stalk x)],
        A = RingHom.toAlgebra ((ρ.stalkMap x).hom.comp
          ((Spec.stalkIso (CommRingCat.of K) (ρ x)).inv.hom.comp
            (algebraMap K (Localization.AtPrime (ρ x).asIdeal)))) →
        (Nonempty (AlgEquiv K
            (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
              (D.presheaf.stalk x)) (PowerSeries K)) ∨
          Nonempty (AlgEquiv K
            (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
              (D.presheaf.stalk x))
            (MvPowerSeries (Fin 2) K ⧸ Ideal.span
              ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
                MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
                Set (MvPowerSeries (Fin 2) K))))) := by
      intro x hx _ A hA
      subst hA
      exact hnodal x hx
    let hgeom := finite_normalization_geometry K D ρ hDim hCompleted
    let hdim := pure_dimension_one_bound D hD
    letI : D.Over (Spec (.of K)) := ⟨ρ⟩
    letI : IsProper (D ↘ Spec (.of K)) := by
      change IsProper ρ
      infer_instance
    let V := irreducibleComponents D
    let Q := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D ρ
    letI : IsLocallyNoetherian (Scheme.Spec.obj (op (CommRingCat.of K))) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))
    letI : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
    letI : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
    letI : IsNoetherian D := by exact {}
    letI : Finite V := finite_irreducibleComponents_of_isNoetherian
    let X := ∐ fun Z : V =>
      Scheme.Spec.obj (op (D.residueField Z.property.1.genericPoint))
    let g : X ⟶ D := Sigma.desc (fun Z : V =>
      D.fromSpecResidueField Z.property.1.genericPoint)
    letI : ∀ Z : V, Finite
      (Scheme.Spec.obj (op (D.residueField Z.property.1.genericPoint))) := by
        intro Z
        change Finite (PrimeSpectrum (D.residueField Z.property.1.genericPoint))
        infer_instance
    letI : Finite X := (sigmaMk _).finite_iff.mp inferInstance
    letI : QuasiCompact g := by
      rcases hgeom.2.2.2 with ⟨hqc, _hqs, _⟩
      exact hqc
    letI : QuasiSeparated g := by
      rcases hgeom.2.2.2 with ⟨_hqc, hqs, _⟩
      exact hqs
    let Dtilde := Scheme.Hom.normalization g
    let ν := Scheme.Hom.fromNormalization g
    letI : IsNoetherian Dtilde := by
      rcases hgeom.2.2.2 with ⟨_hqc, _hqs, hNtilde, _⟩
      exact hNtilde
    let W := {Z : Set Dtilde // Z ∈ irreducibleComponents Dtilde}
    letI : Finite W := finite_irreducibleComponents_of_isNoetherian
    letI : Finite Q := by
      let nodeMap : Q → D := fun q => q.1
      let inject : Q → Set.range nodeMap := fun q => ⟨nodeMap q, ⟨q, rfl⟩⟩
      exact @Finite.of_injective Q (Set.range nodeMap) hgeom.1 inject (by
        intro q q' h
        apply Subtype.ext
        exact congrArg (fun r : Set.range nodeMap => (r : D)) h)
    letI : Fintype W := Fintype.ofFinite W
    letI : Fintype V := Fintype.ofFinite V
    letI : Fintype Q := Fintype.ofFinite Q
    arithmeticGenus K D hdim =
      (∑ Z : W,
        let componentInclusion := Dtilde.irreducibleComponentι Z.1 Z.2
        letI : IsOpenImmersion componentInclusion := by
          rcases hgeom.2.2.2 with
            ⟨_, _, _, _, _, _, _, hopen, _, _, _⟩
          exact hopen Z.1 Z.2
        let componentOpen := componentInclusion.opensRange
        let C := componentOpen.toScheme
        let ρC := componentOpen.ι ≫ ν ≫ ρ
        let componentIso := componentInclusion.isoOpensRange
        letI : C.Over (Spec (.of K)) := ⟨ρC⟩
        letI : SmoothOfRelativeDimension 1 ρC := by
          rcases hgeom.2.2.2 with
            ⟨_, _, _, _, _, _, _, _, hsmooth, _, _⟩
          have hsmooth' :
              SmoothOfRelativeDimension 1 (componentIso.hom ≫ ρC) := by
            change SmoothOfRelativeDimension 1
              (componentInclusion.isoOpensRange.hom ≫
                componentInclusion.opensRange.ι ≫ ν ≫ ρ)
            rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
            exact hsmooth Z.1 Z.2
          have hcancel :
              SmoothOfRelativeDimension (0 + 1)
                (componentIso.inv ≫ (componentIso.hom ≫ ρC)) := inferInstance
          simpa only [Iso.inv_hom_id_assoc] using hcancel
        letI : IsProper (C ↘ Spec (.of K)) := by
          change IsProper ρC
          rcases hgeom.2.2.2 with
            ⟨_, _, _, _, _, _, _, _, _, hproper, _⟩
          have hproper' : IsProper (componentIso.hom ≫ ρC) := by
            change IsProper
              (componentInclusion.isoOpensRange.hom ≫
                componentInclusion.opensRange.ι ≫ ν ≫ ρ)
            rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
            exact (hproper Z.1 Z.2).1
          exact (MorphismProperty.cancel_left_of_respectsIso
            (P := @IsProper) componentIso.hom ρC).mp hproper'
        let hdimC : topologicalKrullDim C ≤ 1 := by
          have hCIntegral : IsIntegral C := by
            rcases hgeom.2.2.2 with
              ⟨_, _, _, _, _, _, _, _, _, hproper, _⟩
            let hIntegral : IsIntegral (Dtilde.irreducibleComponent Z.1 Z.2) :=
              (hproper Z.1 Z.2).2
            exact @IsIntegral.of_isIso _ _ hIntegral componentIso.hom
              componentIso.isIso_hom
          have hCNonempty : Nonempty C := hCIntegral.nonempty
          have hdimCeq : topologicalKrullDim C = 1 :=
            @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
              K inferInstance C ρC hCNonempty 1 inferInstance
          exact le_of_eq hdimCeq
        letI : Module K
          (Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) :=
            Scheme.Modules.cohomologyBaseModule K C
              (SheafOfModules.unit C.ringCatSheaf) 1
        letI : FiniteDimensional K
          (Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) := by
            exact (native_structure_cohomology K C hdimC).1 1
        (finrank K (Scheme.Modules.Cohomology
          (SheafOfModules.unit C.ringCatSheaf) 1) : ℤ)) +
        (Nat.card Q : ℤ) - (Nat.card V : ℤ) + 1 := by
  intro ρ hDim hCompleted hgeom hdim V Q X g N ν W
  obtain ⟨hqc, hqs, hNoeth, hνFinite, _, hbij, _, hopen, _, hcomponent, _, hdisjoint, _⟩ :=
    hgeom.2.2.2
  let : QuasiCompact g := hqc
  let : QuasiSeparated g := hqs
  let : IsNoetherian N := hNoeth
  let : N.Over (Spec (.of K)) := ⟨ν ≫ ρ⟩
  let : ν.IsOver (Spec (.of K)) := ⟨rfl⟩
  let : IsFinite ν := hνFinite
  let : Finite (Set.range (fun q : Q => (q.1 : D))) := hgeom.1
  let : Finite Q := Finite.of_equiv _
    (Equiv.ofInjective (fun q : Q => (q.1 : D)) (fun _ _ h => Subtype.ext h)).symm
  let : Fintype Q := Fintype.ofFinite Q
  let : HasFiniteBiproducts D.Modules := Abelian.hasFiniteBiproducts
  have hNcoh := clopen_components_structure_cohomology K N
    (fun z => hopen z.1 z.2)
    (fun z => (hcomponent z.1 z.2).1)
    (fun z => (hcomponent z.1 z.2).2)
    (fun z z' h => hdisjoint z.1 z'.1 z.2 z'.2 (fun e => h (Subtype.ext e)))
  have hcard : Nat.card W = Nat.card V := Nat.card_congr hbij.equiv
  have hnodal' : ∀ q : D, IsClosed ({q} : Set D) →
      Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk q))
          (D.presheaf.stalk q) ≃ₐ[K] PowerSeries K) ∨
        q ∈ Set.range (fun p : Q => (p.1 : D)) := by
    intro q hq
    refine (hnodal q hq).imp (fun h => ?_) (fun h => ⟨⟨q, hq, h⟩, rfl⟩)
    rw [stalkMap_comp_stalkIso_inv_comp_algebraMap] at h
    exact h
  have : HasBiproduct (fun q : Q => D.skyscraperResidueField q.1) := HasBiproduct.of_hasProduct _
  obtain ⟨_, hseq⟩ := individual_curve_normalization_exact_sequence K D hD hnodal'
  have : IsLocallyNoetherian (Spec (CommRingCat.of K)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
  have : AlgebraicGeometry.IsNoetherian D := {}
  let : QuasiCompact D.fromGenericPointScheme := fromGenericPointScheme_quasiCompact D
  let : QuasiSeparated D.fromGenericPointScheme := fromGenericPointScheme_quasiSeparated D
  obtain ⟨φ, hφ⟩ := exists_fromGenericPointScheme_normalization_iso D
  let e : ∀ q : Q, Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1 :=
    fun q => Classical.choice ((two_branches_and_residue_maps K D ρ q).2.1)
  let e' : ∀ q : Q, Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» D.fromGenericPointScheme q.1 := fun q =>
    (e q).trans ((Scheme.homeoOfIso φ).toEquiv.subtypeEquiv fun x => by
      change D.fromGenericPointScheme.fromNormalization x = q.1 ↔ ν (φ.hom x) = q.1
      rw [← hφ]
      rfl).symm
  obtain ⟨hbij, w, hS⟩ := branchDifference_shortExact_of_iso
    D.fromGenericPointScheme.fromNormalization ν φ.symm
    ((Iso.inv_comp_eq φ).mpr hφ.symm) (fun q : Q => q.1) (fun q j => (e q j).val)
    (fun q j => (e' q j).property) (fun q j => (e q j).property) (hseq e')
  let S : ShortComplex D.Modules := ShortComplex.mk _ _ w
  have hExact : S.ShortExact := hS
  let M : N.Modules := SheafOfModules.unit N.ringCatSheaf
  have compare (i : ℕ) : Cohomology S.X₂ i ≃ₗ[K] Cohomology M i :=
    ν.cohomologyPushforwardBaseLinearEquivOfIsAffineHom K M i
  have hfinite (i : ℕ) (_ : i < 2) : FiniteDimensional K (Cohomology S.X₂ i) := by
    let : FiniteDimensional K (Cohomology M i) := hNcoh.1 i
    exact Module.Finite.equiv (compare i).symm
  have hcohD := native_structure_cohomology K D hdim
  have hvan : Subsingleton (Cohomology S.X₁ 2) := hcohD.2 2 (by omega)
  have hEuler := Scheme.Modules.eulerCharBelow_eq_add K hExact 2
    (fun i _ _ => hcohD.1 i) hfinite hvan
  have hNorm : eulerCharBelow K D S.X₂ 2 = eulerCharBelow K N M 2 := by
    simp only [Scheme.Modules.eulerCharBelow_two, (compare 0).finrank_eq,
      (compare 1).finrank_eq]
  have hQ : eulerCharBelow K D S.X₃ 2 = (Nat.card Q : ℤ) :=
    finite_closed_point_skyscraper_euler K D Q Subtype.val (fun q => q.2.1)
  rw [hNorm, hNcoh.2, hcard, hQ] at hEuler
  have balance (x y n q : ℤ) (h : n - y = x + q) : 1 - x = y + q - n + 1 := by
    omega
  exact balance _ _ _ _ hEuler

end
