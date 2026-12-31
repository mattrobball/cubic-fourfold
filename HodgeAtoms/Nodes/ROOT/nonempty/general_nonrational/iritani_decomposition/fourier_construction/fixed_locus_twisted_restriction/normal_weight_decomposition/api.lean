module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.finite_projectors
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeConjecture.Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.short_exact_dual_of_locally_free

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option backward.isDefEq.respectTransparency.types false in
/-- The quotient of the restricted tangent by the fixed tangent splits into
the prescribed nonzero normal weights, with orthogonal projectors. -/
theorem bigJFixed_normal_correction (X Z : SmoothProjectiveComplexVariety)
    [ModObj (T).X X.over] (j : Z.over ⟶ X.over)
    (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf Z.scheme)
    (hw : 0 ∉ W) (h : IsNormalWeightDecomposition X Z j W V) :
    letI : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
    letI : Z.scheme.Over (Spec (.of ℂ)) := ⟨Z.structureMap⟩
    let A : Z.scheme.Modules := SheafOfModules.dual (R := Z.scheme.sheaf) (Z.scheme.relativeDifferentials ℂ)
    let B : Z.scheme.Modules := SheafOfModules.dual (R := Z.scheme.sheaf)
      ((Scheme.Modules.pullback j.left).obj (X.scheme.relativeDifferentials ℂ))
    ∃ (_ : IsClosedImmersion j.left),
      let N : Z.scheme.Modules := SheafOfModules.dual (R := Z.scheme.sheaf) j.left.conormal.obj
      ∃ (f : A ⟶ B) (g : B ⟶ N) (hz : f ≫ g = 0),
        (ShortComplex.mk f g hz).ShortExact ∧
        ∃ (a : ∀ w, (V w).obj ⟶ N) (p : ∀ w, N ⟶ (V w).obj),
          (∀ w : W, w.val ≠ 0) ∧ (∀ w, a w ≫ p w = 𝟙 _) ∧
          (∀ w v, w ≠ v → a w ≫ p v = 0) ∧
          ∑ w ∈ W.attach, p w ≫ a w = 𝟙 N := by
  classical
  intro A B
  let instX : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
  let instZ : Z.scheme.Over (Spec (.of ℂ)) := ⟨Z.structureMap⟩
  let i : Z.scheme ⟶ X.scheme := j.left
  let instTriv : ModObj (T).X (Over.mk Z.over.hom) := ModObj.trivialAction (T).X (Over.mk Z.over.hom)
  let instAction : ModObj (T).X (Over.mk X.over.hom) := inferInstanceAs (ModObj (T).X X.over)
  have : Flat (T).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  have : IsLocallyNoetherian Z.over.left := LocallyOfFiniteType.isLocallyNoetherian Z.over.hom
  obtain ⟨hi, he, hC, hD⟩ := h
  refine ⟨hi, ?_⟩
  intro N
  have : IsClosedImmersion i := hi
  have : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap)
  let dX : ℕ := TopologicalSpace.dim X.over.left
  let dZ : ℕ := TopologicalSpace.dim Z.over.left
  have hPureX' : TauCeti.IsPureDimensional dX X.scheme :=
    ((pureRelativeDimension_iff_of_field X.structureMap).mp
      ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension X.structureMap).mp
        inferInstance).2).2
  have hPureZ : TauCeti.IsPureDimensional dZ Z.scheme :=
    ((pureRelativeDimension_iff_of_field Z.structureMap).mp
      ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension Z.structureMap).mp
        inferInstance).2).2
  have hKrullOfPure : ∀ {U : Type} [TopologicalSpace U] [IrreducibleSpace U] {d : ℕ},
      TauCeti.IsPureDimensional d U → topologicalKrullDim U = (d : WithBot ℕ∞) := by
    intro U _ _ d hPure
    have huniv : (Set.univ : Set U) ∈ irreducibleComponents U := by
      rw [irreducibleComponents_eq_maximals_closed]
      refine ⟨⟨isClosed_univ, IrreducibleSpace.isIrreducible_univ U⟩, fun s _ _ => Set.subset_univ _⟩
    have h1 := (TauCeti.isPureDimensional_iff.mp hPure) Set.univ huniv
    exact ((Homeomorph.Set.univ U).isHomeomorph.topologicalKrullDim_eq.symm).trans h1
  have hd : dZ ≤ dX := by
    have hkrull : topologicalKrullDim Z.scheme ≤ topologicalKrullDim X.scheme :=
      calc topologicalKrullDim Z.scheme
          = topologicalKrullDim (Set.range i.base) :=
            i.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
        _ ≤ topologicalKrullDim X.scheme :=
            topologicalKrullDim_subspace_le X.scheme (Set.range i.base)
    rw [hKrullOfPure hPureZ, hKrullOfPure hPureX'] at hkrull
    exact_mod_cast hkrull
  let c : ℕ := dX - dZ
  have hdc : dZ + c = dX := Nat.add_sub_of_le hd
  have hPureX : TauCeti.IsPureDimensional (dZ + c) X.scheme := by
    rwa [hdc]

  obtain ⟨hz, hs, _⟩ := HodgeAtoms.conormal_sequence Z.scheme X.scheme X.structureMap
    Z.structureMap i j.w dZ c hPureX hPureZ
  have : Smooth (Z.scheme ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth dZ _
  have hΩ := isFiniteLocallyFree_relativeDifferentials ℂ Z.scheme
  have : (Z.scheme.relativeDifferentials ℂ).IsLocallyFree := hΩ.1
  have : (Z.scheme.relativeDifferentials ℂ).IsFiniteType :=
    letI : SheafOfModules.isFinitePresentation Z.scheme.ringCatSheaf
      (Z.scheme.relativeDifferentials ℂ) := hΩ.2
    inferInstance
  have : i.IsOver (Spec (.of ℂ)) := ⟨j.w⟩
  obtain ⟨hz', hs'⟩ := shortExactDualOfLocallyFree
    (conormalToPullbackDifferentialsMap Z.scheme X.scheme X.structureMap i)
    (TauCeti.AlgebraicGeometry.cotangentMap ℂ i) hz hs
  refine ⟨_, _, hz', hs', ?_⟩
  let j' : Over.mk Z.over.hom ⟶ Over.mk X.over.hom := j
  let D := CharacterWeightDecomposition.ofLinearization Z.over.hom
    (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal j'.left).obj, hC⟩).obj
    (equivariantNormalLinearization (G := (T).X) j' hC) rfl
  obtain ⟨hzero, hiso⟩ := hD
  let e (w : W) : (V w).obj ≅ (D.summand (-w.val)).toSheafOfModules :=
    Classical.choice (hiso w)
  refine ⟨fun w => (e w).hom ≫ (D.summand (-w.val)).ι,
    fun w => D.projection (-w.val) ≫ (e w).inv, fun w hw' => hw (hw' ▸ w.property), ?_, ?_, ?_⟩
  · intro w
    dsimp only
    erw [Category.assoc, ← Category.assoc (D.summand _).ι, D.inclusion_projection,
      Category.id_comp, Iso.hom_inv_id]
  · intro w v hne
    dsimp only
    erw [Category.assoc, ← Category.assoc (D.summand _).ι,
      D.orthogonal _ _ (fun eq => hne (Subtype.ext (neg_injective eq))), zero_comp, comp_zero]
  · have hsupp : ∀ k ∉ W.image Neg.neg, IsZero (D.summand k).toSheafOfModules := by
      intro k hk
      have hh := hzero (-k) (fun hm => hk (Finset.mem_image.mpr ⟨-k, hm, neg_neg k⟩))
      change IsZero ((D.summand (- -k)).toSheafOfModules : Z.scheme.Modules) at hh
      rw [neg_neg] at hh
      exact hh
    have hsum := sum_projectors_eq_id (fun k => (D.summand k).ι) D.projection
      D.direct_sum D.inclusion_projection D.orthogonal (W.image Neg.neg) hsupp
    rw [Finset.sum_image (fun _ _ _ _ eq => neg_injective eq)] at hsum
    refine Eq.trans ?_ ((Finset.sum_attach W (fun k => D.projection (-k) ≫ (D.summand (-k)).ι)).trans hsum)
    apply Finset.sum_congr rfl
    intro w _
    dsimp only
    erw [Category.assoc, Iso.inv_hom_id_assoc]
    rfl

end HodgeAtoms
