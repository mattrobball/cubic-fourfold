module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Hironaka.Algebra.RegularSmooth.Stalk
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus
import TauCeti.AlgebraicGeometry.IntersectionNumber.Union
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
import Hironaka.AnalyticSpace.KSpace
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Oka.AlgebraicGeometry.Modules.AffineVanishing
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

public section

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace HodgeAtoms

/-- On a reduced pure one-dimensional nodal prestable map over an algebraically closed field,
the total degree of a line bundle class equals the sum of its component degrees over all
irreducible components. -/
@[blueprint "degree_one_stable_map_field_irreducible_component_degree_sum"]
theorem componentDegreeSumEqTotal
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of Ω)}
    {n : ℕ} (FΩ : TauCeti.AlgebraicGeometry.PrestableMap q n)
    [IsReduced FΩ.curve.total]
    (hDimD : ∀ Z ∈ irreducibleComponents FΩ.curve.total,
      topologicalKrullDim {x : FΩ.curve.total // x ∈ Z} = 1)
    (hCompletedD : ∀ (x : FΩ.curve.total),
      (x ∈ Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» Ω FΩ.curve.total FΩ.curve.toBase => (q.1 : FΩ.curve.total))) ∨
      (IsClosed ({x} : Set FΩ.curve.total) →
        letI := FΩ.curve.toBase.stalkAlgebra x
        Nonempty (AlgEquiv Ω
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x)) (PowerSeries Ω))))
    (s : Finset (TopologicalSpace.Closeds FΩ.curve.total))
    (hs_mem : ∀ E : TopologicalSpace.Closeds FΩ.curve.total,
      E ∈ s ↔ (E : Set FΩ.curve.total) ∈ irreducibleComponents FΩ.curve.total)
    (hs_nonempty : s.Nonempty)
    (hs_cover : s.sup id = ⊤)
    (aΩ : TauCeti.AlgebraicGeometry.LineBundleClass W) :
    ∑ E ∈ s, FΩ.componentDegree Ω E aΩ = FΩ.degree Ω aΩ := by
  classical
  let D : Scheme.{0} := FΩ.curve.total
  let ρ : D ⟶ Spec (CommRingCat.of Ω) := FΩ.curve.toBase
  have : IsLocallyNoetherian (Spec (CommRingCat.of Ω)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of Ω)))
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian D := {}
  have hmeet : ∀ Z ∈ s, ∀ U ∈ s, Z ≠ U →
      ((Z ⊓ U : TopologicalSpace.Closeds D) : Set D).Finite := by
    intro Z hZs U hUs hne
    have hZ := (hs_mem Z).mp hZs
    have hU := (hs_mem U).mp hUs
    have hCompletedAffine : ∀ (x : FΩ.curve.total), IsClosed ({x} : Set FΩ.curve.total) →
        ∀ [hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime]
          [A : Algebra Ω (FΩ.curve.total.presheaf.stalk x)],
        A = RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
          ((Spec.stalkIso (CommRingCat.of Ω) (FΩ.curve.toBase x)).inv.hom.comp
            (algebraMap Ω (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)))) →
        (Nonempty (AlgEquiv Ω
            (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
              (FΩ.curve.total.presheaf.stalk x)) (PowerSeries Ω)) ∨
          Nonempty (AlgEquiv Ω
            (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
              (FΩ.curve.total.presheaf.stalk x))
            (MvPowerSeries (Fin 2) Ω ⧸
              Ideal.span
                ({MvPowerSeries.X (σ := Fin 2) (R := Ω) 0 *
                  MvPowerSeries.X (σ := Fin 2) (R := Ω) 1} :
                  Set (MvPowerSeries (Fin 2) Ω))))) := by
      intro x hx hPrime A hA
      have hEq : FΩ.curve.toBase.stalkAlgebra x =
          RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
            ((Spec.stalkIso (CommRingCat.of Ω) (FΩ.curve.toBase x)).inv.hom.comp
              (algebraMap Ω (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)))) := by
        apply Algebra.algebra_ext
        intro r
        rw [AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebra]
        have hcomp :
            CommRingCat.ofHom (algebraMap Ω (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)) ≫
              (Spec.stalkIso (CommRingCat.of Ω) (FΩ.curve.toBase x)).inv ≫
                FΩ.curve.toBase.stalkMap x =
            (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ FΩ.curve.toBase.app ⊤ ≫
              FΩ.curve.total.presheaf.germ (FΩ.curve.toBase ⁻¹ᵁ ⊤) x trivial :=
          (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of Ω) (FΩ.curve.toBase x)
            (FΩ.curve.toBase.stalkMap x)).trans
            (congrArg ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ ·)
              (Scheme.Hom.germ_stalkMap FΩ.curve.toBase ⊤ x trivial))
        exact (congrArg (fun f => f.hom r) hcomp).symm
      rcases hCompletedD x with hmem | hsmooth
      · obtain ⟨q, rfl⟩ := hmem
        obtain ⟨_, hnode⟩ := q.property
        exact Or.inr (hA.symm ▸ hnode)
      · have hs := hsmooth hx
        exact Or.inl ((hEq.trans hA.symm) ▸ hs)
    have hgeom :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
        Ω D ρ hDimD hCompletedAffine
    rcases hgeom with ⟨hQfin, _, hQcompl, hqc, hqs, _, hfin, _, hbij, _, _, _, _, _, _, _, hcomp_uniq⟩
    let gN := Limits.Sigma.desc (fun Z' : irreducibleComponents D =>
      D.fromSpecResidueField Z'.property.1.genericPoint)
    have : QuasiCompact gN := hqc
    have : QuasiSeparated gN := hqs
    have : IsFinite gN.fromNormalization := hfin
    let ν := gN.fromNormalization
    have hsub : ((Z ⊓ U : TopologicalSpace.Closeds D) : Set D) ⊆ (ρ.smoothLocus : Set D)ᶜ := by
      intro x hx hsm
      obtain ⟨CZ, hCZ, hCZeq⟩ := hbij.2.2 hZ
      obtain ⟨CU, hCU, hCUeq⟩ := hbij.2.2 hU
      have hCZcl : ν '' CZ = (Z : Set D) := by
        rw [← hCZeq]
        exact ((ν.isClosedMap _ (isClosed_of_mem_irreducibleComponents CZ hCZ)).closure_eq).symm
      have hCUcl : ν '' CU = (U : Set D) := by
        rw [← hCUeq]
        exact ((ν.isClosedMap _ (isClosed_of_mem_irreducibleComponents CU hCU)).closure_eq).symm
      obtain ⟨yZ, hyZ, hyZx⟩ := hCZcl.symm ▸ hx.1
      obtain ⟨yU, hyU, hyUx⟩ := hCUcl.symm ▸ hx.2
      have heq_y : yZ = yU := by
        let eSm := asIso (morphismRestrict ν ρ.smoothLocus)
        have hinj : Function.Injective eSm.hom := by
          intro a b hab
          have ha : (eSm.hom ≫ eSm.inv) a = a := by rw [eSm.hom_inv_id]; rfl
          have hb : (eSm.hom ≫ eSm.inv) b = b := by rw [eSm.hom_inv_id]; rfl
          change eSm.inv (eSm.hom a) = a at ha
          change eSm.inv (eSm.hom b) = b at hb
          rw [← ha, ← hb, hab]
        have hval : ∀ y (hy : y ∈ ν ⁻¹ᵁ ρ.smoothLocus),
            (eSm.hom ⟨y, hy⟩ : ρ.smoothLocus.toScheme).1 = ν y := fun y hy =>
          congrArg (fun (φ : (ν ⁻¹ᵁ ρ.smoothLocus).toScheme ⟶ D) => φ ⟨y, hy⟩)
            (morphismRestrict_ι ν ρ.smoothLocus)
        have hyZ' : yZ ∈ ν ⁻¹ᵁ ρ.smoothLocus := show ν yZ ∈ ρ.smoothLocus from hyZx.symm ▸ hsm
        have hyU' : yU ∈ ν ⁻¹ᵁ ρ.smoothLocus := show ν yU ∈ ρ.smoothLocus from hyUx.symm ▸ hsm
        exact congrArg Subtype.val
          (hinj (a₁ := ⟨yZ, hyZ'⟩) (a₂ := ⟨yU, hyU'⟩)
            (Subtype.ext (by rw [hval yZ hyZ', hval yU hyU', hyZx, hyUx])))
      subst heq_y
      obtain ⟨Y, _, huniq⟩ := hcomp_uniq yZ
      have hZY : (Z : Set D) = Y := huniq Z.1 ⟨hZ, CZ, hCZ, hyZ, hCZeq.symm⟩
      have hUY : (U : Set D) = Y := huniq U.1 ⟨hU, CU, hCU, hyU, hCUeq.symm⟩
      exact hne (TopologicalSpace.Closeds.ext (hZY.trans hUY.symm))
    rw [← hQcompl, compl_compl] at hsub
    exact hQfin.subset hsub
  have hcoh : ∀ Z ∈ s, ∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf D),
      ∀ k < 2, FiniteDimensional Ω
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι).obj L).obj k) := by
    intro Z hZs L k hk
    have hZirr := (hs_mem Z).mp hZs
    have hZdim := hDimD Z hZirr
    let CZ := (Scheme.IdealSheafData.vanishingIdeal Z).subscheme
    let ιZ := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
    let _ : CZ.Over (Spec (CommRingCat.of Ω)) := ⟨ιZ ≫ ρ⟩
    have hRange : Set.range ιZ = (Z : Set D) := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    have hIrrCZ : IrreducibleSpace CZ := by
      have hsub : IsIrreducible (Set.range ιZ) := by rw [hRange]; exact hZirr.1
      have hEquiv : CZ ≃ₜ Set.range ιZ := ιZ.isClosedEmbedding.isEmbedding.toHomeomorph
      have : IrreducibleSpace (Set.range ιZ) := Subtype.irreducibleSpace hsub
      exact hEquiv.irreducibleSpace_iff.mpr inferInstance
    have hIntCZ : IsIntegral CZ := isIntegral_of_irreducibleSpace_of_isReduced CZ
    have hProperCZ : IsProper (CZ ↘ Spec (CommRingCat.of Ω)) := by
      change IsProper (ιZ ≫ ρ); infer_instance
    have hDimCZ : topologicalKrullDim CZ = 1 := by
      have hEquiv : CZ ≃ₜ (Z : Set D) :=
        ιZ.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
      rw [hEquiv.isHomeomorph.topologicalKrullDim_eq]
      exact hZdim
    have : CZ.IsCurveOver Ω := Scheme.isCurveOver_iff.mpr ⟨hIntCZ, hProperCZ, hDimCZ⟩
    have : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (CZ ↘ Spec (CommRingCat.of Ω)) :=
      ⟨fun y => by
        have h := (Scheme.Hom.fiberHomeo (CZ ↘ Spec (CommRingCat.of Ω)) y).isHomeomorph.topologicalKrullDim_eq
        rw [h]
        exact le_trans (Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal)
          (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := CZ) Ω).le⟩
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.finiteDimensional_cohomology_of_isIntegral Ω
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ιZ).obj L) hk
  have hsum := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_eq_sum_intersectionNumber_vanishingIdeal
    (k := Ω) (X := D) s hs_nonempty hs_cover hmeet hcoh
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback FΩ.map aΩ)
  rw [← TauCeti.AlgebraicGeometry.PrestableMap.degree_def] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [TauCeti.AlgebraicGeometry.PrestableMap.componentDegree_def,
    TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_def,
    TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_def,
    ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]

end HodgeAtoms
