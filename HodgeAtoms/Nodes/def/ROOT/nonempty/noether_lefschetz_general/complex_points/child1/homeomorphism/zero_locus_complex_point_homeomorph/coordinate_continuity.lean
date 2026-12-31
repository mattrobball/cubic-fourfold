module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion

@[expose] public section
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A coordinate-compatible bijection between the projective cubic zero set and the complex points of the graded quotient Proj is continuous in both directions for their analytic topologies. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_continuity"]
lemma cubicCoordinateContinuity
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    letI : TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ)) :=
      TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
    let X := ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)
    let Y := ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    let a : ULift.{0, 0} ℤ →+* ℂ := (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom
    ∀ ψ : X ≃ Y, (∀ (p : X) (v : Fin 6 → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = p.1 →
        (ψ p).left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
          @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _ a.toAlgebra =
        ComplexProjectiveSpace.chartIntegralProj v hv) → Continuous ψ ∧ Continuous ψ.symm := by
  intro X Y a ψ hψ
  let R := ULift.{0, 0} ℤ
  let A := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
  let P := ProjectiveSpace (Fin 6) (Spec (.of ℂ))
  let π := @Proj.projMap (Fin 6) R _ ℂ _ a.toAlgebra
  let πP : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 6) R) := Limits.pullback.snd _ _
  have hComparison : ∃ e : A ≅ P,
      e.hom ≫ ProjectiveSpace.toBase (Fin 6) (Spec (.of ℂ)) = Proj.projToSpec (Fin 6) ℂ ∧
      e.hom ≫ πP = π := by
    let t := specULiftZIsTerminal.uniqueUpToIso Limits.terminalIsTerminal
    have h := @Proj.isPullback_projMap (Fin 6) R _ ℂ _ a.toAlgebra
    have h' := h.of_iso
      (fst' := Proj.projToSpec (Fin 6) ℂ) (snd' := π)
      (f' := Limits.terminal.from (Spec (.of ℂ)))
      (g' := Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) R)))
      (Iso.refl A) (Iso.refl _) (Iso.refl _) t
      (by
        change Proj.projToSpec (Fin 6) ℂ ≫ 𝟙 _ = 𝟙 _ ≫ Proj.projToSpec (Fin 6) ℂ
        rw [Category.comp_id, Category.id_comp])
      (by
        change π ≫ 𝟙 _ = 𝟙 _ ≫ π
        rw [Category.comp_id, Category.id_comp])
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    exact ⟨h'.isoPullback, h'.isoPullback_hom_fst, h'.isoPullback_hom_snd⟩
  obtain ⟨e, heBase, heProj⟩ := hComparison
  let i : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1 ⟶
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (.of ℂ))) :=
    Over.homMk (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫ e.hom)
      (HodgeAtoms.cubicHypersurfaceStructureMapFactorization F hF hhom e heBase)
  have : IsClosedImmersion (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) :=
    HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have : IsClosedImmersion i.left := by
    change IsClosedImmersion (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫ e.hom)
    infer_instance
  have hEmbedding := ComplexPoint.isEmbedding_map_of_closedImmersion i
  have hCoordinate (p : X) :
      Point.map i (ψ p) = ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5) p.1 := by
    have hp : ∃ (v : Fin 6 → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p.1 :=
      Projectivization.ind (fun v hv ↦ ⟨v, hv, rfl⟩) p.1
    obtain ⟨v, hv, hp⟩ := hp
    rw [← hp, ComplexProjectiveSpace.projectivizationToComplexPoint_mk]
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · exact (Over.w (Point.map i (ψ p))).trans
        (ComplexProjectiveSpace.vectorToProjectiveSpace_toBase v hv).symm
    · have hChart : ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫ πP =
          ComplexProjectiveSpace.chartIntegralProj v hv :=
        Limits.pullback.lift_snd _ _ _
      change ((ψ p).left ≫ (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫ e.hom)) ≫ πP =
        ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫ πP
      rw [hChart, Category.assoc, Category.assoc, heProj]
      exact hψ p v hv hp
  have hForward : Continuous ψ := by
    apply hEmbedding.isInducing.continuous_iff.mpr
    exact (ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 5).comp
      continuous_subtypeVal).congr fun p ↦ (hCoordinate p).symm
  have : CompactSpace X :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_complexProjectiveZeroLocus fun _ : Fin 1 => F)
  have : T2Space Y := hEmbedding.t2Space
  exact ⟨hForward, hForward.continuous_symm_of_equiv_compact_to_t2⟩
