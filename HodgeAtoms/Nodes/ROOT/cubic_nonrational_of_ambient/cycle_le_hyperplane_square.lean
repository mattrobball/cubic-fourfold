module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_fiber_ambient_surface_classes
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.cycle_fiber_iso
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.cycle_pow_pullback
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth cubic fourfold `Y = V(F)` whose parameter point carries the ambient surface-class
condition, the image of the rational surface cycle-class map of `Y` is contained in the line of
the square of the hyperplane class of `Y`. -/
@[blueprint "cubic_cycle_le_hyperplane_square"]
theorem cubicCycle_le_hyperplane_square
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (hb : IsCubicFormPoint F hhom (b.left ≫ «def.parameter_space_of_cubics».2.1.ι))
    (ambient : cubicFiberHasOnlyAmbientSurfaceClasses b) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : Smooth Y.hom := hsmooth
    letI : SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : IsLocallyNoetherian Y.left := (isNoetherian_of_isProjective Y).toIsLocallyNoetherian
    letI : LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.hom)
    let M := ComplexPoint Y
    let Xtop := TopCat.of M
    let hgeo := analytic_manifold_orientation_fundamental_class 4 Y
    letI : CompactSpace M := hgeo.1.1
    letI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω M := hgeo.1.2.2.2.2
    let realTan := underlyingRealTangent (E := Fin 4 → ℂ) 4 (by norm_num) M
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ M := realTan.property.1
    let HQ : ℕ → Type _ := fun k ↦
      ↥(Xtop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(Xtop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass Y i
    let pow : ∀ a : ℕ, HQ (a + a) := fun a ↦ Nat.two_mul a ▸ (singularCohomologyCupPower Xtop P).1 a
    let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let j : ∀ n : ℕ, HQ n →ₗ[ℚ] HC n := fun n ↦
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ Xtop).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Xtop).1.2 n ≫
          RQ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ Xtop).1).hom).hom
    let hodge : ∀ a : ℕ, Submodule ℂ (HC (a + a)) :=
      fun a ↦ (deRhamClass (E := Fin 4 → ℂ) M).2 a a
    LinearMap.range (projectiveCohomologicalClass Y 4 2) ≤ Submodule.span ℚ {pow 2} := by
  intro Y M Xtop hgeo realTan HQ HC i P pow RQ j hodge
  obtain ⟨eX, ιV, hιV, hcompat, hClosed, hInt, hNoeth, hProj, hFT, hFT', hSm, hDim⟩ :=
    cubicCycleFiberIso F hF hhom hsmooth b hb
  let V := Over.mk (pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left)
  letI : V.left.Over (Spec (CommRingCat.of ℂ)) := ⟨V.hom⟩
  letI : AlgebraicGeometry.IsIntegral V.left := hInt
  letI : IsLocallyNoetherian V.left := hNoeth
  letI : IsProjective V.hom := hProj
  letI : LocallyOfFiniteType V.hom := hFT
  letI : LocallyOfFiniteType (V.left ↘ Spec (CommRingCat.of ℂ)) := hFT'
  letI : Smooth V.hom := hSm
  letI : SmoothOfRelativeDimension 4 V.hom := hDim
  letI : IsClosedImmersion ιV.left := hClosed
  have hV := ambient ιV (hιV.trans (cubicFiberEmbedding_left b))
  letI : IsClosedImmersion i.left :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  letI : Smooth Y.hom := hsmooth
  letI : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  letI : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  letI : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  letI : IsLocallyNoetherian Y.left :=
    (isNoetherian_of_isProjective Y).toIsLocallyNoetherian
  letI : LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.hom)
  have htrans2 := fourfoldCycleTransport_of_iso Y V eX.symm
  set SY := LinearMap.range (projectiveCohomologicalClass Y 4 2) with hSY
  set SV := LinearMap.range (projectiveCohomologicalClass V 4 2) with hSV
  intro x hx
  have hm := Submodule.mem_map_of_mem
    (f := (fourfoldIsoSingularCohomologyEquiv V Y 4 eX).toLinearMap) hx
  have h2 := htrans2 hm
  have hΦmem := h2
  dsimp only at hV
  have hspan := hV hΦmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hspan
  apply Submodule.mem_span_singleton.mpr
  refine ⟨r, ?_⟩
  apply (fourfoldIsoSingularCohomologyEquiv V Y 4 eX).injective
  rw [map_smul]
  have h3 : (fourfoldIsoSingularCohomologyEquiv V Y 4 eX) (pow 2) =
      (singularCohomologyCupPower (TopCat.of (ComplexPoint V))
        (hyperplaneClass V ιV)).1 2 :=
    cubicCyclePowPullback eX.hom ιV i hcompat 2
  rw [h3]
  exact hr

end HodgeAtoms
