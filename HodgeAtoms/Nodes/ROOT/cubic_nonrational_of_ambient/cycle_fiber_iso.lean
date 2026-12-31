module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_embedding
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Finsupp.Interval
import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Instances.ENat
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.Algebra.ProperAction.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The scheme-theoretic fiber of the universal smooth cubic family at `b = [F]` is isomorphic
to the fixed cubic hypersurface `V(F)` over `ℙ⁵`, and carries the expected smoothness and
projectivity instances. -/
@[blueprint "cubic_cycle_fiber_iso"]
theorem cubicCycleFiberIso
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (hb : IsCubicFormPoint F hhom (b.left ≫ «def.parameter_space_of_cubics».2.1.ι)) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : Smooth Y.hom := hsmooth
    letI : SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : IsLocallyNoetherian Y.left := (isNoetherian_of_isProjective Y).toIsLocallyNoetherian
    letI : LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.hom)
    let V := cubicFiberX b
    letI : V.left.Over (Spec (CommRingCat.of ℂ)) := ⟨V.hom⟩
    ∃ (eX : V ≅ Y) (ιV : V ⟶ (standardProjectiveO1 5).1),
      ιV.left = (cubicFiberEmbedding b).left ∧
      eX.hom.left ≫ cubicHypersurfaceInclusion F hF hhom = ιV.left ∧
      IsClosedImmersion ιV.left ∧
      AlgebraicGeometry.IsIntegral V.left ∧
      IsLocallyNoetherian V.left ∧
      IsProjective V.hom ∧
      LocallyOfFiniteType V.hom ∧
      LocallyOfFiniteType (V.left ↘ Spec (CommRingCat.of ℂ)) ∧
      Smooth V.hom ∧
      SmoothOfRelativeDimension 4 V.hom := by
  let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let V := cubicFiberX b
  let : V.left.Over (Spec (CommRingCat.of ℂ)) := ⟨V.hom⟩
  let : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  let : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  let : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  obtain ⟨-, hClosed, -, -, -, -, -, hfiber⟩ :=
    «def.cubic_fourfold.fiber_identification» F hF hhom
  obtain ⟨e, hcompat, -, hSmooth, -⟩ := hfiber _ hb b.left rfl hsmooth
  let eX : V ≅ Y := e
  let eSch : V.left ≅ Y.left := (Over.forget _).mapIso eX
  let iY : Y ⟶ (standardProjectiveO1 5).1 := Over.homMk
    (cubicHypersurfaceInclusion F hF hhom) (by
      obtain ⟨a, ha⟩ := cubicAmbientProjectiveSpaceComparison
      have h := cubicHypersurfaceStructureMapFactorization F hF hhom a ha
      rw [ha] at h
      letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
      rw [show (standardProjectiveO1 5).1.hom =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]]
      exact h)
  let : IsClosedImmersion iY.left := hClosed
  have hV : eSch.hom ≫ Y.hom = V.hom := Over.w eX.hom
  let : IsProjective V.hom := hV ▸ isProjective_comp_iso eSch inferInstance
  let : Smooth V.hom := hSmooth
  have hDim : SmoothOfRelativeDimension 4 V.hom := by
    rw [← hV]
    exact smoothOfRelativeDimension_comp (f := eSch.hom) (n := 0) (m := 4) Y.hom
  refine ⟨eX, eX.hom ≫ iY, hcompat.trans (cubicFiberEmbedding_left b).symm, rfl, ?_,
    IsIntegral.of_isIso eSch.inv, (isNoetherian_of_isProjective V).toIsLocallyNoetherian, inferInstance,
    inferInstance, inferInstanceAs (LocallyOfFiniteType V.hom), hSmooth, hDim⟩
  change IsClosedImmersion (eSch.hom ≫ iY.left)
  infer_instance

end HodgeAtoms
