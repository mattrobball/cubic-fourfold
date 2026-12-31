module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.PureDimension

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The exceptional projective bundle `D = ℙ(N_{Z/X})` has its projection to `Z` of relative
dimension `r - 1` over `Z` and its total space over `Spec ℂ` of absolute dimension `n + r - 1`
(where `n` is the pure dimension of `Z`), and has the standard complex projective space as each
analytic fiber, with the relative hyperplane class carried to the standard weight-one class. -/
@[blueprint "exceptional_fiber_complex_model_spec"]
def ExceptionalFiberComplexModelSpec
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z) : Prop :=
    let N : Z.Modules := SheafOfModules.dual i.conormal.obj
    ∃ (hN : Scheme.Modules.isFiniteLocallyFree Z N)
      (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj N ≅ SheafOfModules.free (Fin r))),
      let bundle := projectiveBundleOfLines Z N hN r (by omega) (fun z => by
        obtain ⟨U, hzU, hIso⟩ := hRank z
        exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
      let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
      let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ fZ)
      let πOver : YD ⟶ YZ := Over.homMk bundle.1.hom rfl
      let d : ℕ := n + r - 1
      ∃ (_ : SmoothOfRelativeDimension (r - 1) bundle.1.hom)
        (_ : SmoothOfRelativeDimension d YD.hom)
        (_ : T2Space (ComplexPoint YD)) (_ : SecondCountableTopology (ComplexPoint YD)),
        ∀ z : ComplexPoint YZ,
          let Dz : TopCat.{0} :=
            TopCat.of {x : ComplexPoint YD // Point.continuousMap πOver x = z}
          let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
          let pZ : TD.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
            (cochainModelComparison ℤ TD 2).hom
              (algebraicLineBundleFirstChernClass YD d bundle.2)
          let p : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (integralCoefficientMap TD 2).hom pZ
          let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ)
              (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p
          let Xcp : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
          let c₁cp := (HomologicalComplex.homologyMap
            (singularCochainULiftIso ℤ Xcp).1.hom 2).hom
            (TauCeti.lineFirstChernClass ℂ
              (HodgeAtoms.weightOneLineBundle (r - 1)).Fiber (Module.finrank_self ℂ))
          let hcp : Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (integralCoefficientMap Xcp 2).hom c₁cp
          ∃ e : TauCeti.ComplexProjectiveSpace (r - 1) ≃ₜ
              {x : ComplexPoint YD // Point.continuousMap πOver x = z},
            let eTop : Xcp ⟶ Dz := TopCat.ofHom ⟨e, e.continuous⟩
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) eTop 2).hom pz = hcp

end HodgeAtoms
