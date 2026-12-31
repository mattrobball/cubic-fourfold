module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.weight_one_chern_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.projective_space_cohomology_transport
import all HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Rational degree-2 class of the weight-one line on complex projective space of dimension `n`. -/
noncomputable def projectiveSpaceRationalHyperplane (n : ℕ) :
    (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
  let Xcp : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace n)
  (integralCoefficientMap Xcp 2).hom
    (integralLineFirstChernClass (TauCeti.ComplexProjectiveSpace n) ℂ
      (HodgeAtoms.weightOneLineBundle n).Fiber (Module.finrank_self ℂ))

/-- Rational degree-2 hyperplane class of an invertible sheaf on a smooth complex scheme. -/
noncomputable def invertibleSheafRationalHyperplane
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
  let TD : TopCat.{0} := TopCat.of (ComplexPoint Y)
  (integralCoefficientMap TD 2).hom
    ((cochainModelComparison ℤ TD 2).hom (algebraicLineBundleFirstChernClass Y d L))

/-- Unpacking the exceptional fiber complex model spec: the normal bundle data, both smooth
dimensions, the Hausdorff and second-countability witnesses, and the fiber homeomorphisms with
their hyperplane-class identity. -/
theorem exceptionalFiberComplexModelSpec_unpack
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (h : ExceptionalFiberComplexModelSpec X Z i n r fX fZ hcomp hr hXdim hZdim) :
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
          let Xcp : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
          let p := invertibleSheafRationalHyperplane YD d bundle.2
          let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ)
              (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p
          let hcp := projectiveSpaceRationalHyperplane (r - 1)
          ∃ e : TauCeti.ComplexProjectiveSpace (r - 1) ≃ₜ
              {x : ComplexPoint YD // Point.continuousMap πOver x = z},
            let eTop : Xcp ⟶ Dz := TopCat.ofHom ⟨e, e.continuous⟩
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) eTop 2).hom pz = hcp := by
  exact h

/-- The part of the exceptional fiber complex model spec after the normal bundle data:
the projective bundle, both smooth dimensions, topological properties, and the fiber
homeomorphisms. -/
def ExceptionalFiberModelRest
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj))
    (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r))) : Prop :=
    let bundle := projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun z => by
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
          let Xcp : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
          let p := invertibleSheafRationalHyperplane YD d bundle.2
          let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ)
              (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p
          let hcp := projectiveSpaceRationalHyperplane (r - 1)
          ∃ e : TauCeti.ComplexProjectiveSpace (r - 1) ≃ₜ
              {x : ComplexPoint YD // Point.continuousMap πOver x = z},
            let eTop : Xcp ⟶ Dz := TopCat.ofHom ⟨e, e.continuous⟩
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) eTop 2).hom pz = hcp


/-- The fiber part of the exceptional fiber complex model spec, after the bundle and
smoothness data: every analytic fiber is homeomorphic to standard complex projective
space carrying the restricted hyperplane class to the standard class. -/
def ExceptionalFiberModelFiber
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj))
    (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)))
    (_hrel : SmoothOfRelativeDimension (r - 1) ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom))
    (_habs : SmoothOfRelativeDimension (n + r - 1) ((Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)).hom))
    (_ht2 : T2Space (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
    (_hsc : SecondCountableTopology (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)))) : Prop :=
    let bundle := projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun z => by
        obtain ⟨U, hzU, hIso⟩ := hRank z
        exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
      let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
      let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ fZ)
      let πOver : YD ⟶ YZ := Over.homMk bundle.1.hom rfl
      let d : ℕ := n + r - 1
        ∀ z : ComplexPoint YZ,
          let Dz : TopCat.{0} :=
            TopCat.of {x : ComplexPoint YD // Point.continuousMap πOver x = z}
          let Xcp : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
          let p := invertibleSheafRationalHyperplane YD d bundle.2
          let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ)
              (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p
          let hcp := projectiveSpaceRationalHyperplane (r - 1)
          ∃ e : TauCeti.ComplexProjectiveSpace (r - 1) ≃ₜ
              {x : ComplexPoint YD // Point.continuousMap πOver x = z},
            let eTop : Xcp ⟶ Dz := TopCat.ofHom ⟨e, e.continuous⟩
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) eTop 2).hom pz = hcp


/-- The complex model spec unpacks to the normal bundle data together with the rest
predicate. -/
theorem exceptionalFiberComplexModelSpec_unpack_rest
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (h : ExceptionalFiberComplexModelSpec X Z i n r fX fZ hcomp hr hXdim hZdim) :
    ∃ (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r))),
      ExceptionalFiberModelRest X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank := by
  exact h

/-- The rest predicate unpacks to the two smooth dimensions, the topological witnesses,
and the fiber predicate. -/
theorem exceptionalFiberModelRest_unpack
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)))
    (h : ExceptionalFiberModelRest X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank) :
    ∃ (_hrel : SmoothOfRelativeDimension (r - 1) ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom))
      (_habs : SmoothOfRelativeDimension (n + r - 1) ((Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)).hom))
      (_ht2 : T2Space (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
      (_hsc : SecondCountableTopology (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)))),
      ExceptionalFiberModelFiber X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank _hrel _habs _ht2 _hsc := by
  exact h

/-- The fiber predicate unpacks, for each complex point of the base, to a homeomorphism
from standard complex projective space to the analytic fiber carrying the restricted
rational hyperplane class to the standard rational hyperplane class. -/
theorem exceptionalFiberModelFiber_unpack
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)))
    (hrel : SmoothOfRelativeDimension (r - 1) ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom))
    (habs : SmoothOfRelativeDimension (n + r - 1) ((Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)).hom))
    (ht2 : T2Space (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
    (hsc : SecondCountableTopology (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
    (h : ExceptionalFiberModelFiber X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank hrel habs ht2 hsc) :
    ∀ z : ComplexPoint (Over.mk fZ), ∃ e : TauCeti.ComplexProjectiveSpace (r - 1) ≃ₜ
        {x : ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)) // Point.continuousMap (Over.homMk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom) rfl) x = z},
      let Dz : TopCat.{0} := TopCat.of {x : ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)) // Point.continuousMap (Over.homMk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom) rfl) x = z}
      let YDunpack : Over (Spec (CommRingCat.of ℂ)) := Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)
      let p := invertibleSheafRationalHyperplane YDunpack (n + r - 1) (projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).2
      let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p
      let Xcp : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
      let hcp := projectiveSpaceRationalHyperplane (r - 1)
      let eTop : Xcp ⟶ Dz := TopCat.ofHom ⟨e, e.continuous⟩
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) eTop 2).hom pz = hcp := by
  exact h

/-- Packing the fiber homeomorphisms into the fiber predicate of the exceptional fiber
complex model spec. -/
theorem exceptionalFiberModelFiber_of_forall
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)))
    (hrel : SmoothOfRelativeDimension (r - 1) ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom))
    (habs : SmoothOfRelativeDimension (n + r - 1) ((Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)).hom))
    (ht2 : T2Space (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
    (hsc : SecondCountableTopology (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
    (h : ∀ z : ComplexPoint (Over.mk fZ), ∃ e : TauCeti.ComplexProjectiveSpace (r - 1) ≃ₜ
        {x : ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)) // Point.continuousMap (Over.homMk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom) rfl) x = z},
      let Dz : TopCat.{0} := TopCat.of {x : ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)) // Point.continuousMap (Over.homMk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom) rfl) x = z}
      let YDunpack : Over (Spec (CommRingCat.of ℂ)) := Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)
      let p := invertibleSheafRationalHyperplane YDunpack (n + r - 1) (projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).2
      let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p
      let Xcp : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
      let hcp := projectiveSpaceRationalHyperplane (r - 1)
      let eTop : Xcp ⟶ Dz := TopCat.ofHom ⟨e, e.continuous⟩
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) eTop 2).hom pz = hcp) :
    ExceptionalFiberModelFiber X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank hrel habs ht2 hsc := by
  exact h

/-- Packing the relative and absolute smoothness dimensions, the Hausdorff and
second-countability witnesses, and the fiber predicate into the rest predicate of the
exceptional fiber complex model spec. -/
theorem exceptionalFiberModelRest_of_data
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)))
    (hrel : SmoothOfRelativeDimension (r - 1) ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom))
    (habs : SmoothOfRelativeDimension (n + r - 1) ((Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)).hom))
    (ht2 : T2Space (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
    (hsc : SecondCountableTopology (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
    (hfiber : ExceptionalFiberModelFiber X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank hrel habs ht2 hsc) :
    ExceptionalFiberModelRest X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank := by
  exact ⟨hrel, habs, ht2, hsc, hfiber⟩

/-- The conclusion of the exceptional fiber cohomology theorem after the normal bundle
data: the projective bundle, its smoothness and topology witnesses, and for every complex
point of the base the truncated polynomial presentation of the fiber cohomology with its
power basis. -/
def ExceptionalFiberCohomologyRest
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj))
    (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r))) : Prop :=
let bundle := projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun z => by
        obtain ⟨U, hzU, hIso⟩ := hRank z
        exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
      let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
      let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ fZ)
      let πOver : YD ⟶ YZ := Over.homMk bundle.1.hom rfl
      let d : ℕ := n + r - 1
      ∃ (_ : SmoothOfRelativeDimension d YD.hom)
        (_ : T2Space (ComplexPoint YD)) (_ : SecondCountableTopology (ComplexPoint YD)),
        let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
        let p := invertibleSheafRationalHyperplane YD d bundle.2
        ∀ z : ComplexPoint YZ,
          let Dz : TopCat.{0} :=
            TopCat.of {x : ComplexPoint YD // Point.continuousMap πOver x = z}
          let iz : Dz ⟶ TD := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
          let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) iz 2).hom p
          let H : ℕ → Type := fun k ↦
            Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
          let w : Unit → ℕ := fun _ ↦ 2
          letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
            MvPolynomial.weightedGradedAlgebra ℚ w
          let I : HomogeneousIdeal (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
            ⟨Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r},
              Ideal.isHomogeneous_span_singleton _ ⟨r • 2, by
                rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
                exact (MvPolynomial.isWeightedHomogeneous_X ℚ w ()).pow r⟩⟩
          letI : GradedAlgebra I.quotientGrading :=
            TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ I.isHomogeneous
          (∃ φ : I.quotientGrading →ₐᵍ[ℚ] DirectSum.summand ℚ H,
            φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) = DirectSum.of H 2 pz ∧
            Function.Bijective φ) ∧
          (∃ b : Module.Basis (Fin r) ℚ (DirectSum ℕ H),
            ∀ k : Fin r,
              b k = (DirectSum.of H 2 pz) ^ k.val ∧
      b k ∈ DirectSum.summand ℚ H (2 * k.val))

/-- Packing the folded rest conclusion into the full exceptional fiber cohomology
statement. -/
theorem exceptionalFiberCohomologyRest_pack
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (h : ∃ (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r))),
      ExceptionalFiberCohomologyRest X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank) :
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
      ∃ (_ : SmoothOfRelativeDimension d YD.hom)
        (_ : T2Space (ComplexPoint YD)) (_ : SecondCountableTopology (ComplexPoint YD)),
        let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
        let pZ : TD.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
          (cochainModelComparison ℤ TD 2).hom
            (algebraicLineBundleFirstChernClass YD d bundle.2)
        let p : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
          (integralCoefficientMap TD 2).hom pZ
        ∀ z : ComplexPoint YZ,
          let Dz : TopCat.{0} :=
            TopCat.of {x : ComplexPoint YD // Point.continuousMap πOver x = z}
          let iz : Dz ⟶ TD := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
          let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) iz 2).hom p
          let H : ℕ → Type := fun k ↦
            Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
          let w : Unit → ℕ := fun _ ↦ 2
          letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
            MvPolynomial.weightedGradedAlgebra ℚ w
          let I : HomogeneousIdeal (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
            ⟨Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r},
              Ideal.isHomogeneous_span_singleton _ ⟨r • 2, by
                rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
                exact (MvPolynomial.isWeightedHomogeneous_X ℚ w ()).pow r⟩⟩
          letI : GradedAlgebra I.quotientGrading :=
            TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ I.isHomogeneous
          (∃ φ : I.quotientGrading →ₐᵍ[ℚ] DirectSum.summand ℚ H,
            φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) = DirectSum.of H 2 pz ∧
            Function.Bijective φ) ∧
          (∃ b : Module.Basis (Fin r) ℚ (DirectSum ℕ H),
            ∀ k : Fin r,
              b k = (DirectSum.of H 2 pz) ^ k.val ∧
      b k ∈ DirectSum.summand ℚ H (2 * k.val)) := by
  exact h

/-- Unfolding the folded rest conclusion to its explicit bundle-and-fiber form. -/
theorem exceptionalFiberCohomologyRest_ofBody
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)))
    (h : let bundle := projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun z => by
        obtain ⟨U, hzU, hIso⟩ := hRank z
        exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
      let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
      let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ fZ)
      let πOver : YD ⟶ YZ := Over.homMk bundle.1.hom rfl
      let d : ℕ := n + r - 1
      ∃ (_ : SmoothOfRelativeDimension d YD.hom)
        (_ : T2Space (ComplexPoint YD)) (_ : SecondCountableTopology (ComplexPoint YD)),
        let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
        let p := invertibleSheafRationalHyperplane YD d bundle.2
        ∀ z : ComplexPoint YZ,
          let Dz : TopCat.{0} :=
            TopCat.of {x : ComplexPoint YD // Point.continuousMap πOver x = z}
          let iz : Dz ⟶ TD := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
          let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) iz 2).hom p
          let H : ℕ → Type := fun k ↦
            Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
          let w : Unit → ℕ := fun _ ↦ 2
          letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
            MvPolynomial.weightedGradedAlgebra ℚ w
          let I : HomogeneousIdeal (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
            ⟨Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r},
              Ideal.isHomogeneous_span_singleton _ ⟨r • 2, by
                rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
                exact (MvPolynomial.isWeightedHomogeneous_X ℚ w ()).pow r⟩⟩
          letI : GradedAlgebra I.quotientGrading :=
            TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ I.isHomogeneous
          (∃ φ : I.quotientGrading →ₐᵍ[ℚ] DirectSum.summand ℚ H,
            φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) = DirectSum.of H 2 pz ∧
            Function.Bijective φ) ∧
          (∃ b : Module.Basis (Fin r) ℚ (DirectSum ℕ H),
            ∀ k : Fin r,
              b k = (DirectSum.of H 2 pz) ^ k.val ∧
      b k ∈ DirectSum.summand ℚ H (2 * k.val))) :
    ExceptionalFiberCohomologyRest X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank := by
  exact h

/-- From the unpacked normal bundle data, smoothness witnesses and fiber predicate,
the explicit exceptional fiber cohomology conclusion for the projective bundle. -/
theorem exceptionalFiberCohomologyRest_of_data
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)))
    (hrel : SmoothOfRelativeDimension (r - 1) ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom))
    (habs : SmoothOfRelativeDimension (n + r - 1) ((Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)).hom))
    (ht2 : T2Space (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
    (hsc : SecondCountableTopology (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
    (hfiber : ExceptionalFiberModelFiber X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank hrel habs ht2 hsc) :
let bundle := projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun z => by
        obtain ⟨U, hzU, hIso⟩ := hRank z
        exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
      let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
      let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ fZ)
      let πOver : YD ⟶ YZ := Over.homMk bundle.1.hom rfl
      let d : ℕ := n + r - 1
      ∃ (_ : SmoothOfRelativeDimension d YD.hom)
        (_ : T2Space (ComplexPoint YD)) (_ : SecondCountableTopology (ComplexPoint YD)),
        let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
        let p := invertibleSheafRationalHyperplane YD d bundle.2
        ∀ z : ComplexPoint YZ,
          let Dz : TopCat.{0} :=
            TopCat.of {x : ComplexPoint YD // Point.continuousMap πOver x = z}
          let iz : Dz ⟶ TD := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
          let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) iz 2).hom p
          let H : ℕ → Type := fun k ↦
            Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
          let w : Unit → ℕ := fun _ ↦ 2
          letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
            MvPolynomial.weightedGradedAlgebra ℚ w
          let I : HomogeneousIdeal (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
            ⟨Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r},
              Ideal.isHomogeneous_span_singleton _ ⟨r • 2, by
                rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
                exact (MvPolynomial.isWeightedHomogeneous_X ℚ w ()).pow r⟩⟩
          letI : GradedAlgebra I.quotientGrading :=
            TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ I.isHomogeneous
          (∃ φ : I.quotientGrading →ₐᵍ[ℚ] DirectSum.summand ℚ H,
            φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) = DirectSum.of H 2 pz ∧
            Function.Bijective φ) ∧
          (∃ b : Module.Basis (Fin r) ℚ (DirectSum ℕ H),
            ∀ k : Fin r,
              b k = (DirectSum.of H 2 pz) ^ k.val ∧
      b k ∈ DirectSum.summand ℚ H (2 * k.val)) := by
  letI := habs
  letI := ht2
  letI := hsc
  refine ⟨habs, ht2, hsc, fun z => ?_⟩
  let bundle := projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by
    obtain ⟨U, hzU, hIso⟩ := hRank w
    exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
  let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
  let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ fZ)
  let πOver : YD ⟶ YZ := Over.homMk bundle.1.hom rfl
  let Dz : TopCat.{0} := TopCat.of {x : ComplexPoint YD // Point.continuousMap πOver x = z}
  let iz : Dz ⟶ TopCat.of (ComplexPoint YD) := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  let p := invertibleSheafRationalHyperplane YD (n + r - 1) bundle.2
  let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iz 2).hom p
  obtain ⟨e, he⟩ := exceptionalFiberModelFiber_unpack X Z i n r fX fZ hcomp hr hXdim hZdim
    hN hRank hrel habs ht2 hsc hfiber z
  have he' : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom ⟨e, e.continuous⟩ :
        TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1)) ⟶ Dz) 2).hom pz =
      (integralCoefficientMap (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) 2).hom
        (integralLineFirstChernClass (TauCeti.ComplexProjectiveSpace (r - 1)) ℂ
          (HodgeAtoms.weightOneLineBundle (r - 1)).Fiber (Module.finrank_self ℂ)) :=
    he
  exact projectiveSpaceCohomologyTransport r (by omega) Dz e pz he'

/-- The rational hyperplane class of an invertible sheaf is the integral coefficient map
applied to the cochain-model comparison of its integral first Chern class. -/
theorem invertibleSheafRationalHyperplane_eq
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    invertibleSheafRationalHyperplane Y d L =
      (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
          (algebraicLineBundleFirstChernClass Y d L)) := by
  rfl

/-- The rational hyperplane class of standard complex projective space is the integral
coefficient map applied to the transported integral line first Chern class. -/
theorem projectiveSpaceRationalHyperplane_eq (n : ℕ) :
    projectiveSpaceRationalHyperplane n =
      (integralCoefficientMap (TopCat.of (TauCeti.ComplexProjectiveSpace n)) 2).hom
        ((HomologicalComplex.homologyMap
            (singularCochainULiftIso ℤ (TopCat.of (TauCeti.ComplexProjectiveSpace n))).1.hom 2).hom
          (TauCeti.lineFirstChernClass ℂ
            (HodgeAtoms.weightOneLineBundle n).Fiber (Module.finrank_self ℂ))) :=
  weightOneLineBundle_rationalHyperplane_eq n

/-- The conclusion of the projective bundle surjectivity theorem after the normal bundle
data: smoothness and topology witnesses for the exceptional projective bundle, and in
every degree every rational cohomology class of the analytic exceptional divisor is a
sum of powers of the rational hyperplane class times pullbacks from the center. -/
def ExceptionalFiberSurjectiveRest
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj))
    (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r))) : Prop :=
let bundle := projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun z => by
        obtain ⟨U, hzU, hIso⟩ := hRank z
        exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
      let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
      let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ fZ)
      let πOver : YD ⟶ YZ := Over.homMk bundle.1.hom rfl
      let d : ℕ := n + r - 1
      ∃ (_ : SmoothOfRelativeDimension d YD.hom)
        (_ : T2Space (ComplexPoint YD)) (_ : SecondCountableTopology (ComplexPoint YD)),
        let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
        let TZ : TopCat.{0} := TopCat.of (ComplexPoint YZ)
        let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
        let p := invertibleSheafRationalHyperplane YD d bundle.2
        let HD : ℕ → Type := fun k ↦
          TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
        let HZ : ℕ → Type := fun k ↦
          TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
        ∀ (k : ℕ) (η : HD k),
          ∃ γ : (a : Fin r) →
              if h : 2 * a.val ≤ k then HZ (k - 2 * a.val) else PUnit,
            DirectSum.of HD k η =
              ∑ a : Fin r,
                if h : 2 * a.val ≤ k then
                  let γa : HZ (k - 2 * a.val) := Eq.mp (dite_eq_left h) (γ a)
                  (DirectSum.of HD 2 p) ^ a.val *
                    DirectSum.of HD (k - 2 * a.val)
                      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
                        (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * a.val)).hom γa)
                else 0

/-- Packing the folded surjective rest conclusion into the full projective bundle
surjectivity statement. -/
theorem exceptionalFiberSurjectiveRest_pack
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (h : ∃ (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r))),
      ExceptionalFiberSurjectiveRest X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank) :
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
      ∃ (_ : SmoothOfRelativeDimension d YD.hom)
        (_ : T2Space (ComplexPoint YD)) (_ : SecondCountableTopology (ComplexPoint YD)),
        let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
        let TZ : TopCat.{0} := TopCat.of (ComplexPoint YZ)
        let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
        let pZ : TD.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
          (cochainModelComparison ℤ TD 2).hom
            (algebraicLineBundleFirstChernClass YD d bundle.2)
        let p : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
          (integralCoefficientMap TD 2).hom pZ
        let HD : ℕ → Type := fun k ↦
          TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
        let HZ : ℕ → Type := fun k ↦
          TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
        ∀ (k : ℕ) (η : HD k),
          ∃ γ : (a : Fin r) →
              if h : 2 * a.val ≤ k then HZ (k - 2 * a.val) else PUnit,
            DirectSum.of HD k η =
              ∑ a : Fin r,
                if h : 2 * a.val ≤ k then
                  let γa : HZ (k - 2 * a.val) := Eq.mp (dite_eq_left h) (γ a)
                  (DirectSum.of HD 2 p) ^ a.val *
                    DirectSum.of HD (k - 2 * a.val)
                      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
                        (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * a.val)).hom γa)
                else 0 := by
  exact h

/-- Packing the normal bundle data together with the rest predicate into the full
exceptional fiber complex model spec. -/
theorem exceptionalFiberComplexModelSpec_of_rest
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj))
    (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)))
    (hRest : ExceptionalFiberModelRest X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank) :
    ExceptionalFiberComplexModelSpec X Z i n r fX fZ hcomp hr hXdim hZdim := by
  exact ⟨hN, hRank, hRest⟩

/-- Unfolding the folded surjective rest conclusion to its explicit bundle form. -/
theorem exceptionalFiberSurjectiveRest_ofBody
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)))
    (h : let bundle := projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun z => by
        obtain ⟨U, hzU, hIso⟩ := hRank z
        exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
      let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
      let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ fZ)
      let πOver : YD ⟶ YZ := Over.homMk bundle.1.hom rfl
      let d : ℕ := n + r - 1
      ∃ (_ : SmoothOfRelativeDimension d YD.hom)
        (_ : T2Space (ComplexPoint YD)) (_ : SecondCountableTopology (ComplexPoint YD)),
        let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
        let TZ : TopCat.{0} := TopCat.of (ComplexPoint YZ)
        let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
        let p := invertibleSheafRationalHyperplane YD d bundle.2
        let HD : ℕ → Type := fun k ↦
          TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
        let HZ : ℕ → Type := fun k ↦
          TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
        ∀ (k : ℕ) (η : HD k),
          ∃ γ : (a : Fin r) →
              if h : 2 * a.val ≤ k then HZ (k - 2 * a.val) else PUnit,
            DirectSum.of HD k η =
              ∑ a : Fin r,
                if h : 2 * a.val ≤ k then
                  let γa : HZ (k - 2 * a.val) := Eq.mp (dite_eq_left h) (γ a)
                  (DirectSum.of HD 2 p) ^ a.val *
                    DirectSum.of HD (k - 2 * a.val)
                      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
                        (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * a.val)).hom γa)
                else 0) :
    ExceptionalFiberSurjectiveRest X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank := by
  exact h

end HodgeAtoms
