module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.bundle_fiber_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.center_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.exceptional_line_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.scheme_fiber_power_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data.api
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
import Hironaka.AnalyticSpace.KSpace
import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Int.Range
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.GroupTheory.Finiteness
import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The exceptional hyperplane powers restrict nontrivially to every fiber. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero"]
theorem exceptional_power_basis_hyperplane_comparison_fiber_power_nonzero
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r)
    (hT2D : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSCD : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))) :
    let _hr := hr
    let _hcodim := hcodim
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let πOver : YD ⟶ YZ := masterExceptionalProj YX I
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let E := I.exceptionalDivisor
    let hInv : E.IsInvertible := Scheme.IdealSheafData.blowUp.isInvertible_comap_π I
    let hCart : E.IsEffectiveCartier :=
      (E.isEffectiveCartier_iff).2 (fun x => by
        obtain ⟨U, hxU, g, hg, hspan⟩ := hInv x
        refine ⟨U, hxU, g, ?_, hspan⟩
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro y hy
        exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
    let OmD := Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf hCart
    let OD := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual OmD
    let jSch := I.exceptionalDivisor.subschemeι
    let Om1 := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback jSch).obj OD
    let O1 := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual Om1
    let p : Cohomology ℚ TD 2 :=
      have : SmoothOfRelativeDimension (n - 1) YD.hom :=
        AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
      have : T2Space (ComplexPoint YD) := hT2D
      have : SecondCountableTopology (ComplexPoint YD) := hSCD
      (integralToRationalCohomology TD 2)
        (algebraicLineBundleFirstChernClass YD (n - 1) O1)
    let pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1)) :=
      fun t => Nat.rec
        (motive := fun t => Cohomology ℚ TD (2 * (t + 1)))
        p
        (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p)
        t
    ∀ z : TZ, ∀ l : Fin (r - 1),
      cohomologyMap ℚ (2 * (l.val + 1))
        (TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πTop.hom x = z}))
      (pPow l.val) ≠ 0 := by
  intro _ _ YX YZ YD πOver TZ TD πTop E hInv hCart OmD OD jSch Om1 O1 p pPow z l
  have hSX : Smooth fX := SmoothOfRelativeDimension.smooth n fX
  have hSZ : Smooth (I.subschemeι ≫ fX) := SmoothOfRelativeDimension.smooth (n - r) _
  obtain ⟨hXpure, hZpure, hcod⟩ := smooth_center_pure_dimensions_and_codimension fX n r I hrn
  obtain ⟨hN, hRank, hsm', hT2', hSC', hfib⟩ :=
    normalBundle_fiber_hyperplane_pow_ne_zero X I.subscheme I.subschemeι (n - r) r fX
      (I.subschemeι ≫ fX) rfl hr hXpure hZpure
  obtain ⟨e, he, hline⟩ := exceptional_line_identification I fX (I.subschemeι ≫ fX) rfl r hr hcod
    hCart hN hRank
  let N : I.subscheme.Modules := SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj
  let P := projectiveBundleOfLines I.subscheme N hN r (by omega) (fun z => by
    obtain ⟨U, hzU, hIso⟩ := hRank z
    exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
  let YP : Over (Spec (CommRingCat.of ℂ)) := Over.mk (P.1.hom ≫ I.subschemeι ≫ fX)
  let πP : YP ⟶ YZ := Over.homMk P.1.hom rfl
  have hw : e.hom ≫ YP.hom = YD.hom := by
    change e.hom ≫ P.1.hom ≫ I.subschemeι ≫ fX = _
    rw [← Category.assoc, he]
    exact Over.w πOver
  let eOver : YD ≅ YP := Over.isoMk e hw
  have hπOver : eOver.hom ≫ πP = πOver := by
    ext1
    exact he
  let TP : TopCat.{0} := TopCat.of (ComplexPoint YP)
  let πPTop : TP ⟶ TZ := TopCat.ofHom (Point.continuousMap πP)
  have hιP : πPTop.fiberι z =
      TopCat.ofHom (ContinuousMap.subtypeVal {x : TP | Point.continuousMap πP x = z}) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact TopCat.Hom.fiberι_apply πPTop z x
  have hιD : πTop.fiberι z =
      TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πTop.hom x = z}) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact TopCat.Hom.fiberι_apply πTop z x
  have hfib' :
      let F' : TopCat.{0} := πPTop.fiber z
      let H : ℕ → Type := fun k ↦
        F'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
      (DirectSum.of H 2 ((cochainModelComparison ℚ F' 2).hom
        (cohomologyMap ℚ 2 (πPTop.fiberι z)
          (integralToRationalCohomology TP 2
            (algebraicLineBundleFirstChernClass YP (n - r + r - 1) P.2))))) ^
        (l.val + 1) ≠ 0 := by
    dsimp only
    rw [hιP]
    exact hfib z (l.val + 1) (by omega)
  have hres := @firstChernClass_fiber_cupPower_ne_zero_of_iso YD YP YZ πOver πP eOver hπOver
    (n - 1) (n - r + r - 1)
    (AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn) hsm' hT2D hSCD hT2'
    hSC' P.2 O1 hline z r l hfib'
  dsimp only at hres
  rw [hιD, localTrivRationalCohomologyPowers_apply] at hres
  exact hres

end HodgeAtoms
