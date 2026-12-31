module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child4
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Hironaka.Scheme.ProjectiveBundle.Proper

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Exceptional homology pushforward vanishing: for `ℓ < r - 1`, pushing forward
along `φ ∘ j` the cap product of `p^ℓ ∪ π^* c_Z,m` with the fundamental class of
the exceptional divisor gives zero, because after cap associativity and cap
naturality for `π` the class factors through a homology class on the center in
degree `2(n - 1) - 2ℓ`, which exceeds the real dimension `2(n - r)` of the center
complex points. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child6.exceptional_pushforward_vanishing"]
theorem exceptionalHomologyPushforwardVanishing
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [SmoothOfRelativeDimension n fX]
    [IsGrothendieckProjective fX]
    (I : X.IdealSheafData)
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    {ιZ : Type} (degZ : ιZ → ℕ)
    (cZ : (m : ιZ) → (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degZ m))
    [hT2D : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))]
    [hCompactD : CompactSpace (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))]
    [chartD : ChartedSpace (Fin (2 * (n - 1)) → ℝ) (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))]
    (hSCD : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (oD : TauCeti.HomologicalOrientation (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))
      (Fin (2 * (n - 1)) → ℝ) (2 * (n - 1))) :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    let φOver : YB ⟶ YX := Over.homMk I.blowUpπ rfl
    let jOver : YD ⟶ YB :=
      Over.homMk I.exceptionalDivisor.subschemeι (by
        dsimp [YB, YD])
    let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (I.comapIso I.blowUpπ).hom ≫ CategoryTheory.Limits.pullback.snd I.blowUpπ I.subschemeι
    let πOver : YD ⟶ YZ := Over.homMk πSch (by
      dsimp [YZ, YD]
      have hπ : πSch ≫ I.subschemeι =
          I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
        simp [πSch, Scheme.IdealSheafData.exceptionalDivisor]
      calc
        πSch ≫ (I.subschemeι ≫ fX) = (πSch ≫ I.subschemeι) ≫ fX := (Category.assoc _ _ _).symm
        _ = (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ) ≫ fX := by rw [hπ]
        _ = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX := rfl)
    let TX := TopCat.of (ComplexPoint YX)
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let TB := TopCat.of (ComplexPoint YB)
    let φTop : TB ⟶ TX := TopCat.ofHom (Point.continuousMap φOver)
    let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let p : TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      ordinaryExceptionalHyperplaneClass fX n r I hrn hT2D hSCD
    let pPow : (k : ℕ) → TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k) :=
      (singularCohomologyCupPower TD p).1
    ∀ (ℓ : Fin (r - 1)) (m : ιZ) (hdeg : 2 * ℓ.val + degZ m ≤ 2 * (n - 1)),
      homologyMap ℂ (2 * (n - 1) - (2 * ℓ.val + degZ m)) (jTop ≫ φTop)
        ((complexCoefficientCap TD (2 * ℓ.val + degZ m)
          (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1)) (Nat.add_sub_cancel' hdeg)
          (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
            (2 * ℓ.val) (degZ m) (2 * ℓ.val + degZ m) rfl (pPow ℓ.val)
            (TopCat.singularCohomologyMap πTop (degZ m) (cZ m)))).hom
          (coefficientFundamentalClass ℂ (2 * (n - 1)) (ComplexPoint YD) oD)) = 0 := by
  intro YX YZ YD YB φOver jOver πSch πOver TX TZ TD TB φTop jTop πTop p pPow ℓ m hdeg
  have hℓ : ℓ.val < r - 1 := ℓ.isLt
  have haN : 2 * ℓ.val ≤ 2 * (n - 1) := by omega
  have hmid : 2 * (n - r) < 2 * (n - 1) - 2 * ℓ.val := by omega
  have hmidEq : degZ m + (2 * (n - 1) - (2 * ℓ.val + degZ m)) =
      2 * (n - 1) - 2 * ℓ.val := by omega
  have haEq : 2 * ℓ.val + (2 * (n - 1) - 2 * ℓ.val) = 2 * (n - 1) := by omega
  -- The center complex points are a complex manifold of real dimension `2 * (n - r)`.
  haveI : SmoothOfRelativeDimension (n - r) YZ.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX))
  haveI : ChartedSpace (Fin (n - r) → ℂ) (ComplexPoint YZ) := inferInstance
  haveI : IsSeparated YZ.hom :=
    inferInstanceAs (IsSeparated (I.subschemeι ≫ fX))
  haveI : T2Space (ComplexPoint YZ) := separated_analytic_points_t2 YZ
  have hfin : Module.finrank ℝ (Fin (n - r) → ℂ) = 2 * (n - r) := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  have hzeroObj : CategoryTheory.Limits.IsZero
      (((singularHomologyFunctor (ModuleCat ℂ) (2 * (n - 1) - 2 * ℓ.val)).obj
        (ModuleCat.of ℂ ℂ)).obj TZ) :=
    TauCeti.isZero_singularHomology_of_lt (ModuleCat.of ℂ ℂ) hfin hmid
  have hz0all : ∀ z : Homology ℂ TZ (2 * (n - 1) - 2 * ℓ.val), z = 0 := by
    intro z
    haveI : Subsingleton (Homology ℂ TZ (2 * (n - 1) - 2 * ℓ.val)) :=
      ModuleCat.subsingleton_of_isZero hzeroObj
    exact Subsingleton.elim z 0
  set αc := pPow ℓ.val with hαc
  set βc := TopCat.singularCohomologyMap πTop (degZ m) (cZ m) with hβc
  set γc := TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
    (2 * ℓ.val) (degZ m) (2 * ℓ.val + degZ m) rfl αc βc with hγc
  set Dfund := coefficientFundamentalClass ℂ (2 * (n - 1)) (ComplexPoint YD) oD with hDfund
  set y0 := (complexCoefficientCap TD (2 * ℓ.val) (2 * (n - 1) - 2 * ℓ.val)
    (2 * (n - 1)) haEq αc).hom Dfund with hy0
  set z0 := homologyMap ℂ (2 * (n - 1) - 2 * ℓ.val) πTop y0 with hz0def
  have hz0eq : z0 = 0 := hz0all z0
  -- Cap--cup associativity at the complex-coefficient caps used here.
  have assoc : ∀ (Y : TopCat.{0}) {p q r m n : ℕ} (hp : p + m = n) (hq : q + r = m)
      (α' : Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p)
      (β' : Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
      Y.singularCap ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          p m n hp α' ≫
        Y.singularCap ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          q r m hq β' =
      Y.singularCap ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          (p + q) r n (by omega)
          (Y.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
            p q (p + q) rfl α' β') := by
    intro Y p q r m n hp hq α' β'
    have h := TopCat.singularCap_assoc Y ℂ hp hq α' β'
    rwa [← MonoidalCategory.unitors_equal] at h
  have hassoc : (complexCoefficientCap TD (degZ m)
        (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1) - 2 * ℓ.val) hmidEq βc).hom y0 =
      (complexCoefficientCap TD (2 * ℓ.val + degZ m)
        (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1))
        (Nat.add_sub_cancel' hdeg) γc).hom Dfund := by
    have h := ConcreteCategory.congr_hom (assoc TD haEq hmidEq αc βc) Dfund
    exact h
  have hnat : homologyMap ℂ (2 * (n - 1) - (2 * ℓ.val + degZ m)) πTop
        ((complexCoefficientCap TD (degZ m)
          (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1) - 2 * ℓ.val) hmidEq βc).hom y0) =
      (complexCoefficientCap TZ (degZ m)
        (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1) - 2 * ℓ.val) hmidEq (cZ m)).hom z0 := by
    have h := ConcreteCategory.congr_hom
      (TopCat.singularCap_naturality πTop ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
        ((λ_ (ModuleCat.of ℂ ℂ)).hom) (degZ m)
        (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1) - 2 * ℓ.val) hmidEq (cZ m)) y0
    exact h
  -- Factor `jTop ≫ φTop` through `πTop` and the center inclusion.
  let iOver : YZ ⟶ YX := Over.homMk I.subschemeι rfl
  let iTop : TZ ⟶ TX := TopCat.ofHom (Point.continuousMap iOver)
  have hπSch : πSch ≫ I.subschemeι =
      I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
    simp [πSch, Scheme.IdealSheafData.exceptionalDivisor]
  have hOver : jOver ≫ φOver = πOver ≫ iOver := by
    ext
    exact hπSch.symm
  have hfact : jTop ≫ φTop = πTop ≫ iTop := by
    apply ConcreteCategory.hom_ext
    intro pt
    show Point.map φOver (Point.map jOver pt) = Point.map iOver (Point.map πOver pt)
    rw [← Point.map_comp_apply, ← Point.map_comp_apply, hOver]
  have hinner : homologyMap ℂ (2 * (n - 1) - (2 * ℓ.val + degZ m)) πTop
        ((complexCoefficientCap TD (2 * ℓ.val + degZ m)
          (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1))
          (Nat.add_sub_cancel' hdeg) γc).hom Dfund) =
      (complexCoefficientCap TZ (degZ m)
        (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1) - 2 * ℓ.val) hmidEq (cZ m)).hom z0 := by
    rw [← hassoc]
    exact hnat
  calc homologyMap ℂ (2 * (n - 1) - (2 * ℓ.val + degZ m)) (jTop ≫ φTop)
        ((complexCoefficientCap TD (2 * ℓ.val + degZ m)
          (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1))
          (Nat.add_sub_cancel' hdeg) γc).hom Dfund)
      = homologyMap ℂ (2 * (n - 1) - (2 * ℓ.val + degZ m)) iTop
          (homologyMap ℂ (2 * (n - 1) - (2 * ℓ.val + degZ m)) πTop
            ((complexCoefficientCap TD (2 * ℓ.val + degZ m)
              (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1))
              (Nat.add_sub_cancel' hdeg) γc).hom Dfund)) := by
        rw [hfact]
        exact LinearMap.congr_fun (homologyMap_comp ℂ
          (2 * (n - 1) - (2 * ℓ.val + degZ m)) πTop iTop) _
    _ = homologyMap ℂ (2 * (n - 1) - (2 * ℓ.val + degZ m)) iTop
          ((complexCoefficientCap TZ (degZ m)
            (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1) - 2 * ℓ.val)
            hmidEq (cZ m)).hom z0) := congrArg _ hinner
    _ = homologyMap ℂ (2 * (n - 1) - (2 * ℓ.val + degZ m)) iTop
          ((complexCoefficientCap TZ (degZ m)
            (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1) - 2 * ℓ.val)
            hmidEq (cZ m)).hom 0) := by rw [hz0eq]
    _ = 0 := by simp

end HodgeAtoms
