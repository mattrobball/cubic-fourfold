module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import Hironaka.AnalyticSpace.KSpace
import Oka.AlgebraicGeometry.Modules.AffineVanishing
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "P1" => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ))
local notation "p1Base" => ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- Let `C` be a scheme over `ℂ` identified with the complex projective line, mapping through a
scheme `Xs` to a scheme `P5` carrying an invertible sheaf `OP5`, whose pullback to `C` is the
pullback of the native `O(1)`. Then `C` is an integral proper curve, the pullback of `OP5` has
Euler characteristic 2 against 1 for the structure sheaf, hence degree 1, and the transported
bundle pairs to 1 with the fundamental 1-cycle of the projective line, whose numerical class is
effective. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.numerics"]
theorem lineDegreeNumerics
    {C Xs P5 : Scheme.{0}} (sC : C ⟶ Spec (CommRingCat.of ℂ))
    (eP1 : C ≅ P1) (heP1 : eP1.hom ≫ p1Base = sC)
    (jX : C ⟶ Xs) (incX : Xs ⟶ P5) (j : C ⟶ P5) (hj : jX ≫ incX = j)
    (OP5 : P5.Modules)
    (hOP5 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P5 OP5)
    (hO : Nonempty ((Scheme.Modules.pullback j).obj OP5 ≅
      (Scheme.Modules.pullback eP1.hom).obj
        ((Scheme.Modules.pullback
          (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
            (terminal.from (Proj (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
          (Proj.twistingSheaf (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)))) :
    let OX : Xs.Modules := (Scheme.Modules.pullback incX).obj OP5
    @Scheme.IsCurveOver C ℂ _ ⟨sC⟩ ∧
    let OL : C.Modules := (Scheme.Modules.pullback j).obj OP5
    let nativeO1 : (P1).Modules :=
      (Scheme.Modules.pullback
        (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from
            (Proj (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
        (Proj.twistingSheaf (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)
    Nonempty (OL ≅ (Scheme.Modules.pullback jX).obj OX) ∧
    Nonempty (OL ≅ (Scheme.Modules.pullback eP1.hom).obj nativeO1) ∧
    ∃ (OXInv : TauCeti.AlgebraicGeometry.InvertibleSheaf Xs)
      (OLInv : TauCeti.AlgebraicGeometry.InvertibleSheaf C),
      Nonempty (OXInv.obj ≅ OX) ∧
      Nonempty (OLInv.obj ≅ OL) ∧
      letI : C.Over (Spec (CommRingCat.of ℂ)) := ⟨sC⟩
      letI : (P1).Over (Spec (CommRingCat.of ℂ)) := ⟨p1Base⟩
      let transported :=
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback eP1.inv).obj OLInv
      Scheme.Modules.eulerCharBelow ℂ P1 nativeO1 2 = 2 ∧
      Scheme.Modules.eulerCharBelow ℂ P1
        (SheafOfModules.unit (P1).ringCatSheaf) 2 = 1 ∧
      Scheme.Modules.eulerCharBelow ℂ C OL 2 = 2 ∧
      Scheme.Modules.eulerCharBelow ℂ C
        (SheafOfModules.unit C.ringCatSheaf) 2 = 1 ∧
      (2 : ℤ) - 1 = 1 ∧
      OLInv.eulerDegree ℂ =
        Scheme.Modules.eulerCharBelow ℂ C OL 2 -
          Scheme.Modules.eulerCharBelow ℂ C
            (SheafOfModules.unit C.ringCatSheaf) 2 ∧
      OLInv.eulerDegree ℂ = 1 ∧
      transported.eulerDegree ℂ = OLInv.eulerDegree ℂ ∧
      Nonempty (transported.obj ≅ nativeO1) ∧
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback jX
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk OXInv)) = 1 ∧
      ∃ hGeom : AlgebraicGeometry.IsIntegral P1 ∧ Smooth p1Base ∧ IsProjective p1Base ∧ ConnectedSpace P1,
        let V : SmoothProjectiveComplexVariety :=
          { scheme := P1
            isIntegral := hGeom.1
            structureMap := p1Base
            smooth := hGeom.2.1
            projective := hGeom.2.2.1 }
        ∃ hcompact : CompactSpace P1,
          letI : CompactSpace P1 := hcompact
          letI : AlgebraicGeometry.IsIntegral P1 := hGeom.1
          let η : P1 := genericPoint P1
          let ηL : C := eP1.inv.base η
          IsGenericPoint η Set.univ ∧
          IsGenericPoint ηL Set.univ ∧
          (∀ x : P1, IsClosed ({x} : Set P1) → Order.height x = 0) ∧
          (∀ x : C, IsClosed ({x} : Set C) → Order.height x = 0) ∧
          ∃ hη : Order.height η = 1,
            let fund :=
              (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence
                  P1).symm
                (Finsupp.single ⟨η, hη⟩ 1)
            fund.1 η = 1 ∧
            (∀ x : P1, x ≠ η → fund.1 x = 0) ∧
            HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
                V.structureMap transported fund = transported.eulerDegree ℂ ∧
            transported.eulerDegree ℂ = OLInv.eulerDegree ℂ ∧
            transported.eulerDegree ℂ = 1 ∧
            HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
                V.structureMap transported fund = 1 ∧
            QuotientAddGroup.mk'
                (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf P1,
                  (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
                    V.structureMap M).ker)
                fund ∈
              HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses
                V.structureMap := by
  classical
  obtain ⟨hGeom, hcompact, L, hL, _, hPair, _, eQ, _, hQ, hEff⟩ :=
    projectiveLineNumericalStatement
  let _ : (P1).Over (Spec (CommRingCat.of ℂ)) := ⟨p1Base⟩
  let _ : C.Over (Spec (CommRingCat.of ℂ)) := ⟨sC⟩
  let _ : AlgebraicGeometry.IsIntegral P1 := hGeom.1
  let _ : IsProjective p1Base := hGeom.2.2.1
  let _ : CompactSpace P1 := hcompact
  have hDim : topologicalKrullDim P1 = 1 := by
    let _ : SmoothOfRelativeDimension 1 p1Base :=
      HodgeAtoms.projective_space_smooth_relative_dimension 1
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension p1Base
  have : Nonempty C := ⟨eP1.inv (genericPoint P1)⟩
  have hCurve : C.IsCurveOver ℂ := by
    apply Scheme.isCurveOver_iff.mpr
    refine ⟨AlgebraicGeometry.isIntegral_of_isOpenImmersion eP1.hom, ?_, ?_⟩
    · change IsProper sC
      rw [← heP1]
      infer_instance
    · exact eP1.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans hDim
  let OPInv : TauCeti.AlgebraicGeometry.InvertibleSheaf P5 := ⟨OP5, hOP5⟩
  let OXInv := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback incX).obj OPInv
  let OLInv := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback jX).obj OXInv
  let OL := (Scheme.Modules.pullback j).obj OP5
  let nativeO1 : (P1).Modules :=
    (Scheme.Modules.pullback
      (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
        (terminal.from (Proj (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
      (Proj.twistingSheaf (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)
  let eComp : OL ≅ (Scheme.Modules.pullback jX).obj ((Scheme.Modules.pullback incX).obj OP5) :=
    eqToIso (congrArg (fun f ↦ (Scheme.Modules.pullback f).obj OP5) hj.symm) ≪≫
      (Scheme.Modules.pullbackComp jX incX).symm.app OP5
  have hOLInv : OLInv.obj ≅ OL := eComp.symm
  let transported := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback eP1.inv).obj OLInv
  have hi : eP1.inv ≫ sC = p1Base := by simp [← heP1]
  have hTransport : transported.obj ≅ nativeO1 :=
    (Scheme.Modules.pullback eP1.inv).mapIso (hOLInv ≪≫ hO.some) ≪≫
      (Scheme.Modules.pullbackComp eP1.inv eP1.hom).app nativeO1 ≪≫
      eqToIso (congrArg (fun f ↦ (Scheme.Modules.pullback f).obj nativeO1) eP1.inv_hom_id) ≪≫
      (Scheme.Modules.pullbackId P1).app nativeO1
  have hDegInv : transported.eulerDegree ℂ = OLInv.eulerDegree ℂ := by
    simpa only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] using
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso (k := ℂ)
        eP1.inv hi (TauCeti.AlgebraicGeometry.LineBundleClass.mk OLInv)
  have hDegT : transported.eulerDegree ℂ = 1 :=
    projectiveLineCanonicalO1EulerDegree
      transported ⟨hTransport⟩
  have hDegL : OLInv.eulerDegree ℂ = 1 := hDegInv.symm.trans hDegT
  have hχUnit : Scheme.Modules.eulerCharBelow ℂ P1
      (SheafOfModules.unit (P1).ringCatSheaf) 2 = 1 := by
    let _ : Algebra (ULift.{0} ℤ) ℂ :=
      ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra
    let hP := isPullback_projectiveLine_terminal ℂ
    let P := TauCeti.AlgebraicGeometry.projectiveLine ℂ
    let e : P ≅ P1 := hP.isoPullback
    have : e.hom.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hP.isoPullback_hom_fst⟩
    have hTriv : Scheme.Modules.eulerCharBelow ℂ P
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial P).obj 2 = 1 := by
      rw [Scheme.Modules.eulerCharBelow_two,
        TauCeti.AlgebraicGeometry.projectiveLine.finrank_cohomology_zero_trivial,
        Module.finrank_zero_of_subsingleton]
      norm_num
    calc
      _ = Scheme.Modules.eulerCharBelow ℂ P
          ((Scheme.Modules.pullback e.hom).obj (SheafOfModules.unit (P1).ringCatSheaf)) 2 :=
        (Scheme.Hom.eulerCharBelow_pullback_of_isIso e.hom ℂ _ 2).symm
      _ = Scheme.Modules.eulerCharBelow ℂ P (SheafOfModules.unit P.ringCatSheaf) 2 :=
        Scheme.Modules.eulerCharBelow_congr ℂ (Scheme.Modules.pullbackObjUnitIso e.hom) 2
      _ = Scheme.Modules.eulerCharBelow ℂ P
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial P).obj 2 := by
        rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial_obj]
        exact (Scheme.Modules.eulerCharBelow_congr ℂ (TauCeti.SheafOfModules.freePUnitIsoUnit _) 2).symm
      _ = 1 := hTriv
  have hχO1 : Scheme.Modules.eulerCharBelow ℂ P1 nativeO1 2 = 2 := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit,
      Scheme.Modules.eulerCharBelow_congr ℂ hTransport 2, hχUnit] at hDegT
    omega
  have : eP1.hom.IsOver (Spec (CommRingCat.of ℂ)) := ⟨heP1⟩
  have hχOL : Scheme.Modules.eulerCharBelow ℂ C OL 2 = 2 :=
    (Scheme.Modules.eulerCharBelow_congr ℂ hO.some 2).trans
      ((Scheme.Hom.eulerCharBelow_pullback_of_isIso eP1.hom ℂ nativeO1 2).trans hχO1)
  have hχCUnit : Scheme.Modules.eulerCharBelow ℂ C (SheafOfModules.unit C.ringCatSheaf) 2 = 1 :=
    (Scheme.Modules.eulerCharBelow_congr ℂ (Scheme.Modules.pullbackObjUnitIso eP1.hom).symm 2).trans
      ((Scheme.Hom.eulerCharBelow_pullback_of_isIso eP1.hom ℂ _ 2).trans hχUnit)
  refine ⟨hCurve, ⟨eComp⟩, hO, OXInv, OLInv, ⟨Iso.refl _⟩, ⟨hOLInv⟩,
    hχO1, hχUnit, hχOL, hχCUnit, by norm_num, ?_, hDegL, hDegInv, ⟨hTransport⟩, ?_, ?_⟩
  · rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit,
      Scheme.Modules.eulerCharBelow_congr ℂ hOLInv 2]
  · simpa only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] using hDegL
  · let η : P1 := genericPoint P1
    have hGen : IsGenericPoint η Set.univ := genericPoint_closure P1
    have hGenC : IsGenericPoint (eP1.inv.base η) Set.univ := by
      have h := hGen.image eP1.inv.continuous
      have hsurj : Function.Surjective eP1.inv.base := eP1.inv.homeomorph.surjective
      simpa [Set.image_univ, hsurj.range_eq] using h
    have hClosed (Y : Scheme.{0}) (x : Y) (hx : IsClosed ({x} : Set Y)) :
        Order.height x = 0 := by
      apply Order.height_eq_zero.mpr
      intro y hy
      have hyx : y ∈ closure ({x} : Set Y) := specializes_iff_mem_closure.mp hy
      rw [hx.closure_eq, Set.mem_singleton_iff] at hyx
      rw [hyx]
    have hη : Order.height η = 1 := by
      let _ : OrderTop (P1) := { top := η, le_top := genericPoint_specializes }
      have htop : (Order.height (⊤ : P1) : WithBot ℕ∞) = Order.krullDim P1 :=
        Order.height_top_eq_krullDim
      rw [← topologicalKrullDim_eq_krullDim P1, hDim] at htop
      change (Order.height η : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) at htop
      exact WithBot.coe_injective htop
    let xη : {x : P1 // Order.height x = 1} := ⟨η, hη⟩
    let fund := (curveEquivalence P1).symm (Finsupp.single xη 1)
    have hCoeff (x : P1) : fund.1 x = if x = η then 1 else 0 := by
      simp only [fund, curveEquivalence, LinearEquiv.symm_symm]
      erw [LinearEquiv.ofBijective_apply, Finsupp.lsum_single]
      change (Function.locallyFinsuppWithin.single η (1 : ℤ)) x = _
      rw [Function.locallyFinsuppWithin.single_apply]
    have hPairT : oneCyclePairing p1Base transported fund = 1 := by
      calc
        _ = oneCyclePairing p1Base L fund := by
          simp [fund, oneCyclePairing_eq]
          let rep := exists_integral_curve_representative p1Base η hη
          refine @TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr ℂ _
            (Classical.choose rep) (Classical.choose (Classical.choose_spec rep)) _ _ ?_
          exact (Scheme.Modules.pullback _).mapIso (hTransport ≪≫ hL.some.symm)
        _ = 1 := hPair xη
    refine ⟨hGeom, hcompact, hGen, hGenC, hClosed P1, hClosed C, hη, ?_, ?_,
      hPairT.trans hDegT.symm, hDegInv, hDegT, hPairT, ?_⟩
    · change fund.1 η = 1
      simp [hCoeff]
    · intro x hx
      change fund.1 x = 0
      rw [hCoeff]
      split
      · rename_i heq
        exact (hx heq).elim
      · rfl
    · exact (hEff _).2 ⟨1, hQ xη⟩

end HodgeAtoms
