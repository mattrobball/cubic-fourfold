module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import HodgeConjecture.Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
public import Hironaka.AnalyticSpace.KSpace

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

local notation "P1" => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ))
local notation "p1Base" => ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

set_option maxHeartbeats 800000 in
/-- Full native `ℙ¹` numerical statement on the existing one-cycle group and numerical quotient.
The unique height-one generic point is the canonical curve basis; its actual native `O(1)` has
degree one, the common line-bundle degree kernel vanishes, the existing quotient is `ℤ` with that
curve sent to one, and the existing effective numerical classes map exactly to `ℕ` inside `ℤ`.
The line bundle is the degree-one local-fraction sheaf pulled back from the actual `Proj` in
HodgeConjecture's base-change definition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example"]
theorem projectiveLineNumericalStatement :
    ∃ hGeom : AlgebraicGeometry.IsIntegral P1 ∧ Smooth p1Base ∧ IsProjective p1Base ∧ ConnectedSpace P1,
      letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) :=
        MvPolynomial.gradedAlgebra
      let V : AlgebraicGeometry.SmoothProjectiveComplexVariety :=
        { scheme := P1
          isIntegral := hGeom.1
          structureMap := p1Base
          smooth := hGeom.2.1
          projective := hGeom.2.2.1 }
      ∃ hcompact : CompactSpace P1,
      letI : CompactSpace P1 := hcompact
      ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf P1,
              Nonempty
                (L.obj ≅
                  (Scheme.Modules.pullback
                    (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
                      (terminal.from
                        (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
                    (Proj.twistingSheaf
                      (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)) ∧
              (∃! x : P1, Order.height x = 1) ∧
              (∀ x : {x : P1 // Order.height x = 1},
                (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L)
                  ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence P1).symm
                    (Finsupp.single x 1)) = 1) ∧
              (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf P1,
                (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap M).ker) = ⊥ ∧
              (∃ eQ :
                  (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup P1 ⧸
                    (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf P1,
                      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap M).ker)) ≃+ ℤ,
                (∀ z : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup P1,
                  eQ (QuotientAddGroup.mk'
                    (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf P1,
                      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap M).ker) z) =
                    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L) z) ∧
                (∀ x : {x : P1 // Order.height x = 1},
                  eQ (QuotientAddGroup.mk'
                    (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf P1,
                      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap M).ker)
                    ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence P1).symm
                      (Finsupp.single x 1))) = 1) ∧
                (∀ z :
                    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup P1 ⧸
                      (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf P1,
                        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap M).ker),
                  z ∈ HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses V.structureMap ↔
                    ∃ n : ℕ, eQ z = n)) := by
  classical
  have hIrr :
      HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≠ ⊥ := by
    intro hbot
    have hX : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ∈
        HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _
        (show (0 : ℕ) < 1 by decide)
        (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2))
    rw [hbot] at hX
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (Ideal.mem_bot.mp hX)
  have hInt : AlgebraicGeometry.IsIntegral P1 := by
    have : AlgebraicGeometry.IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) :=
      Proj.isIntegral_of_isDomain _ hIrr
    let R := ULift.{0, 0} ℤ
    let a : R →+* ℂ := RingHom.comp (Int.castRingHom ℂ) (ULift.ringEquiv.toRingHom)
    let hR : IsTerminal (Spec (.of R)) := specULiftZIsTerminal
    let t : Spec (.of R) ≅ ⊤_ Scheme := hR.uniqueUpToIso terminalIsTerminal
    let h := @Proj.isPullback_projMap (Fin 2) R _ ℂ _ a.toAlgebra
    let h' := h.of_iso
      (P' := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))
      (X' := Spec (.of ℂ))
      (Y' := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))
      (Z' := ⊤_ Scheme)
      (fst' := Proj.projToSpec (Fin 2) ℂ)
      (snd' := @Proj.projMap (Fin 2) R _ ℂ _ a.toAlgebra)
      (f' := terminal.from (Spec (.of ℂ)))
      (g' := terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R)))
      (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)))
      (Iso.refl (Spec (.of ℂ)))
      (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))) t
      (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)
    exact @IsIntegral.of_isIso
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) P1
      (Proj.isIntegral_of_isDomain _ hIrr)
      h'.isoPullback.hom h'.isoPullback.isIso_hom
  have : SmoothOfRelativeDimension 1 p1Base :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  have hSmooth : Smooth p1Base :=
    SmoothOfRelativeDimension.smooth (n := 1) (f := p1Base)
  have hProj : IsProjective p1Base :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P1
        immersion_toBase := Category.id_comp _ }⟩⟩
  have hConn : ConnectedSpace P1 := HodgeAtoms.projective_line_connected
  have hGeom : AlgebraicGeometry.IsIntegral P1 ∧ Smooth p1Base ∧ IsProjective p1Base ∧ ConnectedSpace P1 :=
    ⟨hInt, hSmooth, hProj, hConn⟩
  refine ⟨hGeom, ?_⟩
  have hcompact : CompactSpace P1 := by
    have : IsProjective (Over.mk p1Base).hom := hProj
    exact (isNoetherian_of_isProjective (Over.mk p1Base)).toCompactSpace
  have hUnique : ∃! x : P1, Order.height x = 1 := by
    have : AlgebraicGeometry.IsIntegral P1 := hInt
    have : SmoothOfRelativeDimension 1 p1Base :=
      HodgeAtoms.projective_space_smooth_relative_dimension 1
    have hdim : topologicalKrullDim P1 = 1 :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension p1Base
    have hkrull : Order.krullDim P1 = 1 := by
      rw [← topologicalKrullDim_eq_krullDim P1, hdim]
    let _ : OrderTop P1 :=
      { top := genericPoint P1
        le_top := fun x => genericPoint_specializes x }
    have hη : Order.height (genericPoint P1) = 1 := by
      have hcoe : (Order.height (⊤ : P1) : WithBot ℕ∞) = Order.krullDim P1 :=
        Order.height_top_eq_krullDim
      rw [hkrull] at hcoe
      exact WithBot.coe_injective (show (Order.height (⊤ : P1) : WithBot ℕ∞) = (1 : ℕ) by
        simpa using hcoe)
    refine ExistsUnique.intro (genericPoint P1) hη ?_
    intro y hy
    by_contra hne
    have hspec : genericPoint P1 ⤳ y := genericPoint_specializes y
    have hnot : ¬ y ⤳ genericPoint P1 := fun h =>
      hne ((Specializes.antisymm hspec h).eq.symm)
    have hlt : y < genericPoint P1 := ⟨hspec, hnot⟩
    have hltH : Order.height y < Order.height (genericPoint P1) :=
      Order.height_strictMono hlt (by simp [hy])
    exact ne_of_lt hltH (by simp [hy, hη])
  have hDegree :
      ∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf P1)
        (hL : Nonempty
          (L.obj ≅
            (Scheme.Modules.pullback
              (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
                (terminal.from
                  (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
              (Proj.twistingSheaf
                (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1))),
        ∀ x : {x : P1 // Order.height x = 1},
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
              p1Base L)
            ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence P1).symm
              (Finsupp.single x 1)) = 1 := by
    intro L _hL x
    classical
    let Vdeg : AlgebraicGeometry.SmoothProjectiveComplexVariety :=
      { scheme := P1
        isIntegral := hGeom.1
        structureMap := p1Base
        smooth := hGeom.2.1
        projective := hGeom.2.2.1 }
    let ι := {y : Vdeg.scheme // Order.height y = 1}
    let rep : ∀ y : ι,
        ∃ (C : Scheme.{0}) (_ : C.Over (Spec (.of ℂ))) (_ : C.IsCurveOver ℂ)
          (i : C ⟶ Vdeg.scheme),
          IsClosedImmersion i ∧ i ≫ Vdeg.structureMap = (C ↘ Spec (.of ℂ)) ∧
            i.base (genericPoint C) = y.1 :=
      fun y => exists_integral_curve_representative Vdeg.structureMap y.1 y.2
    let degree : ι → ℤ := fun y => by
      let C : Scheme.{0} := Classical.choose (rep y)
      letI : C.Over (Spec (.of ℂ)) := Classical.choose (Classical.choose_spec (rep y))
      let i : C ⟶ Vdeg.scheme := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (rep y))))
      exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)
    have hval :
        oneCyclePairing Vdeg.structureMap L
          ((curveEquivalence P1).symm (Finsupp.single x 1)) = degree x := by
      simp [oneCyclePairing_eq, degree]
      rw [LinearEquiv.apply_symm_apply]
      rw [Finsupp.toFreeAddCommGroup_single, one_zsmul, FreeAddCommGroup.lift_apply_of]
    rw [hval]
    let C : Scheme.{0} := Classical.choose (rep x)
    let hOC : C.Over (Spec (.of ℂ)) := Classical.choose (Classical.choose_spec (rep x))
    have hCC : C.IsCurveOver ℂ :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (rep x)))
    let i : C ⟶ P1 := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep x))))
    obtain ⟨himm, hcomm, hpt⟩ := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep x))))
    have : IsClosedImmersion i := himm
    have : AlgebraicGeometry.IsIntegral P1 := hGeom.1
    have : SmoothOfRelativeDimension 1 p1Base :=
      HodgeAtoms.projective_space_smooth_relative_dimension 1
    have hdim : topologicalKrullDim P1 = 1 :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension p1Base
    have hkrull : Order.krullDim P1 = 1 := by
      rw [← topologicalKrullDim_eq_krullDim P1, hdim]
    let _ : OrderTop P1 :=
      { top := genericPoint P1
        le_top := fun y => genericPoint_specializes y }
    have hη : Order.height (genericPoint P1) = 1 := by
      have hcoe : (Order.height (⊤ : P1) : WithBot ℕ∞) = Order.krullDim P1 :=
        Order.height_top_eq_krullDim
      rw [hkrull] at hcoe
      exact WithBot.coe_injective (show (Order.height (⊤ : P1) : WithBot ℕ∞) = (1 : ℕ) by
        simpa using hcoe)
    have hx : x.1 = genericPoint P1 := hUnique.unique x.2 hη
    have : Surjective i := by
      refine ⟨fun z => ?_⟩
      have hclosed : IsClosed (Set.range i.base) := i.isClosedEmbedding.isClosed_range
      have hmem : genericPoint P1 ∈ Set.range i.base := ⟨genericPoint C, by rw [hpt, hx]⟩
      have : Set.range i.base = Set.univ := by
        apply Set.eq_univ_of_univ_subset
        rw [← genericPoint_closure P1]
        exact hclosed.closure_subset_iff.2 (by simpa using hmem)
      exact (this ▸ Set.mem_univ z : z ∈ Set.range i.base)
    have : IsIso i := isIso_of_isClosedImmersion_of_surjective i
    have hsepSpec : IsSeparated (terminal.from (Spec (.of ℂ))) := by
      let t := specULiftZIsTerminal
      let ιt : Spec (.of (ULift ℤ)) ≅ ⊤_ Scheme := t.uniqueUpToIso terminalIsTerminal
      have hmap : t.from (Spec (.of ℂ)) =
          Spec.map (CommRingCat.isInitial.to (.of ℂ)) := t.hom_ext _ _
      have hsepMap : IsSeparated (t.from (Spec (.of ℂ))) := by
        rw [hmap]
        infer_instance
      have hfac : t.from (Spec (.of ℂ)) ≫ ιt.hom = terminal.from (Spec (.of ℂ)) :=
        terminalIsTerminal.hom_ext _ _
      rw [← hfac]
      exact inferInstance
    have : IsProjective p1Base := hProj
    have : IsSeparated p1Base := inferInstance
    have : IsSeparated (terminal.from P1) := by
      have : IsSeparated (terminal.from (Spec (.of ℂ))) := hsepSpec
      rw [← terminal.comp_from p1Base]
      infer_instance
    have : IsAffineHom (pullback.diagonal (terminal.from P1)) := inferInstance
    have : CompactSpace P1 := hcompact
    have he : i ≫ (P1 ↘ Spec (.of ℂ)) = C ↘ Spec (.of ℂ) := by
      change i ≫ p1Base = C ↘ Spec (.of ℂ)
      exact hcomm
    have hclass :=
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso
        (k := ℂ) i he (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at hclass
    change TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) = 1
    exact hclass.trans (projectiveLineCanonicalO1EulerDegree L _hL)
  let V0 : AlgebraicGeometry.SmoothProjectiveComplexVariety :=
    { scheme := P1
      isIntegral := hGeom.1
      structureMap := p1Base
      smooth := hGeom.2.1
      projective := hGeom.2.2.1 }
  let Pairing :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V0.structureMap
  let CurveEquiv :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence
  let OneGroup :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup
  let Effective :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses V0.structureMap
  refine ⟨hcompact, ?_⟩
  have : CompactSpace P1 := hcompact
  let 𝒜Z := MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
  have hadjoin :
      Algebra.adjoin (𝒜Z 0)
        (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) (ULift.{0} ℤ))) = ⊤ := by
    rw [eq_top_iff]
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C r =>
      exact Subalgebra.algebraMap_mem _
        (⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩ : 𝒜Z 0)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p k hp => exact mul_mem hp (Algebra.subset_adjoin ⟨k, rfl⟩)
  have hcover : ⨆ i : Fin 2, Proj.basicOpen 𝒜Z (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' 𝒜Z (fun i : Fin 2 => MvPolynomial.X i)
      (fun i => ⟨1, MvPolynomial.isHomogeneous_X _ i⟩) hadjoin
  have hInvZ : TauCeti.SheafOfModules.IsInvertible
      (R := (Proj 𝒜Z).ringCatSheaf) (Proj.twistingSheaf 𝒜Z 1) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun i : Fin 2 => MvPolynomial.X i)
      (fun i => MvPolynomial.isHomogeneous_X _ i) hcover 1
  let sndMap : P1 ⟶ Proj 𝒜Z :=
    pullback.snd (terminal.from (Spec (CommRingCat.of ℂ))) (terminal.from (Proj 𝒜Z))
  let M := (Scheme.Modules.pullback sndMap).obj (Proj.twistingSheaf 𝒜Z 1)
  have hInvM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P1 M :=
    @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback P1 (Proj 𝒜Z) sndMap
      (Proj.twistingSheaf 𝒜Z 1) hInvZ
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf P1 := ⟨M, hInvM⟩
  have hLiso : Nonempty (L.obj ≅ M) := ⟨Iso.refl _⟩
  have hdeg := hDegree L hLiso
  obtain ⟨η0, hη0⟩ := hUnique.exists
  let ι := {x : P1 // Order.height x = 1}
  let η : ι := ⟨η0, hη0⟩
  let eCoeff : (ι →₀ ℤ) ≃+ ℤ :=
    { toFun := fun f => f η
      invFun := fun n => Finsupp.single η n
      left_inv := fun f => by
        apply Finsupp.ext
        intro x
        have hx : x = η := Subtype.ext (hUnique.unique x.2 η.2)
        rw [hx, Finsupp.single_eq_same]
      right_inv := fun n => by simp
      map_add' := fun a b => by simp }
  let eG : OneGroup P1 ≃+ ℤ := (CurveEquiv P1).toAddEquiv.trans eCoeff
  let g : OneGroup P1 := (CurveEquiv P1).symm (Finsupp.single η 1)
  have hg : Pairing L g = 1 := hdeg η
  have heGg : eG g = 1 := by
    simp only [eG, g, AddEquiv.trans_apply]
    rw [LinearEquiv.coe_toAddEquiv]
    rw [LinearEquiv.coe_addEquiv_apply]
    rw [LinearEquiv.apply_symm_apply]
    dsimp [eCoeff]
    exact Finsupp.single_eq_same
  have hpair : ∀ z : OneGroup P1, Pairing L z = eG z := by
    intro z
    have hz : eG z • g = z := by
      apply eG.injective
      rw [map_zsmul, heGg, zsmul_one, Int.cast_id]
    calc
      Pairing L z = Pairing L (eG z • g) := by rw [hz]
      _ = eG z • Pairing L g := map_zsmul _ _ _
      _ = eG z • (1 : ℤ) := by rw [hg]
      _ = eG z := by rw [zsmul_one, Int.cast_id]
  let K : AddSubgroup (OneGroup P1) :=
    ⨅ N : TauCeti.AlgebraicGeometry.InvertibleSheaf P1, (Pairing N).ker
  have hKerL : (Pairing L).ker = ⊥ := by
    ext z
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
    constructor
    · intro hz
      apply eG.injective
      rw [← hpair, hz, map_zero]
    · rintro rfl
      simp
  have hKbot : K = ⊥ := by
    apply le_antisymm
    · exact (iInf_le (fun N => (Pairing N).ker) L).trans (le_of_eq hKerL)
    · exact bot_le
  let φ : OneGroup P1 →+ ℤ := eG.toAddMonoidHom
  have hφK : ∀ z ∈ K, φ z = 0 := by
    intro z hz
    have hz0 : z = 0 := by
      simpa [hKbot] using hz
    simp [hz0, φ]
  let ψ : OneGroup P1 ⧸ K →+ ℤ := QuotientAddGroup.lift K φ hφK
  have hψ : ∀ z : OneGroup P1, ψ (QuotientAddGroup.mk' K z) = eG z := by
    intro z
    simp [ψ, φ]
  have hbij : Function.Bijective ψ := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective K b
      apply QuotientAddGroup.eq.mpr
      have hxy : eG (x - y) = 0 := by
        rw [map_sub, ← hψ x, ← hψ y, hab, sub_self]
      have hsub : x - y = 0 := eG.injective (hxy.trans eG.map_zero.symm)
      rw [hKbot, AddSubgroup.mem_bot]
      have hxy : x = y := sub_eq_zero.mp hsub
      rw [hxy, neg_add_cancel]
    · intro n
      refine ⟨QuotientAddGroup.mk' K (eG.symm n), ?_⟩
      rw [hψ, AddEquiv.apply_symm_apply]
  let eQ : OneGroup P1 ⧸ K ≃+ ℤ := AddEquiv.ofBijective ψ hbij
  have heQ : ∀ z : OneGroup P1, eQ (QuotientAddGroup.mk' K z) = Pairing L z := by
    intro z
    rw [AddEquiv.ofBijective_apply, hψ, hpair]
  have hbasis : ∀ x : ι, (CurveEquiv P1).symm (Finsupp.single x 1) = g := by
    intro x
    have hx : x = η := Subtype.ext (hUnique.unique x.2 η.2)
    simp [hx, g]
  refine ⟨L, hLiso, hUnique, hdeg, hKbot, eQ, heQ, ?_, ?_⟩
  · intro x
    rw [heQ, hbasis, hg]
  · intro z
    have hQg : eQ (QuotientAddGroup.mk' K g) = 1 := by
      rw [heQ, hg]
    have hclosure :
        z ∈ Effective ↔ z ∈ AddSubmonoid.closure {QuotientAddGroup.mk' K g} := by
      simp only [Effective]
      rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses_eq]
      rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClassesOverField_def]
      refine Iff.of_eq (congrArg (fun s => z ∈ AddSubmonoid.closure s) ?_)
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        change QuotientAddGroup.mk' K ((CurveEquiv P1).symm (Finsupp.single _ 1)) =
          QuotientAddGroup.mk' K g
        rw [hbasis]
      · rintro rfl
        exact ⟨⟨η.val, TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr
          ⟨1, η.property, rfl⟩⟩, rfl⟩
    rw [hclosure, AddSubmonoid.mem_closure_singleton]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← hn, map_nsmul, hQg, nsmul_one]
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      apply eQ.injective
      rw [hn, map_nsmul, hQg, nsmul_one]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid

end
