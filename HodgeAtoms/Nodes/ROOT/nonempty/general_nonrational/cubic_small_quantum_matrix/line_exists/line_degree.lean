module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.coordinate_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.cubic_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.line_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.numerics
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.quotient_embedding
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
public import Hironaka.AnalyticSpace.KSpace

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Let L ⊂ P^5_ℂ be a line, the closed subscheme cut out by four linearly independent linear
forms, and let X ⊂ P^5_ℂ be a cubic hypersurface containing L. Smoothness of X is not assumed.
Extend those four forms to a linear coordinate system x₀,…,x₅ so that L = V(x₂,x₃,x₄,x₅).
Then L = Proj ℂ[x₀,x₁] ≅ P^1_ℂ over Spec ℂ, hence is an integral closed curve. The restriction of
O_{P^5}(1) to L is O_{P^1}(1), so O_X(1)|_L ≅ O_{P^1}(1), and both isomorphisms commute with the
structure maps to Spec ℂ. Since χ(P^1, O(1)) = 2 and χ(P^1, O) = 1, the line-bundle degree
deg(O_X(1)|_L) = χ(L, O_X(1)|_L) − χ(L, O_L) equals 1. With P the class of O_X(1), the
intersection number P · L is this line-bundle degree. Equivalently, the existing one-cycle
pairing of the transported hyperplane bundle against the fundamental 1-cycle [L] equals 1,
where [L] is the algebraic cycle with coefficient 1 at the generic point of L and of the
identified P^1. Mathlib's `Order.height` is the dimension of the closure, so that generic
point has height 1 and is the curve class; each closed point has height 0 and is not [L].
The pairing is taken on the smooth line, so it does not require X to be smooth.
The numerical class of the fundamental 1-cycle of this identified P¹ is effective for the
structure morphism P¹ → Spec ℂ.
The embeddings are the canonical ones: `j : L → P^5` is `Proj` of the graded quotient map
`R → R/I_ℓ`, `jStd : Lstd → P^5` is `Proj` of `R → R/(x₂,…,x₅)`, and `jX : L → X` is `Proj` of
the graded quotient map `R/(F) → R/I_ℓ` (defined because `F ∈ I_ℓ`), so every degree statement
is about the given line `L = V(ℓ)` inside `P^5` and inside `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree"]
theorem lineDegree
    (ℓ : Fin 4 → MvPolynomial (Fin 6) ℂ)
    (hℓ : ∀ i, ℓ i ∈ homogeneousSubmodule (Fin 6) ℂ 1)
    (hind : LinearIndependent ℂ ℓ)
    (F : MvPolynomial (Fin 6) ℂ)
    (hF : F ≠ 0)
    (hhom : F ∈ homogeneousSubmodule (Fin 6) ℂ 3)
    (hcontain : F ∈ Ideal.span (Set.range ℓ)) :
    let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) := homogeneousSubmodule (Fin 6) ℂ
    let Iℓ : Ideal (MvPolynomial (Fin 6) ℂ) := Ideal.span (Set.range ℓ)
    let Istd : Ideal (MvPolynomial (Fin 6) ℂ) :=
      Ideal.span {X (2 : Fin 6), X (3 : Fin 6), X (4 : Fin 6), X (5 : Fin 6)}
    ∃ e : MvPolynomial (Fin 6) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 6) ℂ,
      (∀ i, e (X i) ∈ 𝒜 1) ∧
      Submodule.span ℂ (Set.range fun i : Fin 6 => e (X i)) = 𝒜 1 ∧
      Ideal.map (e : MvPolynomial (Fin 6) ℂ →+* MvPolynomial (Fin 6) ℂ) Iℓ = Istd ∧
      (∀ i : Fin 4, e (ℓ i) = X (Fin.natAdd 2 i)) ∧
      ∃ (hIℓ : Ideal.IsHomogeneous 𝒜 Iℓ) (hIstd : Ideal.IsHomogeneous 𝒜 Istd),
        let Bℓ := TauCeti.GradedAlgebra.quotientPiece 𝒜 Iℓ
        let Bstd := TauCeti.GradedAlgebra.quotientPiece 𝒜 Istd
        letI : GradedRing Bℓ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 Iℓ hIℓ
        letI : GradedRing Bstd := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 Istd hIstd
        let L := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ ⧸ Iℓ) Bℓ
        let Lstd := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ ⧸ Istd) Bstd
        let Xover := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
        let P5 := Proj 𝒜
        let sP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
          Proj.toSpecZero 𝒜 ≫
            (Scheme.Spec.mapIso (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).toCommRingCatIso.op).symm.hom
        let P1 := ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ))
        let p1Base := ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))
        let incX := cubicHypersurfaceInclusion F hF hhom
        let OP5 : P5.Modules := Proj.twistingSheaf 𝒜 1
        let OX : Xover.left.Modules := (Scheme.Modules.pullback incX).obj OP5
        let qℓ : 𝒜 →+*ᵍ Bℓ :=
          { toRingHom := Ideal.Quotient.mk Iℓ
            map_mem := fun {_ _} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 Iℓ hx }
        let j : L.left ⟶ P5 := Proj.map qℓ (by
          show (HomogeneousIdeal.irrelevant Bℓ).toIdeal ≤
            ((HomogeneousIdeal.irrelevant 𝒜).map qℓ).toIdeal
          rw [HomogeneousIdeal.toIdeal_irrelevant_le]
          intro i hi y hy
          obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 Iℓ).1 hy
          exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx))
        let qStd : 𝒜 →+*ᵍ Bstd :=
          { toRingHom := Ideal.Quotient.mk Istd
            map_mem := fun {_ _} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 Istd hx }
        let jStd : Lstd.left ⟶ P5 := Proj.map qStd (by
          show (HomogeneousIdeal.irrelevant Bstd).toIdeal ≤
            ((HomogeneousIdeal.irrelevant 𝒜).map qStd).toIdeal
          rw [HomogeneousIdeal.toIdeal_irrelevant_le]
          intro i hi y hy
          obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 Istd).1 hy
          exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx))
        let IF : Ideal (MvPolynomial (Fin 6) ℂ) := Ideal.span {F}
        let BF := TauCeti.GradedAlgebra.quotientPiece 𝒜 IF
        letI : GradedRing BF := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 IF
          (Ideal.homogeneous_span 𝒜 {F} (by
            intro x hx
            rcases hx with rfl
            exact ⟨3, hhom⟩))
        let qX : BF →+*ᵍ Bℓ :=
          { toRingHom := Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).2 hcontain)
            map_mem := fun {_ x} hx => by
              obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 IF).1 hx
              rw [Ideal.Quotient.factor_mk]
              exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 Iℓ hy }
        let jX : L.left ⟶ Xover.left := Proj.map qX (by
          show (HomogeneousIdeal.irrelevant Bℓ).toIdeal ≤
            ((HomogeneousIdeal.irrelevant BF).map qX).toIdeal
          rw [HomogeneousIdeal.toIdeal_irrelevant_le]
          intro i hi y hy
          obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 Iℓ).1 hy
          have hmem : Ideal.Quotient.mk IF x ∈ HomogeneousIdeal.irrelevant BF :=
            HomogeneousIdeal.mem_irrelevant_of_mem BF hi
              (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 IF hx)
          have himg := Ideal.mem_map_of_mem qX hmem
          rwa [show qX (Ideal.Quotient.mk IF x) = Ideal.Quotient.mk Iℓ x from
            Ideal.Quotient.factor_mk ((Ideal.span_singleton_le_iff_mem _).2 hcontain) x] at himg)
        ∃ (eLines : L.left ≅ Lstd.left)
          (ePoly : Lstd.left ≅ Proj (homogeneousSubmodule (Fin 2) ℂ))
          (eP1 : L.left ≅ P1),
          IsClosedImmersion j ∧
          IsClosedImmersion jStd ∧
          IsClosedImmersion incX ∧
          jX ≫ incX = j ∧
          jX ≫ Xover.hom = L.hom ∧
          j ≫ sP5 = L.hom ∧
          jStd ≫ sP5 = Lstd.hom ∧
          incX ≫ sP5 = Xover.hom ∧
          eLines.hom ≫ Lstd.hom = L.hom ∧
          ePoly.hom ≫
              (Proj.toSpecZero (homogeneousSubmodule (Fin 2) ℂ) ≫
                (Scheme.Spec.mapIso
                  (ProjectiveSpace.degreeZeroEquiv (Fin 2) ℂ).toCommRingCatIso.op).symm.hom) =
            Lstd.hom ∧
          eP1.hom ≫ p1Base = L.hom ∧
          @Scheme.IsCurveOver L.left ℂ _ ⟨L.hom⟩ ∧
          let OL : L.left.Modules := (Scheme.Modules.pullback j).obj OP5
          let nativeO1 : P1.Modules :=
            (Scheme.Modules.pullback
              (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
                (terminal.from
                  (Proj (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
              (Proj.twistingSheaf (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)
          Nonempty (OL ≅ (Scheme.Modules.pullback jX).obj OX) ∧
          Nonempty (OL ≅ (Scheme.Modules.pullback eP1.hom).obj nativeO1) ∧
          ∃ (OXInv : TauCeti.AlgebraicGeometry.InvertibleSheaf Xover.left)
            (OLInv : TauCeti.AlgebraicGeometry.InvertibleSheaf L.left),
            Nonempty (OXInv.obj ≅ OX) ∧
            Nonempty (OLInv.obj ≅ OL) ∧
            letI : L.left.Over (Spec (CommRingCat.of ℂ)) := ⟨L.hom⟩
            letI : P1.Over (Spec (CommRingCat.of ℂ)) := ⟨p1Base⟩
            let transported :=
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback eP1.inv).obj OLInv
            Scheme.Modules.eulerCharBelow ℂ P1 nativeO1 2 = 2 ∧
            Scheme.Modules.eulerCharBelow ℂ P1
              (SheafOfModules.unit P1.ringCatSheaf) 2 = 1 ∧
            Scheme.Modules.eulerCharBelow ℂ L.left OL 2 = 2 ∧
            Scheme.Modules.eulerCharBelow ℂ L.left
              (SheafOfModules.unit L.left.ringCatSheaf) 2 = 1 ∧
            (2 : ℤ) - 1 = 1 ∧
            OLInv.eulerDegree ℂ =
              Scheme.Modules.eulerCharBelow ℂ L.left OL 2 -
                Scheme.Modules.eulerCharBelow ℂ L.left
                  (SheafOfModules.unit L.left.ringCatSheaf) 2 ∧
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
                let ηL : L.left := eP1.inv.base η
                IsGenericPoint η Set.univ ∧
                IsGenericPoint ηL Set.univ ∧
                (∀ x : P1, IsClosed ({x} : Set P1) → Order.height x = 0) ∧
                (∀ x : L.left, IsClosed ({x} : Set L.left) → Order.height x = 0) ∧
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
  intro 𝒜 Iℓ Istd
  obtain ⟨e, he₁, he₂, he₃, he₄⟩ := lineDegreeCoordinateChange ℓ hℓ hind
  have hIℓ : Ideal.IsHomogeneous 𝒜 Iℓ := by
    refine Ideal.homogeneous_span 𝒜 _ ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨1, hℓ i⟩
  have hIstd : Ideal.IsHomogeneous 𝒜 Istd := by
    refine Ideal.homogeneous_span 𝒜 _ ?_
    rintro x (rfl | rfl | rfl | rfl) <;> exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
  refine ⟨e, he₁, he₂, he₃, he₄, hIℓ, hIstd, ?_⟩
  intro Bℓ Bstd L Lstd Xover P5 sP5 P1 p1Base incX OP5 OX qℓ j qStd jStd IF BF qX jX
  obtain ⟨eLines, ePoly, eP1, hL₁, hL₂, hL₃, hO⟩ :=
    lineDegreeLineModel Iℓ hIℓ hIstd e he₁ he₃
  obtain ⟨hjClosed, hjOver⟩ := lineDegreeQuotientEmbedding Iℓ hIℓ
  obtain ⟨hStdClosed, hStdOver⟩ := lineDegreeQuotientEmbedding Istd hIstd
  obtain ⟨hf₁, hf₂, hf₃⟩ := lineDegreeCubicFactor Iℓ hIℓ F hF hhom hcontain
  refine ⟨eLines, ePoly, eP1, hjClosed, hStdClosed,
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom, hf₁, hf₂, hjOver, hStdOver, hf₃,
    hL₁, hL₂, hL₃, ?_⟩
  exact lineDegreeNumerics L.hom eP1 hL₃ jX incX j hf₁ OP5
    restrictedSerreBundle_ambientTwist_isInvertible hO

end HodgeAtoms
