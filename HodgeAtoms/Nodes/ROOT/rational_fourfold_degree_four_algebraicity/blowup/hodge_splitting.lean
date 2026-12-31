module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.hodge_decompose
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.exceptional_cap
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.hodge_purity
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.lefschetz_cycle
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.cycle_class_map
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.blowup_scheme_integral
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.exceptional_divisor_integral
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowdown_push_pull.cap_naturality
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Chow
open TauCeti.Hodge HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

/-- The exceptional part of a degree-four Hodge `(2, 2)` class on the blowup of a smooth
projective complex fourfold along a smooth irreducible proper closed subscheme is represented
by a rational two-cycle whose homological cycle class dies under pushforward to the base: for
every degree-four rational Hodge `(2, 2)` class `x` on the blowup there is a Hodge `(2, 2)`
class `α` on the base and a rational Chow two-cycle `a` on the blowup with
`cap(x) = cap(φ*α) + pcc(a)` and `φ_*(pcc(a)) = 0`. -/
theorem blowup_hodge_cap_split
    (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
    [IsLocallyNoetherian V.left] [IsProjective V.hom] [Smooth V.hom]
    [SmoothOfRelativeDimension 4 V.hom]
    (C : V.left.IdealSheafData) (r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ 4)
    [AlgebraicGeometry.IsIntegral C.subscheme]
    [SmoothOfRelativeDimension (4 - r) (C.subschemeι ≫ V.hom)]
    [AlgebraicGeometry.IsIntegral (Over.mk (C.blowUpπ ≫ V.hom)).left]
    [Smooth (Over.mk (C.blowUpπ ≫ V.hom)).hom]
    [IsProjective (Over.mk (C.blowUpπ ≫ V.hom)).hom]
    [IsLocallyNoetherian (Over.mk (C.blowUpπ ≫ V.hom)).left]
    [SmoothOfRelativeDimension 4 (Over.mk (C.blowUpπ ≫ V.hom)).hom]
    [LocallyOfFiniteType ((Over.mk (C.blowUpπ ≫ V.hom)).left ↘ Spec (CommRingCat.of ℂ))]
    [AlgebraicGeometry.IsIntegral (Over.mk (C.subschemeι ≫ V.hom)).left]
    [Smooth (Over.mk (C.subschemeι ≫ V.hom)).hom]
    [IsProjective (Over.mk (C.subschemeι ≫ V.hom)).hom] :
    ∀ (x : Cohomology ℚ (TopCat.of (ComplexPoint
        (Over.mk (C.blowUpπ ≫ V.hom)))) 4),
      ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
          (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4 x) ∈
        (canonicalRationalHodgeStructure
          (Over.mk (C.blowUpπ ≫ V.hom))).piece (2, 2)) →
      ∃ α : Cohomology ℚ (TopCat.of (ComplexPoint V)) 4,
        (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint V)) k : Type)) 4 α) ∈
          (canonicalRationalHodgeStructure V).piece (2, 2) ∧
        ∃ a : TensorProduct ℤ ℚ (ChowGroup (Over.mk (C.blowUpπ ≫ V.hom)).left (2 : ℤ)),
          complexPointRationalCap (Over.mk (C.blowUpπ ≫ V.hom)) 4 2 (by decide)
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom x) =
            complexPointRationalCap (Over.mk (C.blowUpπ ≫ V.hom)) 4 2 (by decide)
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom
                (cohomologyMap ℚ 4
                  (TopCat.ofHom (Point.continuousMap
                    (Over.homMk C.blowUpπ rfl :
                      Over.mk (C.blowUpπ ≫ V.hom) ⟶ Over.mk V.hom))) α)) +
            projectiveCycleClass (Over.mk (C.blowUpπ ≫ V.hom)) (2 : ℤ) a ∧
          homologyMap ℚ 4
              (complexAnalytification.map
                (Over.homMk C.blowUpπ rfl :
                  Over.mk (C.blowUpπ ≫ V.hom) ⟶ Over.mk V.hom))
              (projectiveCycleClass (Over.mk (C.blowUpπ ≫ V.hom)) (2 : ℤ) a) = 0 := by
  classical
  intro x hx
  haveI instYDdim : SmoothOfRelativeDimension 3
      (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom) :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional V.hom 4 r C hrn
  haveI instYDdimMK : SmoothOfRelativeDimension 3
      (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)).hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional V.hom 4 r C hrn
  haveI instYDsmooth : Smooth (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)).hom :=
    SmoothOfRelativeDimension.smooth (n := 3) (f := C.exceptionalDivisor.subschemeι ≫
      C.blowUpπ ≫ V.hom)
  haveI instYDproj : IsProjective (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)).hom :=
    HodgeAtoms.closedSubscheme_isProjective ℂ (Over.mk (C.blowUpπ ≫ V.hom)).hom
      C.exceptionalDivisor.subschemeι
  haveI instYDint : AlgebraicGeometry.IsIntegral
      (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)).left :=
    exceptionalDivisor_isIntegral V C r hr hrn
  haveI instYDnoeth : IsLocallyNoetherian
      (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)).left :=
    (isNoetherian_of_isProjective _).toIsLocallyNoetherian
  haveI instπproper : IsProper C.blowUpπ :=
    Scheme.IdealSheafData.blowUp.isProper_π C
  haveI instYDnhf : LocallyOfFiniteType
      ((Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)).left ↘
        Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)
    infer_instance
  haveI instYDT2 : T2Space (ComplexPoint
      (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom))) :=
    IsProjective.complexPoint_t2Space
  haveI instYDsc : SecondCountableTopology (ComplexPoint
      (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom))) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 3 → ℂ) (ComplexPoint _)
  haveI instjProper : IsProper C.exceptionalDivisor.subschemeι :=
    Stacks.AlgebraicGeometry.isProper_of_isClosedImmersion _
  let jB : (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) ⟶
      (Over.mk (C.blowUpπ ≫ V.hom)) := Over.homMk C.exceptionalDivisor.subschemeι
  haveI instjProperMK : IsProper
      jB.left :=
    Stacks.AlgebraicGeometry.isProper_of_isClosedImmersion C.exceptionalDivisor.subschemeι
  -- The decomposition supplied by `blowup_hodge_decompose`.
  obtain ⟨α, hα, β, hdec, hodecomp⟩ := blowup_hodge_decompose V C r hr hrn x hx
  let bc := fun l : Fin (r - 1) => (hodecomp l).choose
  have hbc : ∀ l : Fin (r - 1), β l = DirectSum.lof ℚ ℕ
      (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
        (Over.mk (C.subschemeι ≫ V.hom)))) k : Type))
      (4 - 2 * l.val - 2) (bc l) :=
    fun l => (hodecomp l).choose_spec.1
  have hbcmem : ∀ l : Fin (r - 1),
      (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.subschemeι ≫ V.hom)))) k : Type))
          (4 - 2 * l.val - 2) (bc l)) ∈
        (canonicalRationalHodgeStructure
          (Over.mk (C.subschemeι ≫ V.hom))).piece ((1 : ℤ) - (l : ℕ), (1 : ℤ) - (l : ℕ)) :=
    fun l => (hodecomp l).choose_spec.2.1
  have hbczero : ∀ l : Fin (r - 1), 2 ≤ (l : ℕ) → bc l = 0 :=
    fun l => (hodecomp l).choose_spec.2.2
  -- Rewrite any literal-equal index transport as the identity.
  have htr : ∀ {m : ℕ} (h : m = m)
      (v : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (C.subschemeι ≫ V.hom)))) m),
      (eqToIso (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint
        (Over.mk (C.subschemeι ≫ V.hom))))) h)).toLinearEquiv.toLinearMap v = v := by
    intro m h v
    cases h
    rfl
  -- Splitting the decomposition map along the canonical product decomposition.
  have dec_split : ∀ (p : ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk V.hom))) k : Type))
        (q : Fin (r - 1) → ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint
          (Over.mk (C.subschemeι ≫ V.hom)))) k : Type)),
      blowupDecompositionMap V.hom 4 r C hr hrn (p, q) =
        (blowupDecompositionMapComponents V.hom 4 r C hr hrn).1 p +
          ∑ l : Fin (r - 1),
            (blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l (q l) := by
    intro p q
    let VX : Type := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk V.hom))) k : Type)
    let VZ : Type := Fin (r - 1) → ⨁ k : ℕ,
      (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (C.subschemeι ≫ V.hom)))) k : Type)
    have h1 : (p, q) = (LinearMap.inl ℚ VX VZ) p + (LinearMap.inr ℚ VX VZ) q := by
      rw [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    have h2 : (LinearMap.inr ℚ VX VZ) q =
        ∑ l : Fin (r - 1), (LinearMap.inr ℚ VX VZ) (Pi.single l (q l)) := by
      rw [← map_sum]
      congr 1
      funext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · rw [Pi.single_eq_same]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb.symm]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    have h3 : ∀ l : Fin (r - 1),
        blowupDecompositionMap V.hom 4 r C hr hrn
            ((LinearMap.inr ℚ VX VZ) (Pi.single l (q l))) =
          (blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l (q l) := by
      intro l
      rw [blowupDecompositionMapComponents_snd V.hom 4 r C hr hrn l,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply]
    rw [h1, map_add, h2, map_sum]
    congr 1
    · rw [blowupDecompositionMapComponents_fst V.hom 4 r C hr hrn, LinearMap.comp_apply]
    · exact Finset.sum_congr rfl (fun l _ => h3 l)
  -- The degree-`4` component of the decomposition.
  have hx4 : x = cohomologyMap ℚ 4 (TopCat.ofHom (Point.continuousMap
        (Over.homMk C.blowUpπ rfl :
          Over.mk (C.blowUpπ ≫ V.hom) ⟶ Over.mk V.hom))) α +
      ∑ l : Fin (r - 1),
        (DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
          (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4)
          ((blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l (β l)) := by
    have h := congrArg (DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
      (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4) hdec
    rw [dec_split, map_add, map_sum, DirectSum.component.lof_self] at h
    simp only [blowupDecompositionMapComponents_fst_eq_lmap, DirectSum.lmap_lof,
      DirectSum.component.lof_self] at h
    exact h.symm
  -- The degree-`4` component of each exceptional summand.
  have hterm : ∀ l : Fin (r - 1),
      (∀ h2 : 2 ≤ (l : ℕ),
        (DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
          (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4)
          ((blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l (β l)) = 0) ∧
      (∀ h1 : (l : ℕ) ≤ 1,
        (DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
          (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4)
          ((blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l (β l)) =
          blowupDecompositionExceptional V.hom 4 r C hr hrn l.val 4 (by omega) (bc l)) := by
    intro l
    rw [hbc l]
    have hsl := blowupDecompositionMapComponents_snd_lof V.hom 4 r C hr hrn l
      (4 - 2 * l.val - 2)
    have hsl2 : (blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l
        (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint
          (Over.mk (C.subschemeι ≫ V.hom)))) i : Type))
          (4 - 2 * l.val - 2) (bc l)) =
        DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.blowUpπ ≫ V.hom)))) i : Type))
          (4 - 2 * l.val - 2 + 2 * l.val + 2)
          (blowupDecompositionExceptional V.hom 4 r C hr hrn l.val
            (4 - 2 * l.val - 2 + 2 * l.val + 2) (by omega)
            ((eqToIso (congrArg
              (Cohomology ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.subschemeι ≫ V.hom)))))
              (show 4 - 2 * l.val - 2 =
                4 - 2 * l.val - 2 + 2 * l.val + 2 - 2 * l.val - 2 by omega))).toLinearEquiv.toLinearMap (bc l))) := by
      rw [← LinearMap.comp_apply, hsl, LinearMap.comp_apply, LinearMap.comp_apply]
    rw [hsl2]
    constructor
    · intro h2
      rw [hbczero l h2]
      simp only [map_zero]
    · intro h1
      have h4 : 4 - 2 * l.val - 2 + 2 * l.val + 2 = 4 := by omega
      -- Transport along a syntactic equality of indices is the identity.
      have htr2 : ∀ {m : ℕ} (h : m = m)
          (v : Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.subschemeι ≫ V.hom)))) m),
          (eqToIso (congrArg
            (Cohomology ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.subschemeι ≫ V.hom))))) h)).toLinearEquiv.toLinearMap v = v := by
        intro m h v
        cases h
        rfl
      -- Push the cast onto the value of `lof` along an index equality.
      have lof_cast : ∀ {N : ℕ} (h : N = 4)
          (c : Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.blowUpπ ≫ V.hom)))) N),
          DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ
            (TopCat.of (ComplexPoint
              (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) N c =
          DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ
            (TopCat.of (ComplexPoint
              (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4
            (Eq.mpr (congrArg
              (fun d => (Cohomology ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.blowUpπ ≫ V.hom)))) d : Type)) h.symm) c) := by
        intro N h c
        cases h
        rfl
      -- Collapse the two transports at compound index `N`, given `N = 4`.
      have collapse : ∀ {N : ℕ} (h : N = 4) (p : 2 * l.val + 2 ≤ N)
          (q : 2 * l.val + 2 ≤ 4),
          Eq.mpr (congrArg
            (fun d => (Cohomology ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.blowUpπ ≫ V.hom)))) d : Type)) h.symm)
            (blowupDecompositionExceptional V.hom 4 r C hr hrn l.val N p
              ((eqToIso (congrArg
                (Cohomology ℚ (TopCat.of (ComplexPoint
                  (Over.mk (C.subschemeι ≫ V.hom)))))
                (show 4 - 2 * l.val - 2 = N - 2 * l.val - 2 by omega))).toLinearEquiv.toLinearMap
                (bc l)))
          = blowupDecompositionExceptional V.hom 4 r C hr hrn l.val 4 q (bc l) := by
        intro N h p q
        cases h
        simp only [htr2]
        rfl
      rw [lof_cast h4 _]
      rw [DirectSum.component.lof_self]
      exact collapse h4 _ _
  -- Each exceptional term is the class of an algebraic cycle.
  have hy0 : ∀ l : Fin (r - 1), ∀ h1 : (l : ℕ) ≤ 1,
      ∃ y : Cohomology ℚ (TopCat.of (ComplexPoint
          (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2,
        (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) k : Type)) 2 y) ∈
          (canonicalRationalHodgeStructure (Over.mk
            (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom))).piece (1, 1) ∧
        complexPointRationalCap (Over.mk (C.blowUpπ ≫ V.hom)) 4 2 (by decide)
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom
              (blowupDecompositionExceptional V.hom 4 r C hr hrn l.val 4 (by omega) (bc l))) =
          homologyMap ℚ 4 (complexAnalytification.map
              jB)
            (complexPointRationalCap (Over.mk
                (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) 3 2 (by decide)
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2).hom.hom y)) ∧
        homologyMap ℚ 4 (complexAnalytification.map
            (masterExceptionalProj (Over.mk V.hom) C))
          (complexPointRationalCap (Over.mk
              (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) 3 2 (by decide)
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2).hom.hom y)) = 0 := by
    intro l h1
    have hl3 : l.val < r - 1 := l.is_lt
    have hl2 : l.val ≤ r - 2 := by omega
    obtain ⟨y, hyH, hyC, hyP⟩ :=
      blowupExceptional_cap V C r hr hrn l.val hl2 h1 (bc l) (hbcmem l)
    exact ⟨y, hyH, hyC, hyP⟩
  choose y hyHodge hycap hypush using hy0
  have hhc : ∀ l : Fin (r - 1), ∀ h1 : (l : ℕ) ≤ 1,
      ∃ c : TensorProduct ℤ ℚ (ChowGroup (Over.mk
          (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)).left (2 : ℤ)),
        projectiveCycleClass (Over.mk
            (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) (2 : ℤ) c =
          complexPointRationalCap (Over.mk
              (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) 3 2 (by decide)
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2).hom.hom (y l h1)) := by
    intro l h1
    have h := hodge_two_cap_algebraic _ (y l h1) (hyHodge l h1)
    rw [LinearMap.mem_range] at h
    exact ⟨h.choose, h.choose_spec⟩
  choose c hc using hhc
  -- The total exceptional cycle class on the blowup.
  let a : TensorProduct ℤ ℚ (ChowGroup (Over.mk (C.blowUpπ ≫ V.hom)).left (2 : ℤ)) :=
    ∑ l : Fin (r - 1), if h : (l : ℕ) ≤ 1 then
      (TensorProduct.map LinearMap.id
        (HodgeAtoms.Chow.ChowGroup.map ℂ
          jB.left).toIntLinearMap) (c l h)
      else 0
  have hpccB : projectiveCycleClass (Over.mk (C.blowUpπ ≫ V.hom)) (2 : ℤ) a =
      ∑ l : Fin (r - 1), if h : (l : ℕ) ≤ 1 then
        homologyMap ℚ 4 (complexAnalytification.map
            jB)
          (complexPointRationalCap (Over.mk
              (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) 3 2 (by decide)
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2).hom.hom (y l h)))
        else 0 := by
    show projectiveCycleClass (Over.mk (C.blowUpπ ≫ V.hom)) (2 : ℤ)
        (∑ l : Fin (r - 1), if h : (l : ℕ) ≤ 1 then
          (TensorProduct.map LinearMap.id
            (HodgeAtoms.Chow.ChowGroup.map ℂ
              jB.left).toIntLinearMap) (c l h)
          else 0) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : (l : ℕ) ≤ 1
    · simp only [dif_pos h]
      have hc2 : (projectiveCycleClass (Over.mk
          (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) ((2 : ℕ) : ℤ) (c l h) =
          complexPointRationalCap (Over.mk
              (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) 3 2 (by decide)
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2).hom.hom (y l h))) :=
        hc l h
      have hmap := projectiveCycleClass_map
        (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom))
        (Over.mk (C.blowUpπ ≫ V.hom))
        jB 2 (c l h)
      rw [hc2] at hmap
      exact hmap
    · simp only [dif_neg h]
      exact map_zero _
  -- The exceptional cycle is invisible on the base.
  have hcomp :
      jB ≫
        (Over.homMk C.blowUpπ rfl :
          (Over.mk (C.blowUpπ ≫ V.hom)) ⟶ Over.mk V.hom) =
      masterExceptionalProj (Over.mk V.hom) C ≫
        (Over.homMk C.subschemeι rfl :
          (Over.mk (C.subschemeι ≫ V.hom)) ⟶ Over.mk V.hom) := by
    apply Over.OverMorphism.ext
    show C.exceptionalDivisor.subschemeι ≫ C.blowUpπ =
      ((C.comapIso C.blowUpπ).hom ≫ CategoryTheory.Limits.pullback.snd C.blowUpπ C.subschemeι) ≫ C.subschemeι
    rw [Category.assoc, ← CategoryTheory.Limits.pullback.condition, ← Category.assoc,
      Scheme.IdealSheafData.comapIso_hom_fst]
    rfl
  refine ⟨α, hα, a, ?_, ?_⟩
  · -- The cap product decomposes.
    have hsum : ∑ l : Fin (r - 1),
        complexPointRationalCap (Over.mk (C.blowUpπ ≫ V.hom)) 4 2 (by decide)
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom
            ((DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4)
              ((blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l (β l)))) =
        ∑ l : Fin (r - 1), if h : (l : ℕ) ≤ 1 then
          homologyMap ℚ 4 (complexAnalytification.map
              jB)
            (complexPointRationalCap (Over.mk
                (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) 3 2 (by decide)
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2).hom.hom (y l h)))
          else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : (l : ℕ) ≤ 1
      · simp only [dif_pos h]
        rw [(hterm l).2 h]
        exact hycap l h
      · simp only [dif_neg h]
        rw [(hterm l).1 (by omega), map_zero]
        exact map_zero _
    have h1' := congrArg (cochainModelComparison ℚ (TopCat.of (ComplexPoint
      (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom hx4
    have hcapB' : (complexPointRationalCap (Over.mk (C.blowUpπ ≫ V.hom)) 4 2 (by decide)
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
          (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom
            (∑ l, DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4
                (((blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l) (β l))))) =
        projectiveCycleClass (Over.mk (C.blowUpπ ≫ V.hom)) (2 : ℤ) a := by
      have hc2 : (cochainModelComparison ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom
            (∑ l, DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4
                (((blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l) (β l))) =
          ∑ l, (cochainModelComparison ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom
              (DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4
                  (((blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l) (β l))) :=
        map_sum _ _ _
      have hcapsum : (complexPointRationalCap (Over.mk (C.blowUpπ ≫ V.hom)) 4 2 (by decide))
          (∑ l, (cochainModelComparison ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom
              (DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4
                  (((blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l) (β l)))) =
          ∑ l, (complexPointRationalCap (Over.mk (C.blowUpπ ≫ V.hom)) 4 2 (by decide))
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom
                  (DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
                    (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4
                      (((blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l) (β l)))) :=
        map_sum _ _ _
      exact (congrArg (complexPointRationalCap (Over.mk (C.blowUpπ ≫ V.hom)) 4 2
          (by decide)) hc2 |>.trans hcapsum).trans (hsum.trans hpccB.symm)
    calc (complexPointRationalCap (Over.mk (C.blowUpπ ≫ V.hom)) 4 2 (by decide)
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom x))
        = _ := congrArg _ h1'
      _ = _ := congrArg _ (map_add _ _ _ :
          (cochainModelComparison ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.blowUpπ ≫ V.hom)))) 4).hom.hom
            (((cohomologyMap ℚ 4 (TopCat.ofHom (Point.continuousMap
              (Over.homMk C.blowUpπ rfl :
                (Over.mk (C.blowUpπ ≫ V.hom)) ⟶ Over.mk V.hom)))) α) +
              ∑ l, DirectSum.component ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4
                  (((blowupDecompositionMapComponents V.hom 4 r C hr hrn).2 l) (β l))) = _)
      _ = _ := map_add _ _ _
      _ = _ := congrArg₂ (· + ·) rfl hcapB'
  · -- The pushforward of the exceptional cycle vanishes.
    rw [hpccB, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : (l : ℕ) ≤ 1
    · rw [dif_pos h]
      calc homologyMap ℚ 4 (complexAnalytification.map
              (Over.homMk C.blowUpπ rfl :
                (Over.mk (C.blowUpπ ≫ V.hom)) ⟶ Over.mk V.hom))
            (homologyMap ℚ 4 (complexAnalytification.map
              jB)
              (complexPointRationalCap (Over.mk
                  (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) 3 2 (by decide)
                ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
                  (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2).hom.hom
                  (y l h))))
          = homologyMap ℚ 4 (complexAnalytification.map
              (jB ≫
                (Over.homMk C.blowUpπ rfl :
                  (Over.mk (C.blowUpπ ≫ V.hom)) ⟶ Over.mk V.hom)))
              (complexPointRationalCap (Over.mk
                  (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) 3 2 (by decide)
                ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
                  (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2).hom.hom
                  (y l h))) := by
            simp only [Functor.map_comp, homologyMap_comp]
            rfl
        _ = homologyMap ℚ 4 (complexAnalytification.map
              (masterExceptionalProj (Over.mk V.hom) C ≫
        (Over.homMk C.subschemeι rfl :
          (Over.mk (C.subschemeι ≫ V.hom)) ⟶ Over.mk V.hom)))
              (complexPointRationalCap (Over.mk
                  (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) 3 2 (by decide)
                ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
                  (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2).hom.hom
                  (y l h))) := by rw [hcomp]
        _ = homologyMap ℚ 4 (complexAnalytification.map
              (Over.homMk C.subschemeι rfl :
                (Over.mk (C.subschemeι ≫ V.hom)) ⟶ Over.mk V.hom))
              (homologyMap ℚ 4 (complexAnalytification.map
                (masterExceptionalProj (Over.mk V.hom) C))
                (complexPointRationalCap (Over.mk
                    (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)) 3 2 (by decide)
                  ((cochainModelComparison ℚ (TopCat.of (ComplexPoint
                    (Over.mk (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ V.hom)))) 2).hom.hom
                    (y l h)))) := by
            rw [Functor.map_comp, homologyMap_comp]
            rfl
        _ = 0 := by rw [hypush l h, map_zero]
    · rw [dif_neg h, map_zero]

end HodgeAtoms
