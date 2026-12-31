module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct
namespace HodgeAtoms

/-- A complex Hodge group point of the blowup induces points on the base
and center intertwining all embeddings in ordinary complex cohomology. -/
theorem blowup_descendant_actions
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    let TX := TopCat.of (ComplexPoint X.over)
    let VX := ⨁ d : ℕ, (Cohomology ℚ TX d : Type)
    letI : FiniteDimensional ℚ VX := (componentwiseBettiHodgeFacts X.over).1
    letI : FiniteDimensional ℚ VC := (componentwiseBettiHodgeFacts cn.1.over).1
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let compareX := (eulerBettiComparison X).trans (complexBettiToTauCeti TX)
    let compareZ := (eulerBettiComparison cn.1).trans (complexBettiToTauCeti TC)
    let embedX (v : HX) := decX.baseChange ℂ (compareX.symm v)
    ∀ pt, ∃ ptX ptZ,
      let a := hodgeGroupComplexPointActionHom VB HB pt
      let u := hodgeGroupComplexPointActionHom VX (smoothProjectiveBettiHodgeStructure X.over) ptX
      let w := hodgeGroupComplexPointActionHom VC (smoothProjectiveBettiHodgeStructure cn.1.over) ptZ
      (∀ x, a (embedX x) = embedX (compareX (u (compareX.symm x)))) ∧
      ∀ l z, a (embedZ l z) = embedZ l (compareZ (w (compareZ.symm z))) := by
  intro cn YB
  let : IsProjective X.over.hom := X.projective
  let : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  let : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  intro HB VB
  let : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  intro dec YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ TX VX
  let : FiniteDimensional ℚ VX := (componentwiseBettiHodgeFacts X.over).1
  let : FiniteDimensional ℚ VC := (componentwiseBettiHodgeFacts cn.1.over).1
  intro HX decX compareX compareZ embedX pt
  let : IsProjective YZ.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  let : Smooth YZ.hom := SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ X.over.hom)
  let : FiniteDimensional ℚ VZ := (componentwiseBettiHodgeFacts YZ).1
  obtain ⟨χX, χZ, -, -, hpt⟩ := (blowupHodgeAction X.over.hom n r I hr hrn).2.2
  obtain ⟨hX, hZ, -⟩ := hpt pt
  refine ⟨pt ≫ (Grp.forget _).map χX, pt ≫ (Grp.forget _).map χZ, ?_⟩
  intro a u w
  constructor
  · intro x
    unfold embedX
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun hX (compareX.symm x)
  intro l z
  have hisoZ : isoZ = 𝟙 TZ := (masterCenterNormalData_inducedTopCat_id X I r hr codimension).1
  have hpullZ : ∀ v : VC, pullZ v = v := by
    intro v
    refine DirectSum.induction_on v ?_ ?_ ?_
    · simp only [map_zero]; rfl
    · intro d x
      change DirectSum.lmap (fun k => cohomologyMap ℚ k isoZ)
        (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) d x) =
        DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) d x
      rw [DirectSum.lmap_lof, hisoZ]
      exact congrArg (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) d)
        (LinearMap.congr_fun (AlgebraicTopology.Singular.cohomologyMap_id ℚ TZ d) x)
    · intro v₁ v₂ h₁ h₂
      simp only [map_add, h₁, h₂]; rfl
  have hdecZ : decZ l = dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l :=
    LinearMap.ext fun q => by
      dsimp only [decZ, LinearMap.comp_apply]
      rw [hpullZ q]
      rfl
  change a ((decZ l).baseChange ℂ (compareZ.symm z)) =
    (decZ l).baseChange ℂ (compareZ.symm (compareZ (w (compareZ.symm z))))
  rw [LinearEquiv.symm_apply_apply, hdecZ]
  exact LinearMap.congr_fun (hZ l) (compareZ.symm z)

end HodgeAtoms
