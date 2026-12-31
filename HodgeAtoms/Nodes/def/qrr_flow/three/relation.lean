module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.weighted
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
import HodgeAtoms.Nodes.«def».singular_chern_character.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped DirectSum
namespace HodgeAtoms
open QRR

/-- Grothendieck's relation in total cohomology for the singular Chern classes of
an algebraic bundle, multiplied by an arbitrary additional hyperplane power. -/
theorem qrrFlowProjectiveRelation (F : SmoothProjectiveComplexVariety) (r : ℕ)
    (V : FiniteLocallyFreeSheaf.FixedRank F.over.left r)
    (a : TopologicalVectorBundleOnPointsAtlas F.over r V.obj.obj) (j : ℕ) :
    let E := (topologicalVectorBundleOnPoints F.over r V a).Fiber
    let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ (Fin r → ℂ) E
    let πTop : TopCat.of P ⟶ TopCat.of (ComplexPoint F.over) :=
      TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ (Fin r → ℂ) E)
    let c1TautInt : (TopCat.of P).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
      TauCeti.lineFirstChernClass ℂ
        (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ (Fin r → ℂ) E) (Module.finrank_self ℂ)
    let unliftK := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
      (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℂ (TopCat.of P)).1
    let pK : (TopCat.of P).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      unliftK.hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom ℂ) (TopCat.of P)).1.2 2).hom
          c1TautInt)
    let ξ : OrdinaryCohomologyRing P ℂ :=
      DirectSum.of (fun n : ℕ => ((TopCat.of P).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2 pK
    let πStar : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ →+ OrdinaryCohomologyRing P ℂ :=
      DirectSum.map (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          πTop n).hom.toAddMonoidHom)
    let c := fun i : ℕ => DirectSum.of (cohomologyPart F) (2 * i)
      ((algebraicBundleSingularChernCharacter F.over r V ℂ).1 i)
    ∑ i ∈ Finset.range (r + 1), πStar (c i) * ξ ^ (r - i + j) = 0 := by
  intro E P πTop c1TautInt unliftK pK ξ πStar c
  have h := (masterNormalChernClass_spec (ComplexPoint F.over) (Fin r → ℂ) E ℂ).2.2
  have hf := singularChernCharacter_fst_of_le (ComplexPoint F.over) (Fin r → ℂ) E ℂ
  have he := algebraicBundleSingularChernCharacter_eq F.over r V a ℂ
  have hfin : Module.finrank ℂ (Fin r → ℂ) = r := by simp
  have hr : ∑ i : Fin (Module.finrank ℂ (Fin r → ℂ) + 1),
      πStar (c i.val) * ξ ^ (Module.finrank ℂ (Fin r → ℂ) - i.val) = 0 := by
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [c]
    rw [he]
    exact congrArg (fun b => πStar b * ξ ^ (Module.finrank ℂ (Fin r → ℂ) - i.val)) (hf i)
  rw [hfin] at hr
  simp_rw [pow_add, ← mul_assoc]
  rw [← Finset.sum_mul, ← Fin.sum_univ_eq_sum_range, hr, zero_mul]
end HodgeAtoms
