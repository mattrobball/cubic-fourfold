module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- Complex points of the restriction of a morphism to an open subscheme of the base
are homeomorphic to the preimage of the corresponding analytic open, compatibly with
the projection to the base. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts.open_restrict"]
theorem exceptionalAnalyticCharts_openRestrict
    {Y Z : Scheme.{0}} {fY : Y ⟶ Spec (CommRingCat.of ℂ)}
    {fZ : Z ⟶ Spec (CommRingCat.of ℂ)}
    (π : Y ⟶ Z) (hπ : π ≫ fZ = fY) (U : Z.Opens) :
    ∃ e : ComplexPoint (ComplexPoint.openScheme (Over.mk fY) (π ⁻¹ᵁ U)) ≃ₜ
        {x : ComplexPoint (Over.mk fY) //
          Point.map (Over.homMk π hπ : Over.mk fY ⟶ Over.mk fZ) x ∈
            Point.overOpen U},
      ∀ z : ComplexPoint (ComplexPoint.openScheme (Over.mk fY) (π ⁻¹ᵁ U)),
        Point.map (Over.homMk π hπ : Over.mk fY ⟶ Over.mk fZ) (e z).1 =
          Point.map (Over.homMk ((π ∣_ U) ≫ U.ι)
            (U := ComplexPoint.openScheme (Over.mk fY) (π ⁻¹ᵁ U))
            (V := Over.mk fZ)
            (by
              show ((π ∣_ U) ≫ U.ι) ≫ fZ = (π ⁻¹ᵁ U).ι ≫ fY
              rw [(isPullback_morphismRestrict π U).w, Category.assoc, hπ])) z := by
  let πov : Over.mk fY ⟶ Over.mk fZ := Over.homMk π hπ
  let e0 := ComplexPoint.openHomeomorph (Over.mk fY) (π ⁻¹ᵁ U)
  let s : {z : ComplexPoint (Over.mk fY) // z ∈ Point.overOpen (π ⁻¹ᵁ U)} ≃ₜ
      {x : ComplexPoint (Over.mk fY) //
        Point.map πov x ∈ Point.overOpen U} :=
    { toEquiv := Equiv.subtypeEquiv (Equiv.refl _)
        (fun z => (Point.mem_overOpen_map_iff πov z U).symm)
      continuous_toFun := Continuous.subtype_mk continuous_subtypeVal _
      continuous_invFun := Continuous.subtype_mk continuous_subtypeVal _ }
  refine ⟨e0.trans s, fun z => ?_⟩
  have hleft : (e0.trans s z).1 =
      Point.map (ComplexPoint.openInclusion (Over.mk fY) (π ⁻¹ᵁ U)) z :=
    ComplexPoint.openEquiv_coe (Over.mk fY) (π ⁻¹ᵁ U) z
  rw [hleft, ← Point.map_comp_apply]
  congr 1
  apply Over.OverMorphism.ext
  show (π ⁻¹ᵁ U).ι ≫ π = (π ∣_ U) ≫ U.ι
  exact (isPullback_morphismRestrict π U).w.symm

end HodgeAtoms
