module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing

public noncomputable section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open scoped AlgebraicGeometry

namespace HodgeAtoms
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- The determinant model of the tangent first Chern class. -/
theorem tangentDeterminantFirstChern (Y : SmoothProjectiveComplexVariety)
    (d : ℕ) [SmoothOfRelativeDimension d Y.over.hom] :
    letI := ComplexPoint.secondCountableTopology Y.over
    letI : SmoothOfRelativeDimension d (Y.over.left ↘ Sℂ) :=
      inferInstanceAs (SmoothOfRelativeDimension d Y.over.hom)
    (tangentFirstChernClass Y.over d).1 = algebraicLineBundleFirstChernClass Y.over d
      (tangentDeterminant (R := ℂ) (X := Y.over.left) d) := by
  classical
  let _ := ComplexPoint.secondCountableTopology Y.over
  have : SmoothOfRelativeDimension d (Y.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension d Y.over.hom)
  have : Smooth (Y.over.left ↘ Sℂ) :=
    SmoothOfRelativeDimension.smooth d (Y.over.left ↘ Sℂ)
  let L := tangentDeterminant (R := ℂ) (X := Y.over.left) d
  let Ldual : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.over.left :=
    ⟨(ihom (canonicalSheaf Y.over d)).obj (SheafOfModules.unit Y.over.left.ringCatSheaf),
      (determinant_tangent_iso_dual_canonical Y.over d).2⟩
  have hObjEq : L.obj =
      (SheafOfModules.exteriorPower Y.over.left.sheaf d).obj
        ((ihom (letI : Y.over.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.over.hom⟩;
          Y.over.left.relativeDifferentials ℂ)).obj
          (SheafOfModules.unit Y.over.left.ringCatSheaf)) := by
    obtain ⟨E, hEobj, hEeq⟩ := HodgeAtoms.exists_tangentDeterminant_eq ℂ Y.over.left d
    dsimp only [L]
    rw [hEeq]
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj E]
    rw [hEobj]
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj]
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    congr 1
  obtain ⟨eCan⟩ := (determinant_tangent_iso_dual_canonical Y.over d).1
  have eSheaf : L.obj ≅ Ldual.obj := eqToIso hObjEq ≪≫ eCan
  have eInv : L ≅ Ldual := ObjectProperty.isoMk _ eSheaf
  have ha : algebraicLineBundleFirstChernClass Y.over d L =
      algebraicLineBundleFirstChernClass Y.over d Ldual :=
    algebraicLineBundleFirstChernClass_eq_of_iso Y.over d eInv
  exact ha.symm

/-- The tangent pairing is unchanged under a fibre map preserving the
tangent determinant, so the virtual dimension increases by the base dimension. -/
theorem verticalVirtualDimension (W V : SmoothProjectiveComplexVariety)
    (d s : ℕ) [SmoothOfRelativeDimension d W.over.hom]
    [SmoothOfRelativeDimension (d+s) V.over.hom] (j : W.over ⟶ V.over)
    (n : ℕ) (β : Singular.IntegralSingularHomology 2 (ComplexPoint W.over)) :
    letI : SmoothOfRelativeDimension d (W.over.left ↘ Sℂ) :=
      inferInstanceAs (SmoothOfRelativeDimension d W.over.hom)
    letI : SmoothOfRelativeDimension (d+s) (V.over.left ↘ Sℂ) :=
      inferInstanceAs (SmoothOfRelativeDimension (d+s) V.over.hom)
    Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj
        (tangentDeterminant (R := ℂ) (X := V.over.left) (d+s)) ≅
      tangentDeterminant (R := ℂ) (X := W.over.left) d) →
    Stack.gwVirtualDimension V n
        (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β) =
      Stack.gwVirtualDimension W n β + s := by
  rintro ⟨e⟩
  let _ := ComplexPoint.secondCountableTopology W.over
  let _ := ComplexPoint.secondCountableTopology V.over
  let : SmoothOfRelativeDimension d (W.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension d W.over.hom)
  let : SmoothOfRelativeDimension (d+s) (V.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension (d+s) V.over.hom)
  have hc : Singular.cohomologyMap ℤ 2 (complexAnalytification.map j)
      (tangentFirstChernClass V.over (d+s)).1 = (tangentFirstChernClass W.over d).1 := by
    rw [tangentDeterminantFirstChern V, tangentDeterminantFirstChern W]
    exact (algebraicLineBundleFirstChernClass_pullback W.over V.over d (d+s) j _).trans
      (algebraicLineBundleFirstChernClass_eq_of_iso W.over d e)
  have hp := IntegralKronecker.pairing_naturality 2 (complexAnalytification.map j)
    (tangentFirstChernClass V.over (d+s)).1 β
  rw [hc, IntegralKronecker.pairing_eq_singularKronecker,
    IntegralKronecker.pairing_eq_singularKronecker] at hp
  have h : (tangentFirstChernClass W.over d).2.2 β =
      (tangentFirstChernClass V.over (d+s)).2.2
        (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β) := hp
  let : SmoothOfRelativeDimension d W.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension d W.over.hom)
  let : SmoothOfRelativeDimension (d+s) V.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (d+s) V.over.hom)
  rw [Stack.gwVirtualDimension_eq V (d+s), Stack.gwVirtualDimension_eq W d, h]
  omega

end HodgeAtoms
