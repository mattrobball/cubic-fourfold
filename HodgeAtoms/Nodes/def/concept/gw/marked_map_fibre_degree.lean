module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_fibre_nodal_and_normalization_components
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

noncomputable section

/-- The fibre degree of a marked map already over Spec C. -/
@[blueprint "marked_map_fibre_degree"]
def markedMapFibreDegree
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (η : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n) :
    AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY)) := by
  let C : Over (Spec (.of ℂ)) := Over.mk η.of.obj.curve.toBase
  let f_over : C ⟶ Over.mk sY := Over.homMk (η.of.obj.map ≫ Limits.pullback.fst _ _)
    (by
      change (η.of.obj.map ≫ Limits.pullback.fst _ _) ≫ sY = η.of.obj.curve.toBase
      rw [Category.assoc, Limits.pullback.condition, Category.comp_id, η.of.obj.w])
  let g : (∐ fun (W : irreducibleComponents C.left) =>
      Spec (C.left.residueField W.property.1.genericPoint)) ⟶ C.left :=
    Limits.Sigma.desc (fun W => C.left.fromSpecResidueField W.property.1.genericPoint)
  let insts := private_decl% (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η)
  let hqc : QuasiCompact g := insts.2.2.2.2.1
  let hqs : QuasiSeparated g := insts.2.2.2.2.2.1
  letI : QuasiCompact g := hqc
  letI : QuasiSeparated g := hqs
  let N := Scheme.Hom.normalization g
  let nu : N ⟶ C.left := Scheme.Hom.fromNormalization g
  let hNoeth : IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
  letI : IsNoetherian N := hNoeth
  let c_C : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint C) :=
    ∑ᶠ (W : irreducibleComponents N),
      let C_W : Over (Spec (.of ℂ)) :=
        Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ nu) ≫ η.of.obj.curve.toBase)
      let nu_W : C_W ⟶ C :=
        Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ nu) rfl
      let hW := insts.2.2.2.2.2.2.2 hqc hqs hNoeth W
      let c_W : AlgebraicTopology.Singular.IntegralSingularHomology 2
          (AlgebraicGeometry.ComplexPoint C_W) :=
        (HodgeAtoms.IntegralKronecker.homologyComparison
          (TopCat.of (AlgebraicGeometry.ComplexPoint C_W)) 2).symm
            (Classical.choose (@HodgeAtoms.integral_complex_fundamental_class 1 C_W
              hW.1 hW.2.1 hW.2.2))
      HodgeAtoms.IntegralKronecker.integralHomologyMap 2
        (AlgebraicGeometry.complexAnalytification.map nu_W) c_W
  let f_star_c := HodgeAtoms.IntegralKronecker.integralHomologyMap 2
    (AlgebraicGeometry.complexAnalytification.map f_over) c_C
  exact f_star_c

end

end HodgeAtoms
