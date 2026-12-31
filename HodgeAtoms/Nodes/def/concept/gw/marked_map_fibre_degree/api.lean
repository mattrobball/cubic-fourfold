module

public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
import all HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The fibre degree is computed by a family of integral classes with the standard
chart normalization on every irreducible component of the normalization. -/
theorem markedMapFibreDegree_exists_fundamental
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (η : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n) :
  let C : Over (Spec (.of ℂ)) := Over.mk η.of.obj.curve.toBase
  let f_over : C ⟶ Over.mk sY := Over.homMk (η.of.obj.map ≫ Limits.pullback.fst _ _)
    (by
      change (η.of.obj.map ≫ Limits.pullback.fst _ _) ≫ sY = η.of.obj.curve.toBase
      rw [Category.assoc, Limits.pullback.condition, Category.comp_id, η.of.obj.w])
  let g : (∐ fun (W : irreducibleComponents C.left) =>
      Spec (C.left.residueField W.property.1.genericPoint)) ⟶ C.left :=
    Limits.Sigma.desc (fun W => C.left.fromSpecResidueField W.property.1.genericPoint)
  let insts := Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η
  let hqc : QuasiCompact g := insts.2.2.2.2.1
  let hqs : QuasiSeparated g := insts.2.2.2.2.2.1
  letI : QuasiCompact g := hqc
  letI : QuasiSeparated g := hqs
  let N := Scheme.Hom.normalization g
  let nu : N ⟶ C.left := Scheme.Hom.fromNormalization g
  let hNoeth : AlgebraicGeometry.IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
  letI : AlgebraicGeometry.IsNoetherian N := hNoeth
  let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
    Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ nu) ≫ η.of.obj.curve.toBase)
  let i (W : irreducibleComponents N) : D W ⟶ C :=
    Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ nu) rfl
  ∃ c : ∀ W, Homology ℤ (TopCat.of (ComplexPoint (D W))) 2,
    (∀ W,
      letI : SmoothOfRelativeDimension 1 (D W).hom :=
        (insts.2.2.2.2.2.2.2 hqc hqs hNoeth W).1
      letI : IsProjective (D W).hom :=
        (insts.2.2.2.2.2.2.2 hqc hqs hNoeth W).2.1
      ∀ (x : ComplexPoint (D W)) (φ : OpenPartialHomeomorph (ComplexPoint (D W)) (Fin 1 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint (D W)) →
        ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom (c W) =
            chartLocalClass 1 φ x hx) ∧
    markedMapFibreDegree Y sY n η =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f_over)
        (∑ᶠ W, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
            (c W))) := by
  intro C f_over g insts hqc hqs N nu hNoeth D i
  refine ⟨_, fun W =>
    let hW := insts.2.2.2.2.2.2.2 hqc hqs hNoeth W
    (Classical.choose_spec
      (@integral_complex_fundamental_class 1 (D W) hW.1 hW.2.1 hW.2.2)).1, ?_⟩
  rfl

/-- The fibre degree is the pushforward of the finsum of ExistsUnique chooses of
`integral_complex_fundamental_class` on the normalization components (matches the sealed def). -/
theorem markedMapFibreDegree_eq_finsum_fundamental_choose
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (η : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n) :
  let C : Over (Spec (.of ℂ)) := Over.mk η.of.obj.curve.toBase
  let f_over : C ⟶ Over.mk sY := Over.homMk (η.of.obj.map ≫ Limits.pullback.fst _ _)
    (by
      change (η.of.obj.map ≫ Limits.pullback.fst _ _) ≫ sY = η.of.obj.curve.toBase
      rw [Category.assoc, Limits.pullback.condition, Category.comp_id, η.of.obj.w])
  let g : (∐ fun (W : irreducibleComponents C.left) =>
      Spec (C.left.residueField W.property.1.genericPoint)) ⟶ C.left :=
    Limits.Sigma.desc (fun W => C.left.fromSpecResidueField W.property.1.genericPoint)
  let insts := Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η
  let hqc : QuasiCompact g := insts.2.2.2.2.1
  let hqs : QuasiSeparated g := insts.2.2.2.2.2.1
  letI : QuasiCompact g := hqc
  letI : QuasiSeparated g := hqs
  let N := Scheme.Hom.normalization g
  let nu : N ⟶ C.left := Scheme.Hom.fromNormalization g
  let hNoeth : AlgebraicGeometry.IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
  letI : AlgebraicGeometry.IsNoetherian N := hNoeth
  let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
    Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ nu) ≫ η.of.obj.curve.toBase)
  let i (W : irreducibleComponents N) : D W ⟶ C :=
    Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ nu) rfl
  markedMapFibreDegree Y sY n η =
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f_over)
      (∑ᶠ W, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W))
        ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
          (Classical.choose
            (@integral_complex_fundamental_class 1 (D W)
              (insts.2.2.2.2.2.2.2 hqc hqs hNoeth W).1
              (insts.2.2.2.2.2.2.2 hqc hqs hNoeth W).2.1
              (insts.2.2.2.2.2.2.2 hqc hqs hNoeth W).2.2)))) := by
  intro C f_over g insts hqc hqs N nu hNoeth D i
  rfl

end HodgeAtoms

