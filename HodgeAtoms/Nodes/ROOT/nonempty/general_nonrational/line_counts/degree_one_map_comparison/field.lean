module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_automorphisms
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Sigma.Interval
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Field-valued degree-one stable maps with distinct evaluations are embedded lines. -/
@[blueprint "degree_one_stable_map_field"]
theorem degreeOneStableMapField
    (N : ℕ) (V : SmoothProjectiveComplexVariety)
    (i : V.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (UXX : (schemePower V.over 2).left.Opens)
    (hOffDiagonal : Disjoint (UXX : Set (schemePower V.over 2).left)
      (Set.range (schemePowerLift V.over 2 (fun _ => 𝟙 V.over)).left)) :
    let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint V.over)
    let HQ : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let P : HC 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ Ttop).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Ttop).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ Ttop).1).hom).hom
        (hyperplaneClass V.over i : HQ 2)
    let degOne (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        Prop :=
      (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint V.over) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) = 1
    let X2 := schemePower V.over 2
    let X2Stack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack X2.left, schemeStackMap X2.hom⟩
    let UXXStack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩
    let openMapXX : StackOver.Hom UXXStack X2Stack :=
      StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun T a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)
    let M (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver (Spec (CommRingCat.of ℂ)) :=
      stableMapDMRealization V 2 β
    let ev (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver.Hom (M β) X2Stack :=
      evaluationProductMorphism V 2 β
    let U (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver (Spec (CommRingCat.of ℂ)) :=
      StackOver.twoFibreProduct (ev β) openMapXX
    (∀ β (_ : degOne β) (K : Type) [Field K]
      (u : (U β).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let f := u.fst.1.fiber.obj.of.obj
      IrreducibleSpace f.curve.total ∧
      (∃ e : f.curve.total ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
        e.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) =
          f.curve.toBase ≫ eqToHom u.fst.2 ∧
        IsClosedImmersion f.map ∧
        Nonempty
          ((Scheme.Modules.pullback
              (e.inv ≫ f.map ≫ pullback.fst V.structureMap u.fst.1.base.hom ≫ i.left)).obj
            (standardProjectiveO1 N).2.obj ≅
            Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)) ∧
      Subsingleton (Aut u) ∧ Subsingleton (Aut u.fst)) := by
  intro Ttop HQ HC P degOne X2 X2Stack UXXStack openMapXX M ev U
  intro β hβ K hK u f
  have hIrreducible : IrreducibleSpace f.curve.total :=
    degreeOneStableMapFieldIrreducible N V i UXX hOffDiagonal β hβ K u
  have hLine := degreeOneStableMapFieldEmbedding N V i UXX β hβ K u hIrreducible
  rcases hLine with ⟨e, hBase, hMap, hTwist⟩
  have hAut := stableMapOpenObjectAutomorphismsOfClosedImmersion V UXX β K u hMap
  exact ⟨hIrreducible, ⟨⟨e, hBase, hMap, hTwist⟩, hAut.1, hAut.2⟩⟩

end HodgeAtoms
