module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.fiber_euler_degree_eq_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.geometric_fiber_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.not_equal_markings_on_off_diagonal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Homology.CochainComplexMinus
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Sigma.Interval
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.IdealSheaf.Over

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A field-valued degree-one stable map with distinct evaluations has irreducible domain. -/
@[blueprint "degree_one_stable_map_field_irreducible"]
theorem degreeOneStableMapFieldIrreducible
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
      IrreducibleSpace f.curve.total) := by
  intro Ttop HQ HC P degOne X2 X2Stack UXXStack openMapXX M ev U β hβ K _ u f
  let S : Over (Spec (CommRingCat.of ℂ)) := u.fst.1.base
  let Ω : Type := AlgebraicClosure K
  let gK : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let g : Spec (CommRingCat.of Ω) ⟶ S.left := gK ≫ eqToHom u.fst.2.symm
  have hstable : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap f :=
    u.fst.1.fiber.property.2
  have hIrr : IrreducibleSpace (f.pullback g).curve.total :=
    geometricFiberIrreducible N V.over i S f
      u.fst.1.fiber.obj.of.property hstable Ω g
      (fiberEulerDegreeEqOne N V i β hβ S u.fst.1.fiber Ω g)
      (fun E₁ σ hσ_eq hE₁m =>
        notBothMarkingsOnContractedClosed V UXX hOffDiagonal β K u Ω gK E₁ σ hσ_eq hE₁m)
  have hgSurj : AlgebraicGeometry.Surjective g := by
    have h1 : AlgebraicGeometry.Surjective gK := ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
    have h2 : AlgebraicGeometry.Surjective (eqToHom u.fst.2.symm) := inferInstance
    exact ⟨h2.surj.comp h1.surj⟩
  let p : (f.pullback g).curve.total ⟶ f.curve.total := pullback.fst f.curve.toBase g
  have hp_inst : AlgebraicGeometry.Surjective p :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.curve.toBase g).flip hgSurj
  have hU : p '' Set.univ = Set.univ := by rw [Set.image_univ, hp_inst.surj.range_eq]
  refine @IrreducibleSpace.mk _ _ ⟨?_⟩ ⟨p (Classical.arbitrary (f.pullback g).curve.total)⟩
  rw [← hU]
  exact hIrr.isPreirreducible_univ.image _ p.continuous.continuousOn

end HodgeAtoms
