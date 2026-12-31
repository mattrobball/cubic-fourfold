module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.line_fibre_of_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.stack_curve_restriction

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every field fibre of the source family over the off-diagonal locus is a
projective line with its degree-one polarization. -/
theorem stableMap_lineFibre
    (V : SmoothProjectiveComplexVariety)
    (i : V.over ⟶ (standardProjectiveO1 5).1) [IsClosedImmersion i.left]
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
    ∀ β (_ : degOne β) (T : Scheme.{0}) (u : (U β).X.toSchPseudofunctor.obj ⟨op T⟩),
      let f₀ := u.fst.1.fiber.obj.of.obj
      let π := f₀.curve.toBase ≫ eqToHom u.fst.2
      let f := f₀.map ≫ pullback.fst V.structureMap u.fst.1.base.hom ≫ i.left ≫
        (standardProjectiveComparison 5).hom
      ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ T),
        ∃ e : pullback π t ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
          e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
            pullback.snd π t ∧
          Nonempty ((Scheme.Modules.pullback (e.inv ≫ pullback.fst π t ≫ f ≫
            (standardProjectiveComparison 5).inv)).obj (standardProjectiveO1 5).2.obj ≅
            Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) := by
  intro Ttop HQ HC P degOne X2 X2Stack UXXStack openMapXX M ev U
  intro β hβ T u f₀ π f K hK t
  let uK := ((U β).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj u
  obtain ⟨e, he, _, htw⟩ :=
    (degreeOneStableMapField 5 V i UXX hOffDiagonal β hβ K uK).2.1
  obtain ⟨q, hp, hg⟩ := stableMapRestriction_cartesian V 2 β t u.fst
  let g := uK.fst.1.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap uK.fst.1.base.hom
  refine lineFibre_of_cartesian π t f q _ hp
    (g ≫ i.left ≫ (standardProjectiveComparison 5).hom) ?_ e ?_ ?_
  · dsimp only [f]
    rw [← Category.assoc f₀.map, ← Category.assoc q, hg]
    rfl
  · rw [Proj.toSpecCoeff_def]
    exact he
  · have cancel {A B C D E : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C)
        (c : C ⟶ D) (j : D ≅ E) :
        ((a ≫ b) ≫ c ≫ j.hom) ≫ j.inv = a ≫ b ≫ c := by
      rw [Category.assoc (a ≫ b), Category.assoc c, Iso.hom_inv_id,
        Category.comp_id, Category.assoc]
    have hcomp := cancel uK.fst.1.fiber.obj.of.obj.map
      (pullback.fst V.structureMap uK.fst.1.base.hom) i.left (standardProjectiveComparison 5)
    dsimp only [g]
    erw [hcomp]
    exact htw

end HodgeAtoms
