module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.incidence_patch_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.off_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.stack_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.stack_line_fibre

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The source, markings, incidence map and polarized fibres of a degree-one stable map
over the off-diagonal open give the data of a good line family over the test scheme. -/
theorem stableMap_goodLineData
    (V : SmoothProjectiveComplexVariety)
    (i : V.over ⟶ (standardProjectiveO1 5).1) [IsClosedImmersion i.left] :
    let j := i.left ≫ (standardProjectiveComparison 5).hom
    ∀ (hj : j ≫ incidenceToBaseP5 = V.over.hom)
      (i₂ : (schemePower V.over 2).left ⟶ pullback incidenceToBaseP5 incidenceToBaseP5)
      (h₀ : i₂ ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
        WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ j)
      (h₁ : i₂ ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
        WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ j),
    let UXX := i₂ ⁻¹ᵁ incidenceOpenP5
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
      let s := eqToHom u.fst.2.symm ≫ u.fst.1.base.hom
      let σ (k : Fin 2) := eqToHom u.fst.2.symm ≫ f₀.curve.marking k
      IsProper π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧
      f ≫ incidenceToBaseP5 = π ≫ s ∧
      (∀ k, σ k ≫ π = 𝟙 T) ∧
      (∃ w : T ⟶ Inc,
        w ≫ openImmP5 = pt (yoneda.obj UXX.toScheme) u.snd ≫ UXX.ι ≫ i₂ ∧
        w ≫ structureInc = s ∧
        w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 = σ 0 ≫ f ∧
        w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 = σ 1 ≫ f) ∧
      ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ T),
        ∃ e : pullback π t ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
          e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
            pullback.snd π t ∧
          Nonempty ((Scheme.Modules.pullback (e.inv ≫ pullback.fst π t ≫ f ≫
            (standardProjectiveComparison 5).inv)).obj (standardProjectiveO1 5).2.obj ≅
            Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) := by
  intro j hj i₂ h₀ h₁ UXX Ttop HQ HC P degOne X2 X2Stack UXXStack openMapXX M ev U
    β hβ T u f₀ π f s σ
  have off : Disjoint (UXX : Set X2.left)
      (Set.range (schemePowerLift V.over 2 (fun _ => 𝟙 V.over)).left) :=
    offDiagonal_schemePower_two V.over incidenceToBaseP5 j i₂ h₀ h₁
  have rebase {A B : Scheme.{0}} (G : TauCeti.AlgebraicGeometry.PointedPrestableFamily A 2)
      (e : A = B) :
      IsProper (G.toBase ≫ eqToHom e) ∧ Flat (G.toBase ≫ eqToHom e) ∧
      LocallyOfFinitePresentation (G.toBase ≫ eqToHom e) ∧
      ∀ k, (eqToHom e.symm ≫ G.marking k) ≫ (G.toBase ≫ eqToHom e) = 𝟙 B := by
    subst B
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact ⟨inferInstance, inferInstance, inferInstance, G.marking_comp_toBase⟩
  have cancelBase {A B C D : Scheme.{0}} (a : C ⟶ A) (e : A = B) (b : A ⟶ D) :
      (a ≫ eqToHom e) ≫ eqToHom e.symm ≫ b = a ≫ b := by
    subst B
    simp
  obtain ⟨hp, hfl, hlfp, hσ⟩ := rebase f₀.curve u.fst.2
  refine ⟨hp, hfl, hlfp, ?_, hσ, ?_,
    stableMap_lineFibre V i UXX off β hβ T u⟩
  · change (f₀.map ≫ pullback.fst V.structureMap u.fst.1.base.hom ≫ j) ≫
      incidenceToBaseP5 = (f₀.curve.toBase ≫ eqToHom u.fst.2) ≫
        eqToHom u.fst.2.symm ≫ u.fst.1.base.hom
    refine Eq.trans ?_ (cancelBase f₀.curve.toBase u.fst.2 u.fst.1.base.hom).symm
    rw [Category.assoc, Category.assoc, hj]
    change f₀.map ≫ pullback.fst V.structureMap u.fst.1.base.hom ≫ V.structureMap = _
    exact (congrArg (f₀.map ≫ ·) (pullback.condition (f := V.structureMap)
      (g := u.fst.1.base.hom))).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ u.fst.1.base.hom) f₀.w))
  · obtain ⟨w, hw, hs, ha, hb⟩ := stableMap_incidentPair V j hj i₂ h₀ h₁ β T u
    refine ⟨w, hw, hs, ?_, ?_⟩
    · exact ha.trans (Category.assoc _ _ f).symm
    · exact hb.trans (Category.assoc _ _ f).symm

end HodgeAtoms
