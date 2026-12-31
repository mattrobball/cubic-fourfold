module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild1
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.ambient_euler_exact_flf_of_charts

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- Let R = ℂ[x₀,x₁,x₂,x₃,x₄,x₅] with deg(xᵢ)=1, let P = Proj(R), and let O_P(k) be the sheaf associated with R(k). On Uⱼ = D₊(xⱼ), put uᵢⱼ = xᵢ/xⱼ for i ≠ j and uⱼⱼ = 1, and let ℓⱼ be the standard local frame of O_P(−1); let e₀,…,e₅ label the six direct-sum factors. The formulas ε((aᵢℓⱼ)ᵢ) = Σᵢ uᵢⱼ aᵢ and ρ(d uᵢⱼ) = (eᵢ − uᵢⱼ eⱼ)ℓⱼ for i ≠ j agree on overlaps and define the canonical O_P-linear maps ε : O_P(−1)⊕⁶ → O_P and ρ : Ω¹_{P/ℂ} → O_P(−1)⊕⁶. Then 0 → Ω¹_{P/ℂ} → O_P(−1)⊕⁶ → O_P → 0 is exact; all three sheaves are locally free and the sequence is locally split. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence"]
theorem ambient_euler_sequence :
    let T : (Proj A : Scheme).Modules := Proj.twistingSheaf A (-1 : ℤ)
    let S : (Proj A : Scheme).Modules := (∐ fun (_ : Fin 6) => T)
    let O : (Proj A : Scheme).Modules := SheafOfModules.unit (Proj A : Scheme).ringCatSheaf
    let Ω : (Proj A : Scheme).Modules := (letI : ((Proj A : Scheme)).Over (Spec (CommRingCat.of ℂ))
          := ⟨(Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
          (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom))⟩; ((Proj A : Scheme)).relativeDifferentials ℂ)
    ∃ (ε : S ⟶ O) (ρ : Ω ⟶ S) (hcomp : ρ ≫ ε = 0),
      (∀ j : Fin 6,
        ∃ iOver : (SheafOfModules.overFunctor (Proj A : Scheme).ringCatSheaf (Proj.basicOpen A (MvPolynomial.X j))).obj S ≅
                (∐ fun (_ : Fin 6) => T.over (Proj.basicOpen A (MvPolynomial.X j))),
          (∀ k : Fin 6,
            (SheafOfModules.overFunctor (Proj A : Scheme).ringCatSheaf (Proj.basicOpen A (MvPolynomial.X j))).map
              (Sigma.ι (fun (_ : Fin 6) => T) k)
              ≫ iOver.hom =
              Sigma.ι (fun (_ : Fin 6) => T.over (Proj.basicOpen A (MvPolynomial.X j))) k) ∧
          ∃ iCot :
              (∐ fun (_ : Fin 6) =>
                  (Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.obj (T.over (Proj.basicOpen A (MvPolynomial.X j)))) ≅
                (Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).obj S,
            (∀ k : Fin 6,
              Sigma.ι (fun (_ : Fin 6) => (Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.obj (T.over (Proj.basicOpen A (MvPolynomial.X j)))) k
                ≫ iCot.hom =
                ((Scheme.Modules.overFunctorEquiv (Proj.basicOpen A (MvPolynomial.X j))).app T).hom ≫
                  (Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map
                    (Sigma.ι (fun (_ : Fin 6) => T) k)) ∧
            (((Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.mapIso iOver.symm
                ≪≫ (Scheme.Modules.overFunctorEquiv (Proj.basicOpen A (MvPolynomial.X j))).app S).hom ≫ (Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map ε
                ≫
                ((Scheme.Modules.overFunctorEquiv (Proj.basicOpen A (MvPolynomial.X j))).app O).inv = evaluationChartArrow j) ∧
            ((Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map ρ ≫ iCot.inv =
                (cotangentChartFrame j).inv ≫ cotangentChartLocalArrow j)) ∧
      (ShortComplex.mk ρ ε hcomp).ShortExact ∧
      (Scheme.Modules.isFiniteLocallyFree (Proj A : Scheme) Ω ∧
       Scheme.Modules.isFiniteLocallyFree (Proj A : Scheme) S ∧
       Scheme.Modules.isFiniteLocallyFree (Proj A : Scheme) O) ∧
      (∀ j : Fin 6,
        Nonempty ((ShortComplex.mk ρ ε hcomp).map
                (Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι)).Splitting) := by
  have assemble {X Y : Type} {P Q : X → Y → Prop} {R : ∀ x y, Q x y → Prop}
      (maps : ∃! x, ∃! y, P x y)
      (exactness : ∀ x y, P x y → ∃ h : Q x y, R x y h) :
      ∃ x y, ∃ h : Q x y, P x y ∧ R x y h := by
    obtain ⟨x, ⟨y, hxy, _⟩, _⟩ := maps
    obtain ⟨h, he⟩ := exactness x y hxy
    exact ⟨x, y, h, hxy, he⟩
  exact assemble euler_maps_glue ambientEulerExactFlfOfCharts
