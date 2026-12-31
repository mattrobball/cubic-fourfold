module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class
import TauCeti.Topology.VectorBundle.Thom.Class
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison.projection
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.IsIntegralCapProduct
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.restrictedLinearSectionZeroLocus
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.IsIntegralCapProduct


/-!
# The cycle class of a hyperplane section of a smooth cubic fourfold

Let `X = V(F) ⊆ P^5_C` be a smooth cubic hypersurface, `T = X(C)` its complex points (a compact
complex manifold of dimension `4`, HodgeConjecture's `ComplexPoint`), and `H = V(ℓ)` a hyperplane,
`ℓ = ∑ a_j x_j`, not containing `X`. On the chart `X ∩ D₊(x_j)` the restricted linear section of
`L = O(1)|_X` is the regular function `ℓ / x_j`. The common zero set `Z(a)` of these functions is
defined for every `a` (`restrictedLinearSectionZeroLocus`); under the hypothesis that `H` does not
contain `X` it is the support `|D| = (X ∩ H)(C)` of the zero divisor of the section.

* `IsHyperplaneDivisorFundamentalClass`: a class `c ∈ H_6(|D|; ℤ)` is the fundamental class of the
  analytic divisor cycle of the section when, at every point `z` near which the section is
  `u · w^m` for a holomorphic chart `(w, w_1, w_2, w_3)` of `T` and a nowhere-zero holomorphic `u`,
  the local value of `c` in `H_6(|D|, |D| ∖ {z}; ℤ)` is `m` times the complex orientation class of
  the chart `(w_1, w_2, w_3)` of `|D|`. These are the regular points of `|D|`, and `m` is the
  vanishing multiplicity of the section along the component through `z`.
* `cochainModelComparison ℤ`: HodgeConjecture's `H^k(T; ℤ)` (where the integral first Chern
  class lives) identified with Tau Ceti's `TopCat.singularCohomology` over `ℤ`.
* `IsIntegralCapProduct`: Tau Ceti's cap product `TopCat.singularCap` of an integral cohomology
  class with a homology class (front-face/back-face formula `φ ⌢ σ = φ(σ|[0..p]) σ|[p..p+q]`).
* The main theorem: the fundamental class `[D]` exists and is unique, `c_1(L) ⌢ [T] = [D]` in
  `H_6(T; ℤ)` (so `c_1(L)` is the Poincaré dual of `[D]`), and every Poincaré dual of `[D]` has the
  same rational image as `c_1(L)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Bundle MonoidalCategory
open AlgebraicTopology.Singular
open scoped Manifold ContDiff

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules (as in
-- `singularCoefficientChange` and the cup product at `k = ℤ`); Mathlib's
-- `ModuleCat.instMonoidalLinear` then gives the monoidal linearity the cap product needs.
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

-- Mathlib's grading of `MvPolynomial` by total degree, as in `restricted_serre_bundle`.
attribute [local instance] MvPolynomial.gradedAlgebra


/-- Integral Poincaré duality is injective in degree two on `T = X(C)`: two classes in
`H^2(T; ℤ)` with the same cap product against the fundamental class `[T]` are equal. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.poincare_duality_injective"]
theorem cubicPoincareDual_unique
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom] :
    letI := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let T := TopCat.of (ComplexPoint X)
    ∀ (cT : Homology ℤ T (2 * 4)),
      (∀ (x : ComplexPoint X) (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin 4 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X) → ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 4)).hom cT =
            chartLocalClass 4 φ x hx) →
      ∀ (κ κ' : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)
        (d : Homology ℤ T 6),
        IsIntegralCapProduct T 2 6 κ cT d → IsIntegralCapProduct T 2 6 κ' cT d → κ = κ' := by
  let := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  intro X T cT hcT κ κ' d hκ hκ'
  -- `M = ComplexPoint X` is a compact Hausdorff topological 8-manifold modelled on `Fin 4 → ℂ`.
  let M := ComplexPoint X
  have : CompactSpace M := AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := X)
  have : T2Space M := AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := X)
  have hn : Module.finrank ℝ (Fin 4 → ℂ) = 8 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  -- Lift `cT ∈ H_8(T; ℤ)` to `cU ∈ H_8(T; ULift ℤ)` via the explicit chain-level isomorphism.
  let e : (TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟶
      (TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map TauCeti.uliftIntIso.hom).app
      (TopCat.toSSet.obj (TopCat.of M))
  let eHom : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) 8 :
      ModuleCat.{0} ℤ) ≅
      ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ ℤ) 8 : ModuleCat.{0} ℤ) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) _ 8).mapIso
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso TauCeti.uliftIntIso).app
        (TopCat.toSSet.obj (TopCat.of M)))
  let cU : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) 8 :
      ModuleCat.{0} ℤ) :=
    eHom.inv cT
  -- Build a `TauCeti.HomologicalOrientation M (Fin 4 → ℂ) 8` from `cU`.
  have hloc : ∀ x : M, TauCeti.IsLocalOrientation x 8
      (TauCeti.singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x 8 cU) := by
    intro x
    let φ := chartAt (Fin 4 → ℂ) x
    have hx : x ∈ φ.source := mem_chart_source (Fin 4 → ℂ) x
    have hchart := hcT x φ (IsManifold.chart_mem_maximalAtlas x) hx
    have hsurj := (chartLocalClass_zsmul_bijective 4 φ x hx).surjective
    let P := pointComplementPair x
    let eTC : P.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) 8 ≅
        P.singularHomology (ModuleCat.of ℤ ℤ) 8 :=
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) _ 8).mapIso
        (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso TauCeti.uliftIntIso).app
          (TopPair.toSSetPair.obj P))
    let eHC := relativeHomologyTauCetiIso ℤ P 8
    have hnat : P.singularHomologyπ (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) 8 ≫
        eTC.hom =
      eHom.hom ≫
        P.singularHomologyπ (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 8 := by
      have hchain := congrArg (fun η => η.app (TopPair.toSSetPair.obj P))
        ((SSetPair.chainComplexFunctorπ.{0} (ModuleCat.{0} ℤ)).naturality TauCeti.uliftIntIso.hom)
      dsimp at hchain
      have hhom := congrArg (fun f => HomologicalComplex.homologyMap f 8) hchain.symm
      rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hhom
      exact hhom
    have himg : eTC.hom
        (TauCeti.singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x 8 cU) =
        eHC.hom (chartLocalClass 4 φ x hx) := by
      rw [TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ]
      have h1 : eTC.hom ((P.singularHomologyπ (C := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 8).hom cU) =
        (P.singularHomologyπ (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 8).hom
          (eHom.hom cU) := ConcreteCategory.congr_hom hnat cU
      have hcU_inv : eHom.hom cU = cT := eHom.inv_hom_id_apply cT
      rw [hcU_inv] at h1
      change eTC.hom ((P.singularHomologyπ (C := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 8).hom cU) = _
      rw [h1]
      have h2 := ConcreteCategory.congr_hom
        (relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℤ P 8) cT
      rw [← hchart]
      exact h2.symm
    rw [TauCeti.isLocalOrientation_iff]
    intro y
    obtain ⟨n, hn_eq⟩ := hsurj (eHC.inv (eTC.hom y))
    dsimp only at hn_eq
    refine ⟨n, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso eTC.hom).injective
    rw [map_zsmul, himg, ← map_zsmul, hn_eq, Iso.inv_hom_id_apply]
  have htrans : ∀ {x y : FundamentalGroupoid M} (f : x ⟶ y),
      TauCeti.localOrientationTransport M (Fin 4 → ℂ) 8 f
        ⟨TauCeti.singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x.as 8 cU,
          hloc x.as⟩ =
        ⟨TauCeti.singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) y.as 8 cU,
          hloc y.as⟩ := by
    intro x y f
    apply Subtype.ext
    rw [TauCeti.coe_localOrientationTransport]
    dsimp only
    rw [TauCeti.singularHomologyToLocalHomology_apply,
      TauCeti.singularHomologyToLocalHomology_apply, ← ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom
      (TauCeti.localHomologyRestriction_univ_comp_localHomologyTransport
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (M := M) (E := Fin 4 → ℂ) 8 f)
      (((TopPair.ofSubset ((Set.univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) 8).hom cU)
  let o : TauCeti.HomologicalOrientation M (Fin 4 → ℂ) 8 :=
    ⟨fun x => ⟨TauCeti.singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x 8 cU,
      hloc x⟩, htrans⟩
  have hcU_eq : cU = o.fundamentalClass hn := o.eq_fundamentalClass hn (fun _ => rfl)
  -- Compare `IsIntegralCapProduct` with `poincareCapIsomorphism o hn ℤ 2 6 rfl`.
  have hbij := poincareCapIsomorphism o hn ℤ 2 6 rfl
  have hulift : TauCeti.uliftIntIso.hom =
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom := by
    ext x
    exact TauCeti.uliftIntIso_hom_apply x
  have hmatch : ∀ α : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2,
      (T.singularCap ℤ (λ_ (ModuleCat.of ℤ ℤ)).inv (λ_ (ModuleCat.of ℤ ℤ)).hom 2 6 8 rfl α).hom cT =
      ((TopCat.of M).singularCap ℤ (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
        ((ModuleCat.of ℤ ℤ ◁ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom) ≫
          (ρ_ (ModuleCat.of ℤ ℤ)).hom) 2 6 8 rfl α).hom (o.fundamentalClass hn) := by
    intro α
    let A := (TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)
    let B' := (TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)
    let D := (TopCat.of M).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℤ ℤ)).inv
    let D' := (TopCat.of M).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
    let a := (TopCat.toSSet.obj (TopCat.of M)).chainComplexPairing (λ_ (ModuleCat.of ℤ ℤ)).hom
    let a' := (TopCat.toSSet.obj (TopCat.of M)).chainComplexPairing
      ((ModuleCat.of ℤ ℤ ◁ TauCeti.uliftIntIso.hom) ≫ (ρ_ (ModuleCat.of ℤ ℤ)).hom)
    have hD : e ≫ D = D' ≫ HomologicalComplex.tensorHom (𝟙 A) e := by
      have h2 : D' ≫ HomologicalComplex.tensorHom (𝟙 A) e =
          (TopCat.of M).alexanderWhitneyDiagonal
            ((λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv ≫
              (𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ⊗ₘ TauCeti.uliftIntIso.hom)) := by
        rw [TopCat.alexanderWhitneyDiagonal_comp_tensorHom]
        dsimp only [D', e, A]
        rw [CategoryTheory.Functor.map_id]
        rfl
      rw [h2]
      have hu : (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv ≫
          (𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ⊗ₘ TauCeti.uliftIntIso.hom) =
          TauCeti.uliftIntIso.hom ≫ (λ_ (ModuleCat.of ℤ ℤ)).inv := by
        rw [MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_inv_naturality]
      dsimp only [D]
      rw [hu, TauCeti.alexanderWhitneyDiagonal_def, TauCeti.alexanderWhitneyDiagonal_def]
      simp [e]
    have ha : a' ≫ 𝟙 B' =
        ((tensorLeft (ModuleCat.of ℤ ℤ)).mapHomologicalComplex _).map e ≫ a := by
      rw [Category.comp_id]
      dsimp only [a, a', e]
      rw [SSet.whiskerLeft_chainComplexFunctor_map_app_comp_chainComplexPairing]
      congr 2
      exact (MonoidalCategory.unitors_equal (C := ModuleCat.{0} ℤ)).symm
    have hcap := TauCeti.ChainComplex.cap_naturality D a D' a' e (𝟙 A) e (𝟙 B') hD ha 2 6 8 rfl α
    have heval := ConcreteCategory.congr_hom hcap (o.fundamentalClass hn)
    have hcT_eq : (HomologicalComplex.homologyMap e 8).hom (o.fundamentalClass hn) = cT := by
      rw [← hcU_eq]
      exact eHom.inv_hom_id_apply cT
    rw [TopCat.singularCap_def, TopCat.singularCap_def, ← hulift]
    change (TauCeti.ChainComplex.cap ℤ D a 2 6 8 rfl α).hom cT =
      (TauCeti.ChainComplex.cap ℤ D' a' 2 6 8 rfl α).hom (o.fundamentalClass hn)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      HomologicalComplex.homologyMap_id, ModuleCat.id_apply] at heval
    have hα : HomologicalComplex.homologyMap
        (K := A.linearYonedaObj ℤ (𝟙_ (ModuleCat.{0} ℤ)))
        (L := A.linearYonedaObj ℤ (𝟙_ (ModuleCat.{0} ℤ)))
        ((TauCeti.ChainComplex.linearYonedaFunctor ℤ (𝟙_ (ModuleCat.{0} ℤ))).map (𝟙 A).op) 2 =
        𝟙 _ := by
      have hm : ((TauCeti.ChainComplex.linearYonedaFunctor ℤ (𝟙_ (ModuleCat.{0} ℤ))).map (𝟙 A).op) =
          𝟙 (A.linearYonedaObj ℤ (𝟙_ (ModuleCat.{0} ℤ))) :=
        CategoryTheory.Functor.map_id _ (Opposite.op A)
      rw [hm, HomologicalComplex.homologyMap_id]
    rw [hα] at heval
    change (TauCeti.ChainComplex.cap ℤ D' a' 2 6 8 rfl α).hom (o.fundamentalClass hn) =
      (TauCeti.ChainComplex.cap ℤ D a 2 6 8 rfl α).hom ((HomologicalComplex.homologyMap e 8).hom
        (o.fundamentalClass hn)) at heval
    rw [hcT_eq] at heval
    exact heval.symm
  apply hbij.injective
  dsimp only
  rw [← hmatch κ, ← hmatch κ']
  exact hκ.trans hκ'.symm


end HodgeAtoms
