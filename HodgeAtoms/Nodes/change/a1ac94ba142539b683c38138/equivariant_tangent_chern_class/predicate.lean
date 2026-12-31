module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.CategoryTheory.Discrete.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A class `c ∈ H_T²(Y; ℂ)` is the equivariant first Chern class of the tangent bundle of `Y`
when `Y` is a smooth integral projective variety over `ℂ` with an algebraic action of the
rank-one torus whose action on complex points is the given continuous `ℂˣ` action, at least
one admissible algebraic model `V → B` of the associated bundle `E_2 ×_T Y → ℙ²` exists, and
for every admissible model (with `U` smooth, `B` and `V` smooth projective, `V → B` smooth, algebraic
coordinates on `U`, and the associated-bundle chart identities at every `u` and `x`) its
pullback to `V` is the first Chern class of the relative tangent bundle,
`c₁(T_V) - c₁(T_B)`. The existence clause is part of the predicate: without it the universal
clause could be vacuous. -/
@[blueprint "is_equivariant_tangent_chern_class"]
def IsEquivariantTangentChernClass (Y : Over S) [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] [ModObj (T).X Y]
    [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)]
    (c : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y) 2) : Prop :=
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  (∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) ∧
  ((∃ (U B : Over S) (V : Over B.left) (π : U ⟶ B) (cover : U ⊗ Y ⟶ (Over.map B.hom).obj V)
      (coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)))
      (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} 2)
      (eV : ComplexPoint ((Over.map B.hom).obj V) ≃ₜ borelApproximation (ComplexPoint Y) 2)
      (functions : Fin (2 + 1) → U.left.presheaf.obj (Opposite.op ⊤)) (m n : ℕ),
      Smooth U.hom ∧ Smooth π.left ∧ Smooth cover.left ∧ Smooth V.hom ∧
      AlgebraicGeometry.IsIntegral B.left ∧ IsProjective B.hom ∧
        SmoothOfRelativeDimension m B.hom ∧
      AlgebraicGeometry.IsIntegral ((Over.map B.hom).obj V).left ∧
        IsProjective ((Over.map B.hom).obj V).hom ∧
        SmoothOfRelativeDimension n ((Over.map B.hom).obj V).hom ∧
      (∀ (u : ComplexPoint U) (j : Fin (2 + 1)), (coordinates u).val j =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (functions j))) ∧
      BorelAssociatedBundleChart 2 U Y B V π cover coordinates eB eV) ∧
  (∀ (U B : Over S) (V : Over B.left) (π : U ⟶ B) (cover : U ⊗ Y ⟶ (Over.map B.hom).obj V)
    (coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)))
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} 2)
    (eV : ComplexPoint ((Over.map B.hom).obj V) ≃ₜ borelApproximation (ComplexPoint Y) 2)
    (functions : Fin (2 + 1) → U.left.presheaf.obj (Opposite.op ⊤)) (m n : ℕ)
    [Smooth U.hom] [Smooth π.left] [Smooth cover.left]
    [AlgebraicGeometry.IsIntegral B.left] [IsProjective B.hom] [SmoothOfRelativeDimension m B.hom]
    [AlgebraicGeometry.IsIntegral ((Over.map B.hom).obj V).left] [IsProjective ((Over.map B.hom).obj V).hom]
    [SmoothOfRelativeDimension n ((Over.map B.hom).obj V).hom] [Smooth V.hom],
    (∀ (u : ComplexPoint U) (j : Fin (2 + 1)), (coordinates u).val j =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (functions j))) →
    BorelAssociatedBundleChart 2 U Y B V π cover coordinates eB eV →
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom ⟨eV, eV.continuous⟩ :
        TopCat.of (ComplexPoint ((Over.map B.hom).obj V)) ⟶
          borelApproximation (ComplexPoint Y) 2) 2).hom c =
      complexIntegralClass (TopCat.of (ComplexPoint ((Over.map B.hom).obj V))) 2
          (tangentFirstChernClass ((Over.map B.hom).obj V) n).1 -
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap (Over.homMk V.hom rfl :
            (Over.map B.hom).obj V ⟶ B))) 2).hom
          (complexIntegralClass (TopCat.of (ComplexPoint B)) 2 (tangentFirstChernClass B m).1)))

/-- Two classes that are both the equivariant first Chern class of the tangent bundle agree:
the universal clause evaluated on one admissible model is pullback along a homeomorphism,
which is injective. -/
@[blueprint "equivariant_tangent_chern_class_unique"]
theorem equivariantTangentChernClass_unique (Y : Over S) [AlgebraicGeometry.IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] [ModObj (T).X Y] [MulAction ℂˣ (ComplexPoint Y)]
    [ContinuousSMul ℂˣ (ComplexPoint Y)] :
    ∀ c₁ c₂ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y) 2,
      IsEquivariantTangentChernClass Y c₁ → IsEquivariantTangentChernClass Y c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  obtain ⟨-, ⟨U, B, V, π, cover, coordinates, eB, eV, functions, m, n,
    hSU, hSπ, hScov, hSV, hIntB, hProjB, hDimB, hIntV, hProjV, hDimV, hcoord, hchart⟩,
    huniv⟩ := h₁
  haveI : Smooth U.hom := hSU
  haveI : Smooth π.left := hSπ
  haveI : Smooth cover.left := hScov
  haveI : Smooth V.hom := hSV
  haveI : AlgebraicGeometry.IsIntegral B.left := hIntB
  haveI : IsProjective B.hom := hProjB
  haveI : SmoothOfRelativeDimension m B.hom := hDimB
  haveI : AlgebraicGeometry.IsIntegral ((Over.map B.hom).obj V).left := hIntV
  haveI : IsProjective ((Over.map B.hom).obj V).hom := hProjV
  haveI : SmoothOfRelativeDimension n ((Over.map B.hom).obj V).hom := hDimV
  have h₁' := huniv U B V π cover coordinates eB eV functions m n hcoord hchart
  have h₂' := h₂.2.2 U B V π cover coordinates eB eV functions m n hcoord hchart
  have hinj : Function.Injective
      (fun c : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y) 2 =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨eV, eV.continuous⟩ :
            TopCat.of (ComplexPoint ((Over.map B.hom).obj V)) ⟶
              borelApproximation (ComplexPoint Y) 2) 2).hom c) := by
    have hinv : Function.LeftInverse
        (fun z =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom ⟨⇑eV.symm, eV.continuous_invFun⟩ :
              borelApproximation (ComplexPoint Y) 2 ⟶
                TopCat.of (ComplexPoint ((Over.map B.hom).obj V))) 2).hom z)
        (fun c =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom ⟨eV, eV.continuous⟩ :
              TopCat.of (ComplexPoint ((Over.map B.hom).obj V)) ⟶
                borelApproximation (ComplexPoint Y) 2) 2).hom c) :=
      fun y => HodgeAtoms.singularCohomologyMap_homeomorph_apply_symm eV 2 y
    exact hinv.injective
  exact hinj (h₁'.trans h₂'.symm)

end HodgeAtoms
