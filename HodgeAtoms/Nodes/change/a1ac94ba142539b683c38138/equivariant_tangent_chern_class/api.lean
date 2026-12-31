module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.predicate
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.predicate
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.integral_tangent_first_chern_class_map_iso
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Given one admissible model of the second Borel approximation of `Y` and a comparison
of every admissible model with it, the equivariant first Chern class of the tangent bundle
exists. This is the assembly of the existence and comparison steps: define the class in Borel
cohomology by pulling the relative tangent Chern class back along the total homeomorphism of
the chosen model, and transport it to every model by the comparison isomorphism. -/
theorem equivariantTangentChernClass_exists_of_model_comparison
    (Y : Over S) [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [ModObj (T).X Y] [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    {U₀ B₀ : Over S} {V₀ : Over B₀.left}
    {π₀ : U₀ ⟶ B₀}
    {cover₀ : U₀ ⊗ Y ⟶ (Over.map B₀.hom).obj V₀}
    {coordinates₀ : ComplexPoint U₀ ≃ₜ (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ))}
    {eB₀ : ComplexPoint B₀ ≃ₜ borelApproximation PUnit.{1} 2}
    {eV₀ : ComplexPoint ((Over.map B₀.hom).obj V₀) ≃ₜ
      borelApproximation (ComplexPoint Y) 2}
    {functions₀ : Fin (2 + 1) → U₀.left.presheaf.obj (Opposite.op ⊤)}
    {m₀ n₀ : ℕ}
    (hM : Smooth U₀.hom ∧ Smooth π₀.left ∧ Smooth cover₀.left ∧ Smooth V₀.hom ∧
      AlgebraicGeometry.IsIntegral B₀.left ∧ IsProjective B₀.hom ∧
        SmoothOfRelativeDimension m₀ B₀.hom ∧
      AlgebraicGeometry.IsIntegral ((Over.map B₀.hom).obj V₀).left ∧
        IsProjective ((Over.map B₀.hom).obj V₀).hom ∧
        SmoothOfRelativeDimension n₀ ((Over.map B₀.hom).obj V₀).hom ∧
      (∀ (u : ComplexPoint U₀) (j : Fin (2 + 1)), (coordinates₀ u).val j =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (functions₀ j))) ∧
      BorelAssociatedBundleChart 2 U₀ Y B₀ V₀ π₀ cover₀ coordinates₀ eB₀ eV₀)
    (hcmp : ∀ (U B : Over S) (V : Over B.left) (π : U ⟶ B)
      (cover : U ⊗ Y ⟶ (Over.map B.hom).obj V)
      (coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)))
      (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} 2)
      (eV : ComplexPoint ((Over.map B.hom).obj V) ≃ₜ
        borelApproximation (ComplexPoint Y) 2)
      (functions : Fin (2 + 1) → U.left.presheaf.obj (Opposite.op ⊤)) (m n : ℕ)
      [Smooth U.hom] [Smooth π.left] [Smooth cover.left]
      [AlgebraicGeometry.IsIntegral B.left] [IsProjective B.hom]
      [SmoothOfRelativeDimension m B.hom]
      [AlgebraicGeometry.IsIntegral ((Over.map B.hom).obj V).left]
      [IsProjective ((Over.map B.hom).obj V).hom]
      [SmoothOfRelativeDimension n ((Over.map B.hom).obj V).hom] [Smooth V.hom],
      (∀ (u : ComplexPoint U) (j : Fin (2 + 1)), (coordinates u).val j =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (functions j))) →
      BorelAssociatedBundleChart 2 U Y B V π cover coordinates eB eV →
      ∃ (a : (Over.map B.hom).obj V ≅ (Over.map B₀.hom).obj V₀)
        (b : B ≅ B₀),
        (a.hom ≫ (Over.homMk V₀.hom rfl :
            (Over.map B₀.hom).obj V₀ ⟶ B₀) =
          (Over.homMk V.hom rfl :
            (Over.map B.hom).obj V ⟶ B) ≫ b.hom) ∧
        (TopCat.ofHom (Point.continuousMap a.hom) ≫
          (TopCat.ofHom ⟨eV₀, eV₀.continuous⟩ :
            TopCat.of (ComplexPoint ((Over.map B₀.hom).obj V₀)) ⟶
              borelApproximation (ComplexPoint Y) 2) =
          (TopCat.ofHom ⟨eV, eV.continuous⟩ :
            TopCat.of (ComplexPoint ((Over.map B.hom).obj V)) ⟶
              borelApproximation (ComplexPoint Y) 2))) :
    ∃ c : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y) 2,
      IsEquivariantTangentChernClass Y c := by
  classical
  have hM' := hM
  obtain ⟨hSU₀, hSπ₀, hScov₀, hSV₀, hIntB₀, hProjB₀, hDimB₀,
    hIntV₀, hProjV₀, hDimV₀, hcoord₀, hchart₀⟩ := hM'
  have : Smooth U₀.hom := hSU₀
  have : Smooth π₀.left := hSπ₀
  have : Smooth cover₀.left := hScov₀
  have : Smooth V₀.hom := hSV₀
  have : AlgebraicGeometry.IsIntegral B₀.left := hIntB₀
  have : IsProjective B₀.hom := hProjB₀
  have : SmoothOfRelativeDimension m₀ B₀.hom := hDimB₀
  have : AlgebraicGeometry.IsIntegral ((Over.map B₀.hom).obj V₀).left := hIntV₀
  have : IsProjective ((Over.map B₀.hom).obj V₀).hom := hProjV₀
  have : SmoothOfRelativeDimension n₀ ((Over.map B₀.hom).obj V₀).hom := hDimV₀
  let D₀ : (TopCat.of (ComplexPoint ((Over.map B₀.hom).obj V₀))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    complexIntegralClass (TopCat.of (ComplexPoint ((Over.map B₀.hom).obj V₀))) 2
        (tangentFirstChernClass ((Over.map B₀.hom).obj V₀) n₀).1 -
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap (Over.homMk V₀.hom rfl :
          (Over.map B₀.hom).obj V₀ ⟶ B₀)) :
          TopCat.of (ComplexPoint ((Over.map B₀.hom).obj V₀)) ⟶
            TopCat.of (ComplexPoint B₀)) 2).hom
        (complexIntegralClass (TopCat.of (ComplexPoint B₀)) 2
          (tangentFirstChernClass B₀ m₀).1)
  let c : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y) 2 :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom ⟨⇑eV₀.symm, eV₀.continuous_invFun⟩ :
        borelApproximation (ComplexPoint Y) 2 ⟶
          TopCat.of (ComplexPoint ((Over.map B₀.hom).obj V₀))) 2).hom D₀
  have h₀ : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom ⟨eV₀, eV₀.continuous⟩ :
        TopCat.of (ComplexPoint ((Over.map B₀.hom).obj V₀)) ⟶
          borelApproximation (ComplexPoint Y) 2) 2).hom c = D₀ :=
    HodgeAtoms.singularCohomologyMap_homeomorph_apply_symm eV₀.symm 2 D₀
  refine ⟨c, ?_, ?_, ?_⟩
  · exact _action
  · exact ⟨U₀, B₀, V₀, π₀, cover₀, coordinates₀, eB₀, eV₀, functions₀, m₀, n₀, hM⟩
  · intro U B V π cover coordinates eB eV functions m n hSU hSπ hScov hIntB hProjB hDimB hIntV hProjV hDimV hSV hcoord hchart
    have : Smooth U.hom := hSU
    have : Smooth π.left := hSπ
    have : Smooth cover.left := hScov
    have : Smooth V.hom := hSV
    have : AlgebraicGeometry.IsIntegral B.left := hIntB
    have : IsProjective B.hom := hProjB
    have : SmoothOfRelativeDimension m B.hom := hDimB
    have : AlgebraicGeometry.IsIntegral ((Over.map B.hom).obj V).left := hIntV
    have : IsProjective ((Over.map B.hom).obj V).hom := hProjV
    have : SmoothOfRelativeDimension n ((Over.map B.hom).obj V).hom := hDimV
    obtain ⟨a, b, hs, he⟩ := hcmp U B V π cover coordinates eB eV functions m n hcoord hchart
    have hCa := complexIntegralClass_tangentFirstChernClass_map_iso
      ((Over.map B.hom).obj V) ((Over.map B₀.hom).obj V₀) n n₀ a
    have hCb := complexIntegralClass_tangentFirstChernClass_map_iso B B₀ m m₀ b
    let Fa : TopCat.of (ComplexPoint ((Over.map B.hom).obj V)) ⟶
        TopCat.of (ComplexPoint ((Over.map B₀.hom).obj V₀)) :=
      TopCat.ofHom (Point.continuousMap a.hom)
    let Fb : TopCat.of (ComplexPoint B) ⟶ TopCat.of (ComplexPoint B₀) :=
      TopCat.ofHom (Point.continuousMap b.hom)
    let Fp : TopCat.of (ComplexPoint ((Over.map B.hom).obj V)) ⟶
        TopCat.of (ComplexPoint B) :=
      TopCat.ofHom (Point.continuousMap (Over.homMk V.hom rfl :
        (Over.map B.hom).obj V ⟶ B))
    let Fp₀ : TopCat.of (ComplexPoint ((Over.map B₀.hom).obj V₀)) ⟶
        TopCat.of (ComplexPoint B₀) :=
      TopCat.ofHom (Point.continuousMap (Over.homMk V₀.hom rfl :
        (Over.map B₀.hom).obj V₀ ⟶ B₀))
    have hcomp_point : ∀ {A C D : Over S} (f : A ⟶ C) (g : C ⟶ D),
        TopCat.ofHom (Point.continuousMap f) ≫ TopCat.ofHom (Point.continuousMap g) =
          TopCat.ofHom (Point.continuousMap (f ≫ g)) := by
      intro A C D f g
      rw [← TopCat.ofHom_comp]
      congr 1
    have hp : Fa ≫ Fp₀ = Fp ≫ Fb := by
      have h1 : Fa ≫ Fp₀ = TopCat.ofHom (Point.continuousMap (a.hom ≫
          (Over.homMk V₀.hom rfl :
            (Over.map B₀.hom).obj V₀ ⟶ B₀))) := hcomp_point a.hom _
      have h2 : Fp ≫ Fb = TopCat.ofHom (Point.continuousMap
          ((Over.homMk V.hom rfl :
            (Over.map B.hom).obj V ⟶ B) ≫ b.hom)) := hcomp_point _ b.hom
      rw [h1, h2]
      exact congrArg (fun f => TopCat.ofHom (Point.continuousMap f)) hs
    have h₁ : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨eV, eV.continuous⟩ :
          TopCat.of (ComplexPoint ((Over.map B.hom).obj V)) ⟶
            borelApproximation (ComplexPoint Y) 2) 2).hom c =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) Fa 2).hom D₀ := by
      rw [← he]
      rw [TopCat.singularCohomologyMap_comp_apply]
      rw [h₀]
    have h₂ : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) Fa 2).hom D₀ =
        complexIntegralClass (TopCat.of (ComplexPoint ((Over.map B.hom).obj V))) 2
            (tangentFirstChernClass ((Over.map B.hom).obj V) n).1 -
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) Fp 2).hom
            (complexIntegralClass (TopCat.of (ComplexPoint B)) 2
              (tangentFirstChernClass B m).1) := by
      dsimp only [D₀]
      rw [map_sub]
      rw [hCa]
      congr 1
      calc
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) Fa 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) Fp₀ 2).hom
            (complexIntegralClass (TopCat.of (ComplexPoint B₀)) 2
              (tangentFirstChernClass B₀ m₀).1))
            = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (Fa ≫ Fp₀) 2).hom
                (complexIntegralClass (TopCat.of (ComplexPoint B₀)) 2
                  (tangentFirstChernClass B₀ m₀).1) := by
              rw [TopCat.singularCohomologyMap_comp_apply]
        _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (Fp ≫ Fb) 2).hom
                (complexIntegralClass (TopCat.of (ComplexPoint B₀)) 2
                  (tangentFirstChernClass B₀ m₀).1) := by
              rw [hp]
        _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) Fp 2).hom
                ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                  (M := ModuleCat.of ℂ ℂ) Fb 2).hom
                  (complexIntegralClass (TopCat.of (ComplexPoint B₀)) 2
                    (tangentFirstChernClass B₀ m₀).1)) := by
              rw [TopCat.singularCohomologyMap_comp_apply]
        _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) Fp 2).hom
                (complexIntegralClass (TopCat.of (ComplexPoint B)) 2
                  (tangentFirstChernClass B m).1) := by
              rw [hCb]
    exact h₁.trans h₂

end HodgeAtoms
