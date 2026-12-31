module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.weight_one_pairing
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.fundamental_class
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.hyperplane_evaluation

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Bundle

namespace HodgeAtoms

local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
set_option quotPrecheck false in
local notation "H₂" => (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)

/-- The weight-one pairing of the image of the line under a classifying map of
signed hyperplane degree k is k. The two orientation signs cancel. -/
@[blueprint "HodgeAtoms.seidelSpinePairing"]
theorem seidelSpinePairing (k : ℤ) :
    letI : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
    letI : IsProjective (Pline).hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (Pline).left
          immersion_toBase := Category.id_comp _ }⟩⟩
    letI : ConnectedSpace (Pline).left := projective_line_connected
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    let L := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
    let D := TopCat.of (Projectivization ℂ (Fin 3 → ℂ))
    let r : L ⟶ TopCat.of (ComplexPoint Pline) :=
      TopCat.ofHom ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 1)⟩
    let baseMap : borelApproximation PUnit.{1} 2 ⟶ D :=
      TopCat.ofHom ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 2).toContinuousMap.comp
        (finiteModelProjectiveProjection PUnit.{1} 2))
    ∀ b : TopCat.of (ComplexPoint Pline) ⟶ borelApproximation PUnit.{1} 2,
      TopCat.singularCohomologyMap (r ≫ b ≫ baseMap) 2 (Projectivization.hyperplaneClass (Fin 3 → ℂ)) =
        k • Projectivization.hyperplaneClass (Fin 2 → ℂ) →
      ∀ (hρ_one : ∀ (y : PUnit.{1}) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
      (hρ_mul : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
      (hρ_cont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
      equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont
          (((H₂).map b).hom (Classical.choose (integral_complex_fundamental_class 1 Pline))) = (k : ℂ) := by
  let : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  intro L D r baseMap b h h₁ h₂ h₃
  let c := (TauCeti.uliftIntHomologyIso L 2).hom (projectiveComplexFundamentalClass 1)
  have hk : D.integralKronecker 2 (Projectivization.hyperplaneClass (Fin 3 → ℂ))
      (((H₂).map baseMap).hom (((H₂).map b).hom (((H₂).map r).hom c))) = k := by
    have he := TopCat.integralKronecker_naturality (r ≫ b ≫ baseMap) 2
      (Projectivization.hyperplaneClass (Fin 3 → ℂ)) c
    have hc : L.integralKronecker 2 (Projectivization.hyperplaneClass (Fin 2 → ℂ)) c = 1 :=
      hyperplaneClass_projectiveComplexFundamentalClass
    let ev : L.integralCohomology 2 →+ ℤ := ((L.integralKronecker 2).flip c).toAddMonoidHom
    have hc' : ev (Projectivization.hyperplaneClass (Fin 2 → ℂ)) = 1 := hc
    have heval : ev (k • Projectivization.hyperplaneClass (Fin 2 → ℂ)) = k := by
      have hh := map_zsmul ev k (Projectivization.hyperplaneClass (Fin 2 → ℂ))
      exact hh.trans ((congrArg (fun z : ℤ => k • z) hc').trans (by simp))
    rw [h] at he
    have hcomp : ((H₂).map (r ≫ b ≫ baseMap)).hom c =
        ((H₂).map baseMap).hom (((H₂).map b).hom (((H₂).map r).hom c)) := by
      rw [Functor.map_comp, Functor.map_comp]
      rfl
    exact (congrArg (D.integralKronecker 2 (Projectivization.hyperplaneClass (Fin 3 → ℂ)))
      hcomp.symm).trans (he.symm.trans heval)
  rw [equivariantDivisorPairing_point_eq_neg_hyperplane, @projectiveLine_fundamentalClass_eq_neg
      (projective_space_smooth_relative_dimension 1)
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (Pline).left
          immersion_toBase := Category.id_comp _ }⟩⟩ projective_line_connected,
    map_neg, map_neg, map_neg]
  change -((-(D.integralKronecker 2 (Projectivization.hyperplaneClass (Fin 3 → ℂ))
      (((H₂).map baseMap).hom (((H₂).map b).hom (((H₂).map r).hom c)))) : ℤ) : ℂ) = _
  rw [hk, Int.cast_neg, neg_neg]

end HodgeAtoms
