module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Separation.GDelta
import SymplecticGeometry.Topology.VectorBundle.Thom.CupEulerClass
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_complex_thom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_tail

open CategoryTheory MonoidalCategory

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- Cup product with the Euler class of a complex Thom class over a compact base is injective
in degree `2 * j` when the cohomology of the complement of the zero section vanishes in
degree `2 * j + 1`: the Thom map is bijective by the Thom isomorphism over a compact base,
and the Gysin sequence gives injectivity. -/
theorem singularCup_eulerClass_injective_of_isThomClass_of_isZero
    {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    {j : ℕ} (hF : Module.finrank ℝ F = 2)
    (hvanish : CategoryTheory.Limits.IsZero
      (((TauCeti.thomPair F E).snd).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * j + 1)))
    {u : (TauCeti.thomPair F E).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ F)}
    (hu : TauCeti.IsThomClass F E u) :
    Function.Injective
      (((TopCat.of B).singularCup ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv
          (ρ_ (ModuleCat.of ℂ ℂ)).hom (2 * j) (Module.finrank ℝ F) (2 * j + 2)
          (by rw [hF])).flip
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) F E
          (Module.finrank ℝ F) u)) := by
  have hm : 2 * j + Module.finrank ℝ F = 2 * j + 2 := by rw [hF]
  exact TauCeti.injective_singularCup_eulerClass (n := Module.finrank ℝ F) (p := 2 * j)
    (l := 2 * j + 1) (m := 2 * j + 2) (by omega) hm u
    (TauCeti.bijective_thomMap_of_compactSpace (ModuleCat.of ℂ ℂ) (2 * j) (2 * j + 2) hm
      hu).1 hvanish

@[blueprint "topological_power_gysin_step"]
theorem topologicalChernClass_cup_injective_of_zeroSectionCompl_isZero
    (n j : ℕ) (hj : j < n)
    (hvanish : CategoryTheory.Limits.IsZero
      (((TauCeti.thomPair ℂ (weightOneLineBundle n).Fiber).snd).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * j + 1))) :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let HP : ℕ → Type := fun d ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) d).obj (Opposite.op P)
    let t : HP 2 := complexIntegralClass P 2
      ((cochainModelComparison ℤ P 2).inv
        (integralLineFirstChernClass
          (TauCeti.ComplexProjectiveSpace n) ℂ (weightOneLineBundle n).Fiber
          (Module.finrank_self ℂ)))
    Function.Injective (fun x : HP (2 * j) =>
      P.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        (2 * j) 2 (2 * (j + 1)) (by omega) x t) := by
  -- Real structure on the weight-one line bundle, obtained by restriction of scalars.
  letI : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
  letI (_b : TauCeti.ComplexProjectiveSpace n) :
      Module ℝ ((weightOneLineBundle n).Fiber _b) :=
    Module.restrictScalars ℝ ℂ ((weightOneLineBundle n).Fiber _b)
  letI : IsScalarTower ℝ ℂ ℂ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI (_b : TauCeti.ComplexProjectiveSpace n) :
      IsScalarTower ℝ ℂ ((weightOneLineBundle n).Fiber _b) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : FiniteDimensional ℂ ℂ := Module.finite_of_finrank_pos (by simp)
  letI : FiniteDimensional ℝ ℂ := Module.Finite.trans ℂ ℂ
  letI : VectorBundle ℝ ℂ (weightOneLineBundle n).Fiber :=
    VectorBundle.restrictScalars ℝ ℂ ℂ (weightOneLineBundle n).Fiber
  have hd : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  have hd2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hr : 2 * Module.finrank ℂ ℂ = 1 + 1 := by simp [Module.finrank_self]
  -- The complex orientation of the weight-one line bundle, reindexed to `Fin (1 + 1)`.
  let o : TauCeti.VectorBundleOrientation ℂ (weightOneLineBundle n).Fiber (Fin (1 + 1)) :=
    TauCeti.VectorBundleOrientation.reindex (finCongr hr)
      (TauCeti.VectorBundleOrientation.complex ℂ (weightOneLineBundle n).Fiber)
  obtain ⟨u, hu, he⟩ := exists_isThomClass_euler_eq_complexIntegralClass
    (B := TauCeti.ComplexProjectiveSpace n) (F := ℂ)
    (E := (weightOneLineBundle n).Fiber) (r := 1) o hd
  refine topologicalPowerGysinTail_cup_injective n j hd2 hvanish hu ?_
  rw [integralLineFirstChernClass_eq, TauCeti.lineFirstChernClass_def,
    TauCeti.complexEulerClass_def]
  exact he

end HodgeAtoms
