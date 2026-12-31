module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.chart_frame
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

open scoped Manifold ContDiff HodgeAtoms.ExteriorPower
open CategoryTheory TopologicalSpace Opposite Bundle

namespace HodgeAtoms






/-- Chart frame of holomorphic `p`-forms. Let `c` be a holomorphic chart of the complex manifold
`Y` (in its maximal holomorphic atlas) and `V` an open set inside its source. Then the sections
over `V` of the existing sheaf `holomorphicFormSheaf n p Y` of holomorphic `p`-forms form a free
module over the holomorphic functions on `V`, with a basis indexed by the `p`-element subsets
`I = {i_1 < ... < i_p}` of `Fin n` whose member at `I` is `dz_I = dz_{i_1} ∧ ... ∧ dz_{i_p}`:
at each point `y` of `V` and tangent vectors `v_1, ..., v_p` its value is the determinant
`det (dz_{i_k} (v_l))`, where `dz_i (v)` is the `i`-th coordinate of the chart differential
`mfderiv c y v` (for `p = 0` this is the constant `1`). In particular the module vanishes when
`p > n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.chart_frame"]
theorem chartFrame
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (c : OpenPartialHomeomorph Y (Fin n → ℂ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y)
    (V : Opens Y) (hV : (V : Set Y) ⊆ c.source) :
    let Z := (HodgeAtoms.holomorphicExteriorCotangentBundle n p
      (E := Fin n → ℂ) (by simp) Y).1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ)) ω :=
      ⟨(HodgeAtoms.holomorphicExteriorCotangentBundle n p
        (E := Fin n → ℂ) (by simp) Y).2.1⟩
    let R := ((sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj (op V)
    let M := (HodgeAtoms.holomorphicFormSheaf n p Y).val.obj (op V)
    ∃ B : Module.Basis (Set.powersetCard (Fin n) p) R M,
      (∀ (I : Set.powersetCard (Fin n) p) (y : V) (v : Fin p → (Fin n → ℂ)),
        (exteriorCotangentToAlternating (E := Fin n → ℂ) p
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber (B I) y)) v =
          Matrix.det (Matrix.of fun k l : Fin p =>
            (show Fin n → ℂ from
              mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) c y.val (v l))
              ((I : Finset (Fin n)).orderEmbOfFin (Set.powersetCard.card_eq I) k))) ∧
      (n < p → Subsingleton M) := by
  let E := Fin n → ℂ
  let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let W := E [⋀^Fin p]→L[ℂ] ℂ
  let Wₑ := ⋀[ℂ]^p (E →L[ℂ] ℂ)
  let : FiniteDimensional ℂ W := finiteDimensionalContinuousAlternatingMap ℂ E ℂ (Fin p)
  let pairing : Wₑ ≃L[ℂ] W := (exteriorCotangentToAlternating (E := E) p).toContinuousLinearEquiv
  let B := holomorphicExteriorCotangentBundle n p (E := E) (by simp [E]) Y
  let Z := B.1
  let : Z.IsContMDiff J ω := ⟨B.2.1⟩
  let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) E
    (TangentSpace J : Y → Type) ℂ (fun _ : Y => ℂ)
  have hcoords (x y : Y) (hy : y ∈ (chartAt E x).source) (w : Wₑ) :
      pairing ((Z.localTrivAt x) ⟨y, w⟩).2 = (pairing w).compContinuousLinearMap
        ((trivializationAt E (TangentSpace J : Y → Type) x).symmL ℂ y) := by
    have hyP : y ∈ (P.pretrivializationAt x).baseSet := ⟨hy, Set.mem_univ y⟩
    rw [B.2.2.2.2.2.2.2.2.2.1 x y hyP w]
    change pairing (LinearMap.toContinuousLinearMap (exteriorPower.map p
      (P.coordChange (P.pretrivialization_mem_atlas y)
        (P.pretrivialization_mem_atlas x) y).toLinearMap) w) = _
    rw [LinearMap.coe_toContinuousLinearMap']
    exact exteriorPairing_preferredCoordChange p E Y x y hy w
  exact chartFrameFromCoordinates n p Y Z pairing B.2.2.1 c V
    (chartTransitionDifferentials E Y c hc V hV).1
    (chartExteriorFormRegularity n p Y Z pairing hcoords c hc V hV)

end HodgeAtoms
