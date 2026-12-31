module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.target.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.push_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.nodal_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.projection_formula_of_exact_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

/-- Projection formula for a dualizable coefficient along a nodal curve. -/
theorem qrrFlowZero_projection {X Z : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (hc : hasAffineNodalSchemeCharts f) (E D : ModEt[X]) [ExactPairing D E] :
    let φ := inducedEtaleRingedToposMorphism f hX hZ
    Nonempty (E ≅ (Sheaf.moduleDirectImage φ).obj ((Sheaf.modulePullback.{1} _ _ φ).obj E)) := by
  intro φ
  let L := Sheaf.modulePullback.{1} _ _ φ
  let R := Sheaf.moduleDirectImage φ
  let adj := Sheaf.modulePullbackDirectImageAdjunction.{1} _ _ φ
  let : L.Monoidal := Sheaf.modulePullbackMonoidal _ _ φ
  obtain ⟨e⟩ := directImage_unit_of_ringMap f hX hZ
    (structureSheafRingMap_bijective_of_nodal_charts f hX hZ hc)
  let c := Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso
    (F := L) (G := R) adj E D
  exact ⟨(λ_ E).symm ≪≫ (e ⊗ᵢ Iso.refl E) ≪≫
    (c.app (𝟙_ (ModEt[Z]))).symm ≪≫ R.mapIso (λ_ (L.obj E))⟩

/-- The degree-zero universal push-pull of a vector bundle is its evaluation pullback. -/
theorem qrrFlowZero_pushPull (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (U : StableMapUniversalCurve Y n 0) (hc : hasAffineNodalSchemeCharts U.proj)
    (i : Fin n) (E : ModEt[schemeStack Y.scheme])
    (hE : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) E) :
    let ev : StackInGroupoids.Hom (stableMapDMRealization Y n 0).X (schemeStack Y.scheme) :=
      (evaluationProductMorphism Y n 0).left ≫
        schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i)
    let hM := (stableMapDMRealization_dm Y n 0).1
    Nonempty (U.pushPull hM E ≅ (Sheaf.modulePullback _ _
      (inducedEtaleRingedToposMorphism ev (schemeStack_isDeligneMumford Y.scheme) hM)).obj E) := by
  intro ev hM
  let hY := schemeStack_isDeligneMumford Y.scheme
  let φ := inducedEtaleRingedToposMorphism ev hY hM
  let P := Sheaf.modulePullback.{1} _ _ φ
  let : P.Monoidal := Sheaf.modulePullbackMonoidal _ _ φ
  let R := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism U.proj hM U.isDeligneMumford)
  obtain ⟨e⟩ := etaleBundle_exactPairing (X := schemeStack Y.scheme) E hE
  let := P.mapExactPairing ((ihom E).obj (𝟙_ (ModEt[schemeStack Y.scheme]))) E
  rw [StableMapUniversalCurve.pushPull_def, qrrFlowZero_target Y n U i]
  refine ⟨R.mapIso ((etaleModuleCompIso ev U.proj hY hM U.isDeligneMumford).app E) ≪≫ ?_⟩
  exact (qrrFlowZero_projection U.proj hM U.isDeligneMumford hc (P.obj E)
    (P.obj ((ihom E).obj (𝟙_ (ModEt[schemeStack Y.scheme]))))).some.symm

end HodgeAtoms.Stack
