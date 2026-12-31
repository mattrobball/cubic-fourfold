module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.index_free
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import Oka.Algebra.Category.ModuleCat.Sheaf.Free
import StacksFrontier.AlgebraicGeometry.Spaces.ChartIdealPowerFactorIso

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])

/-- Restricting the unit module along an isomorphism of ring sheaves gives the unit. -/
theorem restrictScalars_unit_of_iso {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {R S : Sheaf J RingCat.{1}} (e : R ≅ S) :
    Nonempty ((SheafOfModules.restrictScalars e.hom).obj (SheafOfModules.unit S) ≅
      SheafOfModules.unit R) := by
  let T := (SheafOfModules.restrictScalars e.hom).obj (SheafOfModules.unit S)
  let f : SheafOfModules.unit R ⟶ T :=
    { val :=
      { app := fun X => ModuleCat.ofHom (X := (SheafOfModules.unit R).val.obj X)
          (Y := T.val.obj X)
          { toFun := fun a => e.hom.hom.app X a
            map_add' := fun a b => map_add (e.hom.hom.app X).hom a b
            map_smul' := fun a b => map_mul (e.hom.hom.app X).hom a b }
        naturality := by
          intro X Y g
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          exact congr($(e.hom.hom.naturality g).hom a) } }
  have : IsIso f := Stacks.SheafOfModules.isIso_of_bijective_val_app f fun X =>
    ConcreteCategory.bijective_of_isIso (e.hom.hom.app X)
  exact ⟨(asIso f).symm⟩

/-- If functions on every étale chart pull back bijectively, the direct image
of the structure module is the structure module. -/
theorem directImage_unit_of_ringMap {X Z : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (h : ∀ V, Function.Bijective ((structureSheafRingMap f hX hZ).hom.app V)) :
    Nonempty (SheafOfModules.unit (Oet[X]) ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hX hZ)).obj
        (SheafOfModules.unit (Oet[Z]))) := by
  let φ := inducedEtaleRingedToposMorphism f hX hZ
  let a := Sheaf.moduleDirectImageLaxMonoidalEpsilon φ
  have he : ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv
      (RingEt[X]) (RingEt[Z])) φ.structureMap = structureSheafRingMap f hX hZ :=
    Equiv.apply_symm_apply _ _
  have : IsIso a := by
    apply Stacks.SheafOfModules.isIso_of_bijective_val_app
    intro V
    have eq : (fun x => a.val.app V x) =
        (fun x => (structureSheafRingMap f hX hZ).hom.app V x) := by
      funext x
      have ht := Sheaf.moduleDirectImageLaxMonoidalEpsilon_forget_app φ V x
      rw [he] at ht
      exact ht
    exact (congrArg Function.Bijective eq).mpr (h V)
  exact ⟨asIso a⟩

/-- If the projection of a universal curve induces an isomorphism on regular functions
over every étale chart, the push-pull of the free line is represented by the Cartesian unit. -/
theorem StableMapUniversalCurve.pushPull_free_one
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)
    (h : ∀ V, Function.Bijective ((structureSheafRingMap U.proj
      (stableMapDMRealization_dm Y n β).1 U.isDeligneMumford).hom.app V)) :
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit (stableMapDMRealization Y n β).X)) ≅
        U.pushPull (stableMapDMRealization_dm Y n β).1
          ((normalChartEtaleModule Y.scheme).obj (FiniteLocallyFreeSheaf.free Y.scheme (Fin 1)).obj)) := by
  rw [StableMapUniversalCurve.pushPull_def]
  let M := (stableMapDMRealization Y n β).X
  let hM := (stableMapDMRealization_dm Y n β).1
  let G := SheafOfModules.restrictScalars.{1} (structureSheafComparison M).hom
  let f := inducedEtaleRingedToposMorphism U.f (schemeStack_isDeligneMumford Y.scheme)
    U.isDeligneMumford
  let P := Sheaf.modulePullback.{1} _ _ f
  let Q := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism U.proj hM U.isDeligneMumford)
  have : P.Monoidal := Sheaf.modulePullbackMonoidal _ _ f
  let e : SheafOfModules.unit (Oet[schemeStack Y.scheme]) ≅
      (normalChartEtaleModule Y.scheme).obj (FiniteLocallyFreeSheaf.free Y.scheme (Fin 1)).obj :=
    SheafOfModules.freePUnitIso.symm ≪≫ (normalChartEtaleModule_free_one Y.scheme).some
  exact ⟨G.mapIso (stackFiniteLocallyFree_toEtale_unit_iso (Y := M)).some ≪≫
    (restrictScalars_unit_of_iso (structureSheafComparison M)).some ≪≫
    (directImage_unit_of_ringMap U.proj hM U.isDeligneMumford h).some ≪≫
    Q.mapIso (Functor.Monoidal.εIso P ≪≫ P.mapIso e)⟩

end HodgeAtoms.Stack
