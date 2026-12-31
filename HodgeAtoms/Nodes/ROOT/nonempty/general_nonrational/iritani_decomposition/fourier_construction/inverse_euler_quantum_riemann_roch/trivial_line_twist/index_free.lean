module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.index_stabilize
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
import Oka.Algebra.Category.ModuleCat.Sheaf.Free
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

local notation "Oet[" X "]" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The small étale realization of a Zariski line with a basis is free on one generator. -/
theorem normalChartEtaleModule_free_one (X : Scheme.{0}) :
    Nonempty (SheafOfModules.free (R := Oet[schemeStack X]) PUnit.{2} ≅
      (normalChartEtaleModule X).obj (FiniteLocallyFreeSheaf.free X (Fin 1)).obj) := by
  let F := normalChartEtaleModule X
  have : (nativeZariskiModuleLift X).Monoidal := (nativeZariskiModuleLift_monoidal_exists X).choose
  have : (Sheaf.modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism X)).Monoidal :=
    Sheaf.modulePullbackMonoidal.{1} _ _ (etaleZariskiRingedToposMorphism X)
  let e : SheafOfModules.unit X.ringCatSheaf ≅ (FiniteLocallyFreeSheaf.free X (Fin 1)).obj :=
    SheafOfModules.freePUnitIso.symm ≪≫ SheafOfModules.freeCongr (Equiv.ofUnique PUnit.{1} (Fin 1))
  exact ⟨SheafOfModules.freePUnitIso ≪≫ Functor.Monoidal.εIso F ≪≫ F.mapIso e⟩

/-- The étale realization of a sum with a free module on n+1 generators splits
off the realization of the last line. -/
theorem normalChartEtaleModule_split_last (X : Scheme.{0}) (V : FiniteLocallyFreeSheaf X) (n : ℕ) :
    Nonempty ((normalChartEtaleModule X).obj (V ⊞ FiniteLocallyFreeSheaf.free X (Fin (n+1))).obj ≅
      (normalChartEtaleModule X).obj (V ⊞ FiniteLocallyFreeSheaf.free X (Fin n)).obj ⊞
        (normalChartEtaleModule X).obj (FiniteLocallyFreeSheaf.free X (Fin 1)).obj) := by
  let F := normalChartEtaleModule X
  let G := (Scheme.Modules.isFiniteLocallyFree X).ι
  have : (nativeZariskiModuleLift X).Additive := nativeZariskiModuleLift_additive X
  have : (Sheaf.modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism X)).Additive :=
    modulePullback_additive.{1} _ _ (etaleZariskiRingedToposMorphism X)
  have : F.Additive := inferInstanceAs (normalChartEtaleModule X).Additive
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have := preservesBinaryBiproducts_of_preservesBinaryProducts G
  let A := FiniteLocallyFreeSheaf.free X (Fin n)
  let B := FiniteLocallyFreeSheaf.free X (Fin 1)
  let C := FiniteLocallyFreeSheaf.free X (Fin (n+1))
  let e : C.obj ≅ A.obj ⊞ B.obj :=
    SheafOfModules.freeCongr (R := X.ringCatSheaf) finSumFinEquiv.symm ≪≫
      (TauCeti.SheafOfModules.freeBiprodIso (R := X.ringCatSheaf) (Fin n) (Fin 1)).symm
  let δ : (V ⊞ C).obj ≅ (V ⊞ A).obj ⊞ B.obj :=
    G.mapBiprod V C ≪≫ biprod.mapIso (Iso.refl _) e ≪≫
      (biprod.associator V.obj A.obj B.obj).symm ≪≫
      biprod.mapIso (G.mapBiprod V A).symm (Iso.refl _)
  exact ⟨F.mapIso δ ≪≫ F.mapBiprod _ _⟩

/-- It suffices to represent the universal push-pull of one free line by the unit
to obtain invariance in every positive degree, for all finite free summands. -/
theorem stableMapIndexChernCharacterTotal_free
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)
    (unit : Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit (stableMapDMRealization Y n β).X)) ≅
        U.pushPull (stableMapDMRealization_dm Y n β).1
          ((normalChartEtaleModule Y.scheme).obj (FiniteLocallyFreeSheaf.free Y.scheme (Fin 1)).obj)))
    (V : FiniteLocallyFreeSheaf Y.scheme) (s k : ℕ) (hk : k ≠ 0) :
    stableMapIndexChernCharacterTotal n β ((normalChartEtaleModule Y.scheme).obj
      (V ⊞ FiniteLocallyFreeSheaf.free Y.scheme (Fin s)).obj)
        (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V ⊞ FiniteLocallyFreeSheaf.free Y.scheme (Fin s))) k =
    stableMapIndexChernCharacterTotal n β ((normalChartEtaleModule Y.scheme).obj V.obj)
        (zariskiEtaleModule_isFiniteLocallyFree Y.scheme V) k := by
  let F := normalChartEtaleModule Y.scheme
  let B := FiniteLocallyFreeSheaf.free Y.scheme (Fin 1)
  let L := F.obj B.obj
  let e : SheafOfModules.free (R := Oet[schemeStack Y.scheme]) PUnit.{2} ≅ L :=
    (normalChartEtaleModule_free_one Y.scheme).some
  let gen := (SheafOfModules.free.generatingSections (R := Oet[schemeStack Y.scheme])
    PUnit.{2}).ofEpi e.hom
  have hgen : gen.IsFiniteType := ⟨inferInstanceAs (Finite PUnit.{2})⟩
  induction s with
  | zero =>
    let G := (Scheme.Modules.isFiniteLocallyFree Y.scheme).ι
    have := preservesBinaryBiproducts_of_preservesBinaryProducts G
    let A := FiniteLocallyFreeSheaf.free Y.scheme (Fin 0)
    have hz : IsZero A.obj := SheafOfModules.isZero_free_of_isEmpty (R := Y.scheme.ringCatSheaf) (Fin 0)
    exact stableMapIndexChernCharacterTotal_iso U _ _ (F.mapIso
      (G.mapBiprod V A ≪≫ (isoBiprodZero hz).symm)) k
  | succ s ih =>
    exact (stableMapIndexChernCharacterTotal_stabilize U
      (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V ⊞ FiniteLocallyFreeSheaf.free Y.scheme (Fin s)))
      (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V ⊞ FiniteLocallyFreeSheaf.free Y.scheme (Fin (s+1))))
      (zariskiEtaleModule_isFiniteLocallyFree Y.scheme B) gen hgen
      (normalChartEtaleModule_split_last Y.scheme V s).some unit k hk).trans ih

end HodgeAtoms.Stack
