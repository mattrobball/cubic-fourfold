module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.native_zariski_derived_pushforward_comparison_isIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_fibre_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_mate_iso
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpaceDualizing.PushforwardTwists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.single_degree_zero_iso
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.SingleObject
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
import StacksFrontier.CategoryTheory.Abelian.RightDerivedVanishingTransport

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0

/-- A proper flat finitely presented morphism of schemes with affine target and a finite
locally free module on the source with vanishing positive fibre cohomology: the higher
direct images vanish in positive degrees. -/
theorem higherDirectImage_isZero_of_fibre_vanishing {Z W : Scheme.{0}} (f : Z ⟶ W)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (E : Z.Modules) (hE : Scheme.Modules.isFiniteLocallyFree Z E)
    (hfib : ∀ (s : W) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (f.fiberι s)).obj E) i))
    (k : ℕ) (hk : 1 ≤ k) : IsZero ((f.higherDirectImage k).obj E) := by
  have hbc := HodgeAtoms.acyclicPushforwardBaseChange f E hE hfib
  have hvan : ∀ (U : W.Opens), IsAffineOpen U → ∀ (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.cohomologyOn E i (f ⁻¹ᵁ U)) := hbc.2.1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_succ_of_isBasis f E j
    (AlgebraicGeometry.Scheme.isBasis_affineOpens W) (fun V hV => ?_)
  exact hvan V hV (j + 1) (by omega)

/-- Homology of the native derived pushforward of a module placed in degree zero: the
negative degrees vanish and the positive degrees are the higher direct images. -/
theorem derivedPushforward_single_homology_isZero {Z W : Scheme.{0}} (f : Z ⟶ W)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (E : Z.Modules) (hE : Scheme.Modules.isFiniteLocallyFree Z E)
    (hfib : ∀ (s : W) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (f.fiberι s)).obj E) i))
    (q : ℤ) (hq : q ≠ 0) : IsZero
      ((DerivedCategory.homologyFunctor W.Modules q).obj
        ((Stacks.Duality.derivedPushforward f).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj E))) := by
  refine Stacks.Duality.ProjectiveSpaceDualizing.isZero_homology_derivedPushforward_single f E 0 q ?_
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0
    exact (hq (by omega)).elim
  · exact higherDirectImage_isZero_of_fibre_vanishing f E hE hfib k (by omega)

/-- The functor `nativeZariskiModuleLift Z` applied to a finite locally free module is
quasicoherent on the lifted Zariski site. -/
theorem nativeZariskiModuleLift_isQuasicoherent {Z : Scheme.{0}} (E : Z.Modules)
    (hE : Scheme.Modules.isFiniteLocallyFree Z E) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} Z).1)
      ((nativeZariskiModuleLift Z).obj E) := by
  haveI : SheafOfModules.IsLocallyFree
      ((nativeZariskiModuleLift Z).obj E) :=
    (nativeZariskiModuleLift_isFiniteLocallyFree E hE).1
  exact inferInstance


/-- For a proper flat finitely presented morphism of schemes with affine target and a
finite locally free module on the source with vanishing positive fibre cohomology, the
Zariski-side lifted derived direct image of the lifted module placed in degree zero is
concentrated in degree zero with degree-zero homology the lift of the ordinary
pushforward. -/
theorem zariskiLiftedDerivedPushforward_concentrated {Z W : Scheme.{0}} (f : Z ⟶ W)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (E : Z.Modules) (hE : Scheme.Modules.isFiniteLocallyFree Z E)
    (hfib : ∀ (s : W) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (f.fiberι s)).obj E) i)) :
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} W).1)) :=
      zariskiHasDerivedCategory W
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} Z).1)) :=
      zariskiHasDerivedCategory Z
    let φZ := zariskiLiftedRingedToposMorphism f
    let JZ := nativeZariskiDerivedLift Z
    let A := JZ.obj ((DerivedCategory.singleFunctor Z.Modules 0).obj E)
    Nonempty (((unboundedTotalDirectImage φZ).obj A) ≅
      (DerivedCategory.singleFunctor
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} W).1)) 0).obj
        ((nativeZariskiModuleLift W).obj ((Scheme.Modules.pushforward f).obj E))) := by
  intro φZ JZ A
  let NZ := SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} Z).1)
  let NW := SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} W).1)
  let FX : Z.Modules ⥤ NZ := nativeZariskiModuleLift Z
  let FS : W.Modules ⥤ NW := nativeZariskiModuleLift W
  let G : NZ ⥤ NW := Sheaf.moduleDirectImage φZ
  let N : NZ := FX.obj E
  let E0 : DerivedCategory Z.Modules := (DerivedCategory.singleFunctor Z.Modules 0).obj E
  -- exactness facts
  have hFXexact := nativeZariskiModuleLift_exact Z
  have hFSexact := nativeZariskiModuleLift_exact W
  letI : FX.Additive := hFXexact.1
  letI : FS.Additive := hFSexact.1
  letI : Limits.PreservesFiniteLimits FX := hFXexact.2.1
  letI : Limits.PreservesFiniteColimits FX := hFXexact.2.2
  letI : Limits.PreservesFiniteLimits FS := hFSexact.2.1
  letI : Limits.PreservesFiniteColimits FS := hFSexact.2.2
  have hFXhom : FX.PreservesHomology := Functor.preservesHomologyOfExact FX
  have hFShom : FS.PreservesHomology := Functor.preservesHomologyOfExact FS
  -- the native Zariski pushforward comparison at the single complex is invertible
  have hcmp : IsIso ((nativeZariskiDerivedPushforwardComparison f).app E0) :=
    nativeZariskiDerivedPushforwardComparison_isIso_single f E
  -- `JZ E0 ≅ single 0 (FX E)`
  have eA : A ≅ (DerivedCategory.singleFunctor NZ 0).obj N :=
    (FX.mapDerivedCategorySingleFunctor 0).app E
  -- pushforward comparison
  have β : Scheme.Modules.pushforward f ⋙ FS ≅ FX ⋙ G :=
    (nativeZariskiModuleLift_pushforward f).choose
  -- vanishing of `H^q (R φZ A)` for q ≠ 0
  have hzero : ∀ q : ℤ, q ≠ 0 → IsZero
      ((DerivedCategory.homologyFunctor NW q).obj ((unboundedTotalDirectImage φZ).obj A)) := by
    intro q hq
    -- through the native comparison: `R φZ A ≅ JS (R[f] E0)`
    have hiso : (unboundedTotalDirectImage φZ).obj A ≅
        ((nativeZariskiDerivedLift W).obj
          ((Stacks.Duality.derivedPushforward f).obj E0)) :=
      (asIso ((nativeZariskiDerivedPushforwardComparison f).app E0)).symm
    have hH : ((DerivedCategory.homologyFunctor NW q).obj
          ((nativeZariskiDerivedLift W).obj
            ((Stacks.Duality.derivedPushforward f).obj E0))) ≅
        FS.obj ((DerivedCategory.homologyFunctor W.Modules q).obj
          ((Stacks.Duality.derivedPushforward f).obj E0)) :=
      (Functor.mapDerivedCategoryCompHomologyFunctorIso FS q).app
        ((Stacks.Duality.derivedPushforward f).obj E0)
    have hz : IsZero ((DerivedCategory.homologyFunctor W.Modules q).obj
          ((Stacks.Duality.derivedPushforward f).obj E0)) :=
      derivedPushforward_single_homology_isZero f E hE hfib q hq
    have hz' : IsZero (FS.obj ((DerivedCategory.homologyFunctor W.Modules q).obj
          ((Stacks.Duality.derivedPushforward f).obj E0))) :=
      FS.map_isZero hz
    have h1 : IsZero ((DerivedCategory.homologyFunctor NW q).obj
          ((nativeZariskiDerivedLift W).obj
            ((Stacks.Duality.derivedPushforward f).obj E0))) :=
      IsZero.of_iso hz' hH
    exact IsZero.of_iso h1 ((DerivedCategory.homologyFunctor NW q).mapIso hiso)
  -- vanishing at `single 0 N`
  have hzeroN : ∀ q : ℤ, q ≠ 0 → IsZero
      ((DerivedCategory.homologyFunctor NW q).obj
        ((unboundedTotalDirectImage φZ).obj ((DerivedCategory.singleFunctor NZ 0).obj N))) := by
    intro q hq
    have h1 : ((unboundedTotalDirectImage φZ).obj A) ≅
        ((unboundedTotalDirectImage φZ).obj ((DerivedCategory.singleFunctor NZ 0).obj N)) :=
      (unboundedTotalDirectImage φZ).mapIso eA
    have h0 := hzero q hq
    exact IsZero.of_iso h0 ((DerivedCategory.homologyFunctor NW q).mapIso h1.symm)
  -- degree-zero comparison
  have e0 := (singleDegreeZeroIsoOfVanishing φZ N hzeroN).symm
  have eβ : (DerivedCategory.singleFunctor NW 0).obj (G.obj N) ≅
      (DerivedCategory.singleFunctor NW 0).obj (FS.obj ((Scheme.Modules.pushforward f).obj E)) :=
    (DerivedCategory.singleFunctor NW 0).mapIso (β.app E).symm
  exact ⟨((unboundedTotalDirectImage φZ).mapIso eA) ≪≫ e0 ≪≫ eβ⟩

end HodgeAtoms.Stack
