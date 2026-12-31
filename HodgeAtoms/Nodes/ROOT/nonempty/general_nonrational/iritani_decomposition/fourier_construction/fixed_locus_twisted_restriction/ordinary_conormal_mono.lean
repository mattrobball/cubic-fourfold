module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_conormal_sequence
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctors.FlatPullbackStalk

public section
open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The ordinary conormal differential on a smooth complex chart stays
monic on any flat refinement. -/
theorem bigJFixed_ordinary_conormal_mono {U P : Scheme.{0}}
    [P.Over (Spec (CommRingCat.of ℂ))] (i : U ⟶ P) [IsClosedImmersion i]
    [Smooth (P ↘ Spec (CommRingCat.of ℂ))] [Smooth (i ≫ (P ↘ Spec (CommRingCat.of ℂ)))]
    [QuasiCompact (P ↘ Spec (CommRingCat.of ℂ))]
    [QuasiCompact (i ≫ (P ↘ Spec (CommRingCat.of ℂ)))]
    {T : Scheme.{0}} (k : T ⟶ U) [Flat k] :
    Mono ((Scheme.Modules.pullback k).map
      (existsOrdinaryConormalDifferential (R := ℂ) i).exists.choose) := by
  let pP : P ⟶ Spec (CommRingCat.of ℂ) := P ↘ Spec (CommRingCat.of ℂ)
  let I : P.Modules :=
    Limits.kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (SheafOfModules.unit P.ringCatSheaf))
  let η₀ := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
    (SheafOfModules.unit P.ringCatSheaf)
  have hιη : i.ker.sheafι ≫ η₀ = 0 := by
    rw [← cancel_mono ((Scheme.Modules.pushforward i).map (Scheme.Modules.pullbackObjUnitIso i).hom),
      zero_comp]
    have η_comp : η₀ ≫ (Scheme.Modules.pushforward i).map (Scheme.Modules.pullbackObjUnitIso i).hom =
        SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom := by
      rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
        Adjunction.homEquiv_unit]
      rfl
    erw [Category.assoc, η_comp]
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.Hom.ext
    funext V
    ext t
    have ht := i.ker.sheafι_app_mem V.unop t
    exact (Scheme.Hom.mem_ker_sections_iff i).1 ht
  let eInv := Limits.kernel.lift η₀ i.ker.sheafι hιη
  have hψ := Classical.choose_spec (ExistsUnique.exists
    (conormalToPullbackDifferentialsAdjointMapExistsUnique U P pP i))
  let d₀ := conormalToPullbackDifferentialsMap U P pP i
  have hcan : ∀ (W : P.Opens) (x : Γ(i.ker.sheaf, W)),
      let adjD := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
        (i.conormalObjIsoPullbackKer.inv ≫ d₀)
      let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (P.relativeDifferentials ℂ)
      adjD.app W x = η.app W ((P.universalDerivation ℂ).d (i.ker.sheafι.app W x)) := by
    intro W x
    let eAdj := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv
      (i.ker.sheaf) ((Scheme.Modules.pullback i).obj (P.relativeDifferentials ℂ))
    have hd₀ : i.conormalObjIsoPullbackKer.inv ≫ d₀ = (Scheme.Modules.pullback i).map eInv ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv I
          ((Scheme.Modules.pullback i).obj (P.relativeDifferentials ℂ))).symm
          (Classical.choose (ExistsUnique.exists
            (conormalToPullbackDifferentialsAdjointMapExistsUnique U P pP i))) := by
      change i.conormalObjIsoPullbackKer.inv ≫ (i.conormalObjIsoPullbackKer.hom ≫
        (Scheme.Modules.pullback i).map eInv) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv I
          ((Scheme.Modules.pullback i).obj (P.relativeDifferentials ℂ))).symm
          (Classical.choose (ExistsUnique.exists
            (conormalToPullbackDifferentialsAdjointMapExistsUnique U P pP i))) = _
      rw [Category.assoc, Iso.inv_hom_id_assoc]
    dsimp only
    rw [hd₀]
    change (Scheme.Modules.Hom.app (eAdj ((Scheme.Modules.pullback i).map eInv ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv I
        ((Scheme.Modules.pullback i).obj (P.relativeDifferentials ℂ))).symm
        (Classical.choose (ExistsUnique.exists
          (conormalToPullbackDifferentialsAdjointMapExistsUnique U P pP i))))) W) x = _
    rw [Adjunction.homEquiv_naturality_left]
    rw [Equiv.apply_symm_apply]
    rw [Scheme.Modules.Hom.comp_app]
    change (Classical.choose (ExistsUnique.exists
      (conormalToPullbackDifferentialsAdjointMapExistsUnique U P pP i))).app W
      (eInv.app W x) = _
    rw [hψ W (eInv.app W x)]
    have he : eInv ≫ Limits.kernel.ι η₀ = i.ker.sheafι :=
      Limits.kernel.lift_ι η₀ i.ker.sheafι hιη
    have hcomp := ConcreteCategory.congr_hom
      (Scheme.Modules.Hom.comp_app (U := W) eInv (Limits.kernel.ι η₀)) x
    have htotal := congrArg (fun f => (Scheme.Modules.Hom.app f W) x) he
    have hx := hcomp.symm.trans htotal
    exact congrArg (fun z =>
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (P.relativeDifferentials ℂ)).app W
        ((P.universalDerivation ℂ).d z)) hx
  have eq := (existsOrdinaryConormalDifferential (R := ℂ) i).unique
    (existsOrdinaryConormalDifferential (R := ℂ) i).exists.choose_spec hcan
  rw [eq]
  obtain ⟨_,ex,_⟩ := conormalSequence_fixedQuotient U P pP (i ≫ pP) i rfl
  exact Stacks.AlgebraicGeometry.Scheme.Modules.mono_pullback_map_of_flat k d₀ ex.mono_f

end HodgeAtoms
