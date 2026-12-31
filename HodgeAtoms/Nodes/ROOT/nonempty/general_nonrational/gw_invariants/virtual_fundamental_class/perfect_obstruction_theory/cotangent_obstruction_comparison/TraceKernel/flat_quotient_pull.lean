module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.singlePullbackComparison_homology_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

public section

open CategoryTheory
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
  {A : Sheaf J CommRingCat.{w}} {B : Sheaf J' CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

open CategoryTheory.Sheaf
set_option backward.isDefEq.respectTransparency false

/-- The ordinary pullback of an extension with flat quotient is short exact. -/
theorem traceKernel_flat_quotient_pull (f : RingedToposMorphism A B)
    {E : ShortComplex (SheafOfModules.{w} (ringCatSheaf A))}
    (hE : E.ShortExact) (hQ : _root_.Flat.{w} A E.X₃) :
    let F := modulePullback A B f
    let _ : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso A B f).choose
    (E.map F).ShortExact := by
  intro F hF
  let P := ringedToposTotalLeftPullback A B f
  let S := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf A)) 0
  let T := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf B)) 0
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf B)) 0
  obtain ⟨sh, htri⟩ := (ringedToposTotalLeftPullback_structures A B f).1
  let _ : P.CommShift ℤ := sh
  let _ : P.IsTriangulated := htri
  let _ : F.IsLeftAdjoint := (modulePullbackDirectImageAdjunction A B f).isLeftAdjoint
  have : Epi E.g := hE.epi_g
  refine ShortComplex.ShortExact.mk' (hE.exact.map_of_epi_of_preservesCokernel F
    hE.epi_g inferInstance) ?_ (show Epi (F.map E.g) by infer_instance)
  let j := ringedToposSinglePullbackComparison f 0
  have hj : IsIso (j E.X₃) := singlePullbackIsIsoOfFlat A B f E.X₃ hQ 0
  have hz := (DerivedCategory.isZero_of_isGE (T.obj (F.obj E.X₃)) 0 (-1) (by decide)).of_iso
    ((DerivedCategory.homologyFunctor _ (-1)).mapIso (asIso (j E.X₃)))
  have ht := P.map_distinguished _ hE.singleTriangle_distinguished
  have hm : Mono (H.map (P.map (S.map E.f))) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ ht (-1) 0 (by decide)).mpr
      (hz.eq_of_src _ _)
  have hi (M) : IsIso (H.map (j M)) := singlePullbackComparison_homology_isIso f 0 M
  have hn : P.map (S.map E.f) ≫ j E.X₂ = j E.X₁ ≫ T.map (F.map E.f) :=
    ringedToposSinglePullbackComparison_naturality f 0 E.f
  have he := congrArg H.map hn
  rw [H.map_comp, H.map_comp] at he
  have hmono : Mono (H.map (T.map (F.map E.f))) := by
    rw [← IsIso.inv_comp_eq] at he
    rw [← he]
    infer_instance
  let e := DerivedCategory.singleFunctorCompHomologyFunctorIso
    (SheafOfModules.{w} (ringCatSheaf B)) 0
  have hn' : H.map (T.map (F.map E.f)) ≫ e.hom.app (F.obj E.X₂) =
      e.hom.app (F.obj E.X₁) ≫ F.map E.f := e.hom.naturality _
  change Mono (F.map E.f)
  rw [← IsIso.inv_comp_eq] at hn'
  rw [← hn']
  infer_instance

end HodgeAtoms.Stack
