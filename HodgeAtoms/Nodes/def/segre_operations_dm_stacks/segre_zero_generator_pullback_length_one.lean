module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.smooth_flat_pullback_length_one
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_of_relative_dimension
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Generic length one for an inverse-image component of an integral generator along a
projective bundle: the generic length of the flat pullback of the generator along any of
its inverse-image components is one. One step of
`segre_zero_generator_pullback_cycle`. -/
@[blueprint "segre_zero_generator_pullback_length_one"]
theorem segreZero_generator_pullback_length_one
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let B := Spec (CommRingCat.of K)
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpFlat : IsFlatMorphismDMStacks p.left := stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et hρ hF_et
    ∀ (m : ℤ) (W : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
      (Z : IntegralClosedSubstack P),
      IsInverseImageComponent p W.1 Z → HasFlatPullbackLength p W.1 Z 1 := by
  intro _B F_et hF_et P p _hP _hpFlat _hpRelDim _m W Z hcomp
  refine hasFlatPullbackLength_one_of_smooth p ?_ W.1 Z hcomp
  refine (isRepresentableWith_iff _).mpr ⟨P.X.isGroupoid, Y.X.isGroupoid, ?_⟩
  intro T t
  obtain ⟨R, e, hR⟩ := stackProjectiveBundle_chart Y hY.1 F_et hF_et t
  let E := projectiveBundleTestModule hY.1 F_et hF_et t
  let M := E.dual
  let D : SheafOfModules T.ringCatSheaf := M.obj
  have : D.IsLocallyFree := M.property.1
  have : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
  have hRank : ∀ z : T, M.rank z = ρ := by
    intro z
    exact (FiniteLocallyFreeSheaf.rank_dual_apply E z).trans
      ((FiniteLocallyFreeSheaf.isConstantRank_iff E ρ).mp
        (projectiveBundleTestModule_isConstantRank hY.1 F_et hF_et t) z)
  have hBundle : SmoothOfRelativeDimension (ρ - 1) M.obj.projectiveBundleπ := by
    apply HodgeAtoms.projectiveBundle_smoothOfRelativeDimension M.obj ρ hρ
    intro z
    obtain ⟨V, hz, σ, hσ, hfinite⟩ := M.exists_generatingSections z
    have : IsIso σ.π := hσ
    have : Finite σ.I := hfinite
    letI : Fintype σ.I := Fintype.ofFinite σ.I
    have hcard : Nat.card σ.I = ρ := (M.rank_apply_eq_natCard hz σ).symm.trans (hRank z)
    let eI : σ.I ≃ ULift.{u} (Fin ρ) := Fintype.equivOfCardEq (by simpa using hcard)
    let G : SheafOfModules (T.ringCatSheaf.over V) ⥤
        SheafOfModules (V : Scheme.{u}).ringCatSheaf :=
      (Scheme.Modules.overEquiv V).functor
    have : Limits.PreservesColimitsOfShape (Discrete (ULift.{u} (Fin ρ))) G :=
      inferInstanceAs (Limits.PreservesColimitsOfShape (Discrete (ULift.{u} (Fin ρ)))
        (Scheme.Modules.overEquiv V).functor)
    let η : SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf ≅
        G.obj (SheafOfModules.unit (T.ringCatSheaf.over V)) :=
      (Scheme.Modules.restrictUnitIso V.ι).symm ≪≫
        (Scheme.Modules.overFunctorEquiv V).symm.app (SheafOfModules.unit T.ringCatSheaf)
    refine ⟨V, hz, ⟨?_⟩⟩
    exact ((Scheme.Modules.overFunctorEquiv V).symm.app M.obj) ≪≫
      G.mapIso (asIso σ.π).symm ≪≫
      G.mapIso ((SheafOfModules.freeFunctor (R := T.ringCatSheaf.over V)).mapIso
        (Equiv.toIso eI)) ≪≫
      (SheafOfModules.mapFreeIso (R := T.ringCatSheaf.over V)
        (S := (V : Scheme.{u}).ringCatSheaf) G (ULift.{u} (Fin ρ)) η).symm
  refine ⟨R, (holdsViaSome_iff_exists _).mpr
    ⟨⟨M.obj.projectiveBundle, e.inv, Spaces.EtaleAtlas.of_isIso e.inv⟩, ?_⟩⟩
  show Smooth (yoneda.preimage (e.inv ≫ R.toBase))
  rw [hR, Iso.inv_hom_id_assoc, Functor.preimage_map]
  exact hBundle.smooth

end HodgeAtoms.Stack
