module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison

/-!
# The comparison of a restricted pulled back dual with the dual of the pullback of a restriction
-/

public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (restrictionEt : modulePullback R (R.over U) rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
  (restrictionFl : modulePullback T (T.over V) rFl ≅ SheafOfModules.overFunctor (ringCatSheaf T) V)

set_option backward.isDefEq.respectTransparency false in
/-- For an `R`-module `N`, the comparison of the restriction to `V` of the pullback along `v` of the dual
of `N` with the dual of the pullback along the slice morphism of the restriction of `N` to `U`: pass around
the square of the slices, compare the pullback of the dual with the dual of the pullback along the
projection from the slice at `U` and along the slice morphism, and identify the module pullbacks along the
projections with restriction. -/
@[blueprint "chart_dual_comparison"]
def chartDualComparison (N : SheafOfModules.{w} (ringCatSheaf R)) :
    (SheafOfModules.overFunctor (ringCatSheaf T) V).obj ((modulePullback R T v).obj
        ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).obj (op N))) ⟶
      (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).obj
        (op ((modulePullback (R.over U) (T.over V) vSlice).obj
          ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj N))) :=
  letI : (modulePullback R (R.over U) rEt).Monoidal := modulePullbackMonoidal R (R.over U) rEt
  letI : (modulePullback (R.over U) (T.over V) vSlice).Monoidal :=
    modulePullbackMonoidal (R.over U) (T.over V) vSlice
  let σ := (modulePullbackCompIso v rFl).symm ≪≫
    (modulePullbackTwoIso.{w} (R := R) (S := T.over V) (f := rEt.comp vSlice)
      (f' := v.comp rFl) square).symm ≪≫ modulePullbackCompIso rEt vSlice
  restrictionFl.inv.app _ ≫ σ.hom.app _ ≫
    (modulePullback (R.over U) (T.over V) vSlice).map
      (monoidalInternalDualComparison (modulePullback R (R.over U) rEt) N ≫
        (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf (R.over U))))).map
          (restrictionEt.inv.app N).op) ≫
      monoidalInternalDualComparison (modulePullback (R.over U) (T.over V) vSlice)
        ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj N)

end HodgeAtoms.Stack
