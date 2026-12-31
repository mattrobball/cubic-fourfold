module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_pullback_iso

/-!
# The pullback of a module which is free over an object

Let `φ` be a morphism of ringed topoi, and let `U` and `V` be objects of the two sites such that
the pullback of the sheaf represented by `U` is the sheaf represented by `V`. If a sheaf of modules
is free over `U`, then its pullback is free over `V`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The pullback of a free module along a morphism of ringed topoi is free on the same set. -/
theorem modulePullback_free {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R T) (I : Type w) :
    Nonempty ((Sheaf.modulePullback R T φ).obj (SheafOfModules.free (R := ringCatSheaf R) I) ≅
      SheafOfModules.free (R := ringCatSheaf T) I) := by
  haveI : PreservesColimitsOfSize.{w, w} (Sheaf.modulePullback R T φ) :=
    (Sheaf.modulePullbackDirectImageAdjunction R T φ).leftAdjoint_preservesColimits
  obtain ⟨e, -⟩ := exists_modulePullbackUnitIso R T φ
  let e₁ : (Sheaf.modulePullback R T φ).obj (∐ fun _ : I => SheafOfModules.unit (ringCatSheaf R)) ≅
      ∐ fun _ : I => (Sheaf.modulePullback R T φ).obj (SheafOfModules.unit (ringCatSheaf R)) :=
    PreservesCoproduct.iso (Sheaf.modulePullback R T φ) _
  let e₂ : (∐ fun _ : I => (Sheaf.modulePullback R T φ).obj (SheafOfModules.unit (ringCatSheaf R))) ≅
      ∐ fun _ : I => SheafOfModules.unit (ringCatSheaf T) := Sigma.mapIso fun _ => e.symm
  exact ⟨e₁ ≪≫ e₂⟩

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
  {φ : Sheaf.RingedToposMorphism R T} {U : C} {V : D}
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  {chartMap : φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
    (presheafToSheaf K (Type w)).obj (yoneda.obj V)}

/-- Pulling back and restricting to `V` is restricting to `U` and pulling back along the induced
morphism of slices. -/
theorem ChartSliceData.nonempty_modulePullback_over_iso (dat : ChartSliceData R T φ U V chartMap) :
    Nonempty (Sheaf.modulePullback R T φ ⋙ SheafOfModules.overFunctor (ringCatSheaf T) V ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U ⋙
        Sheaf.modulePullback (R.over U) (T.over V) dat.vA) :=
  ⟨Functor.isoWhiskerLeft (Sheaf.modulePullback R T φ) dat.hModuleFl.symm ≪≫
    (Sheaf.modulePullbackCompIso φ dat.rFl).symm ≪≫
    (Sheaf.modulePullbackTwoIso dat.square).symm ≪≫
    Sheaf.modulePullbackCompIso dat.rEt dat.vA ≪≫
    Functor.isoWhiskerRight dat.hModuleEt (Sheaf.modulePullback (R.over U) (T.over V) dat.vA)⟩

/-- If a sheaf of modules is free over `U`, then its pullback is free over `V`. -/
theorem ChartSliceData.modulePullback_over_iso_free (dat : ChartSliceData R T φ U V chartMap)
    {M : SheafOfModules.{w} (ringCatSheaf R)} {I : Type w}
    (e : M.over U ≅ SheafOfModules.free (R := (ringCatSheaf R).over U) I) :
    Nonempty (((Sheaf.modulePullback R T φ).obj M).over V ≅
      SheafOfModules.free (R := (ringCatSheaf T).over V) I) := by
  obtain ⟨Ψ⟩ := dat.nonempty_modulePullback_over_iso
  obtain ⟨f⟩ := modulePullback_free dat.vA I
  exact ⟨Ψ.app M ≪≫ (Sheaf.modulePullback (R.over U) (T.over V) dat.vA).mapIso e ≪≫ f⟩

end HodgeAtoms.Stack
