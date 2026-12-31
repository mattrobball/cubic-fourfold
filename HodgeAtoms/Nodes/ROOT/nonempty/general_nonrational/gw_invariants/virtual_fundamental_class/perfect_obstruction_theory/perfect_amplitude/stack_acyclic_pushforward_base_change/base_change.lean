module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonCanonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.fibre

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

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0

/-- The degree-zero comparison square of a base change, over arbitrary categories: the derived
comparison `bc` on `F[0]`, read through the identification `iF` of `Rπ (F[0])` with `π_* F` in
degree zero and the comparison `cmpR` of the pullback to the total space, equals the comparison
`cmpG` of the pullback to the base followed by the ordinary comparison `ord` and `iT`. -/
structure DegreeZeroBaseChangeSquare
    {DC DM DCT DT ModC ModM ModCT ModT : Type*} [Category DC] [Category DM] [Category DCT]
    [Category DT] [Category ModC] [Category ModM] [Category ModCT] [Category ModT]
    {Rπ : DC ⥤ DM} {Lg : DM ⥤ DT} {Lr : DC ⥤ DCT} {RT : DCT ⥤ DT}
    {push : ModC ⥤ ModM} {gstar : ModM ⥤ ModT} {rstar : ModC ⥤ ModCT} {pushT : ModCT ⥤ ModT}
    (bc : Rπ ⋙ Lg ⟶ Lr ⋙ RT) (ord : push ⋙ gstar ⟶ rstar ⋙ pushT)
    (sC : ModC ⥤ DC) (sM : ModM ⥤ DM) (sCT : ModCT ⥤ DCT) (sT : ModT ⥤ DT) (F : ModC)
    (iF : sM.obj (push.obj F) ≅ Rπ.obj (sC.obj F))
    (cmpR : Lr.obj (sC.obj F) ⟶ sCT.obj (rstar.obj F))
    (cmpG : Lg.obj (sM.obj (push.obj F)) ⟶ sT.obj (gstar.obj (push.obj F)))
    (iT : sT.obj (pushT.obj (rstar.obj F)) ≅ RT.obj (sCT.obj (rstar.obj F))) : Prop where
  eq : Lg.map iF.hom ≫ bc.app (sC.obj F) ≫ RT.map cmpR = cmpG ≫ sT.map (ord.app F) ≫ iT.hom

-- The base-change data are spelled with notations, not with `let`: the kernel unfolds far into
-- the sheaf constructions when it has to see through a `let`, which takes minutes here.
set_option quotPrecheck false in
local notation "hT⟨" T "⟩" => schemeStack_isDeligneMumford T
set_option quotPrecheck false in
local notation "XT⟨" π ", " g "⟩" => twoFibreProductStack (π).left g
set_option quotPrecheck false in
local notation "hXT⟨" π ", " g ", " hC ", " hM ", " T "⟩" =>
  dmStackFibreProduct_isDeligneMumford (π).left g hC hM hT⟨T⟩
set_option quotPrecheck false in
local notation "r⟨" C ", " π ", " g "⟩" =>
  (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (π).left g :
    StackInGroupoids.Hom (twoFibreProductStack (π).left g) (C).X)
set_option quotPrecheck false in
local notation "q⟨" π ", " g ", " T "⟩" =>
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (π).left g :
    StackInGroupoids.Hom (twoFibreProductStack (π).left g) (schemeStack T))
set_option quotPrecheck false in
local notation "πEt⟨" π ", " hC ", " hM "⟩" =>
  inducedEtaleRingedToposMorphism (π).left hM hC
set_option quotPrecheck false in
local notation "rEt⟨" C ", " π ", " g ", " hC ", " hM ", " T "⟩" =>
  inducedEtaleRingedToposMorphism r⟨C, π, g⟩ hC hXT⟨π, g, hC, hM, T⟩
set_option quotPrecheck false in
local notation "gEt⟨" g ", " hM ", " T "⟩" => inducedEtaleRingedToposMorphism g hM hT⟨T⟩
set_option quotPrecheck false in
local notation "qEt⟨" π ", " g ", " hC ", " hM ", " T "⟩" =>
  inducedEtaleRingedToposMorphism q⟨π, g, T⟩ hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩
set_option quotPrecheck false in
local notation "rStar⟨" C ", " π ", " g ", " hC ", " hM ", " T "⟩" =>
  Sheaf.modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (C).X))
    (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor XT⟨π, g⟩)) rEt⟨C, π, g, hC, hM, T⟩
/-- The ordinary base-change map `π_* ⋙ g^* ⟶ r^* ⋙ (π_T)_*` of module sheaves attached to a
comparison of the two composite pullbacks around a square of ringed sites: the right mate of the
inverse comparison. -/
def ordinaryBaseChangeOfSquare {CC CM CT CCT : Type 1}
    [SmallCategory.{1} CC] [SmallCategory.{1} CM] [SmallCategory.{1} CT] [SmallCategory.{1} CCT]
    {JC : GrothendieckTopology CC} {JM : GrothendieckTopology CM}
    {JT : GrothendieckTopology CT} {JCT : GrothendieckTopology CCT}
    {RC : Sheaf JC CommRingCat.{1}} {RM : Sheaf JM CommRingCat.{1}}
    {RTr : Sheaf JT CommRingCat.{1}} {RCT : Sheaf JCT CommRingCat.{1}}
    {πEt : RingedToposMorphism RM RC} {rEt : RingedToposMorphism RC RCT}
    {gEt : RingedToposMorphism RM RTr} {πTEt : RingedToposMorphism RTr RCT}
    (square : modulePullback RM RC πEt ⋙ modulePullback RC RCT rEt ≅
      modulePullback RM RTr gEt ⋙ modulePullback RTr RCT πTEt) :
    moduleDirectImage πEt ⋙ modulePullback RM RTr gEt ⟶
      modulePullback RC RCT rEt ⋙ moduleDirectImage πTEt :=
  mateEquiv (modulePullbackDirectImageAdjunction RM RC πEt)
    (modulePullbackDirectImageAdjunction RTr RCT πTEt) square.inv

/-- The two composite pullbacks around the 2-fibre square of `π` and `g`, on module sheaves of
the small étale sites, are isomorphic: the composition isomorphisms joined by the 2-cell. -/
def stackPullbackSquareIso {C M : StackOver ℂₛ} (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X)
    (hM : IsDeligneMumford M.X) (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) :
    modulePullback (RingEt[M.X]) (RingEt[C.X]) πEt⟨π, hC, hM⟩ ⋙ rStar⟨C, π, g, hC, hM, T⟩ ≅
      modulePullback (RingEt[M.X]) (RingEt[schemeStack T]) gEt⟨g, hM, T⟩ ⋙
        modulePullback (RingEt[schemeStack T]) (RingEt[XT⟨π, g⟩]) qEt⟨π, g, hC, hM, T⟩ := by
  have a := etaleModuleCompIso (π).left r⟨C, π, g⟩ hM hC hXT⟨π, g, hC, hM, T⟩
  have b := etaleModuleTwoIso (twoFibreProductComm.{0, 1} (π).left g) hM hXT⟨π, g, hC, hM, T⟩
  have c := etaleModuleCompIso g q⟨π, g, T⟩ hM hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩
  exact a.symm.trans (b.trans c)

/-- The ordinary base-change map `π_* ⋙ g^* ⟶ r^* ⋙ (π_T)_*` of module sheaves along
`g : T → M`, with `T` a scheme. -/
def stackOrdinaryBaseChange {C M : StackOver ℂₛ} (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X)
    (hM : IsDeligneMumford M.X) (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) :
    Sheaf.moduleDirectImage πEt⟨π, hC, hM⟩ ⋙
        modulePullback (RingEt[M.X]) (RingEt[schemeStack T]) gEt⟨g, hM, T⟩ ⟶
      rStar⟨C, π, g, hC, hM, T⟩ ⋙ Sheaf.moduleDirectImage qEt⟨π, g, hC, hM, T⟩ :=
  ordinaryBaseChangeOfSquare (stackPullbackSquareIso π hC hM T g)

/-- The comparison of the 2-fibre square, written out. -/
theorem stackPullbackSquareIso_eq {C M : StackOver ℂₛ} (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X)
    (hM : IsDeligneMumford M.X) (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) :
    stackPullbackSquareIso π hC hM T g =
      (etaleModuleCompIso (π).left r⟨C, π, g⟩ hM hC hXT⟨π, g, hC, hM, T⟩).symm ≪≫
        etaleModuleTwoIso (twoFibreProductComm.{0, 1} (π).left g) hM hXT⟨π, g, hC, hM, T⟩ ≪≫
        etaleModuleCompIso g q⟨π, g, T⟩ hM hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩ := by
  unfold stackPullbackSquareIso
  rfl

/-- `stackOrdinaryBaseChange` is the right mate of the comparison of the 2-fibre square. -/
theorem stackOrdinaryBaseChange_eq {C M : StackOver ℂₛ} (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X)
    (hM : IsDeligneMumford M.X) (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) :
    stackOrdinaryBaseChange π hC hM T g =
      (let square := (etaleModuleCompIso (π).left r⟨C, π, g⟩ hM hC hXT⟨π, g, hC, hM, T⟩).symm ≪≫
        etaleModuleTwoIso (twoFibreProductComm.{0, 1} (π).left g) hM hXT⟨π, g, hC, hM, T⟩ ≪≫
        etaleModuleCompIso g q⟨π, g, T⟩ hM hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩
      mateEquiv (modulePullbackDirectImageAdjunction _ _ πEt⟨π, hC, hM⟩)
        (modulePullbackDirectImageAdjunction _ _ qEt⟨π, g, hC, hM, T⟩) square.inv) := by
  unfold stackOrdinaryBaseChange ordinaryBaseChangeOfSquare
  rw [stackPullbackSquareIso_eq]
  rfl

set_option quotPrecheck false in
local notation "dBC⟨" C ", " π ", " g ", " hC ", " hM ", " T "⟩" =>
  dmDerivedBaseChangeComparison (π).left g hC hM hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩

/-- The degree-zero compatibility of base change around a square of ringed sites: under `iF` and
some degree-zero identification `iFT` of the pulled-back module, the degree-zero derived and
ordinary comparisons agree. It is stated over arbitrary ringed sites, so that the four morphisms
of ringed topoi of a concrete square are substituted only once. -/
structure RingedDegreeZeroCompat {CC CM CT CCT : Type 1}
    [SmallCategory.{1} CC] [SmallCategory.{1} CM] [SmallCategory.{1} CT] [SmallCategory.{1} CCT]
    {JC : GrothendieckTopology CC} {JM : GrothendieckTopology CM}
    {JT : GrothendieckTopology CT} {JCT : GrothendieckTopology CCT}
    (RC : Sheaf JC CommRingCat.{1}) (RM : Sheaf JM CommRingCat.{1})
    (RTr : Sheaf JT CommRingCat.{1}) (RCT : Sheaf JCT CommRingCat.{1})
    (πEt : RingedToposMorphism RM RC) (rEt : RingedToposMorphism RC RCT)
    (gEt : RingedToposMorphism RM RTr) (πTEt : RingedToposMorphism RTr RCT)
    (derivedBC : unboundedTotalDirectImage πEt ⋙ ringedToposTotalLeftPullback RM RTr gEt ⟶
      ringedToposTotalLeftPullback RC RCT rEt ⋙ unboundedTotalDirectImage πTEt)
    (ordinaryBC : moduleDirectImage πEt ⋙ modulePullback RM RTr gEt ⟶
      modulePullback RC RCT rEt ⋙ moduleDirectImage πTEt)
    (F : SheafOfModules.{1} (ringCatSheaf RC))
    (iF : (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RM)) 0).obj
        ((moduleDirectImage πEt).obj F) ≅
      (unboundedTotalDirectImage πEt).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) 0).obj F)) :
    Prop where
  exists_iso : ∃ iFT : (DerivedCategory.singleFunctor
        (SheafOfModules.{1} (ringCatSheaf RTr)) 0).obj
        ((moduleDirectImage πTEt).obj ((modulePullback RC RCT rEt).obj F)) ≅
      (unboundedTotalDirectImage πTEt).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RCT)) 0).obj
          ((modulePullback RC RCT rEt).obj F)),
    DegreeZeroBaseChangeSquare derivedBC ordinaryBC
      (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) 0)
      (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RM)) 0)
      (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RCT)) 0)
      (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RTr)) 0) F iF
      (ringedToposSinglePullbackComparison rEt 0 F)
      (ringedToposSinglePullbackComparison gEt 0 ((moduleDirectImage πEt).obj F)) iFT

/-- The degree-zero compatibility of base change along `g : T → M`: under `iF` and some
degree-zero identification `iFT` on the pulled-back family, the degree-zero derived and ordinary
base-change comparisons agree. -/
structure StackBaseChangeCompat {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) (F : ModEt[C.X])
    (iF : (single₀[M.X]).obj
        ((Sheaf.moduleDirectImage πEt⟨π, hC, hM⟩).obj F) ≅
      (unboundedTotalDirectImage πEt⟨π, hC, hM⟩).obj ((single₀[C.X]).obj F))
    (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) : Prop where
  compat : RingedDegreeZeroCompat (RingEt[C.X]) (RingEt[M.X]) (RingEt[schemeStack T])
    (RingEt[XT⟨π, g⟩]) πEt⟨π, hC, hM⟩ rEt⟨C, π, g, hC, hM, T⟩ gEt⟨g, hM, T⟩
    qEt⟨π, g, hC, hM, T⟩ (dBC⟨C, π, g, hC, hM, T⟩) (stackOrdinaryBaseChange π hC hM T g) F iF

/-- Base-change data along `g : T → M` (`T` a scheme) for a finite locally free module `F` on
`C` with a degree-zero identification `iF : π_*F[0] ≅ Rπ_*(F[0])`: the pulled-back direct image
is finite locally free; the ordinary base-change comparison and the derived base-change
comparison in every degree are isomorphisms; and under `iF` and some degree-zero identification
`iFT` on the pulled-back family, the degree-zero derived and ordinary comparisons agree. The
derived pullbacks are written as total left derived module pullbacks, which for `g` is the DM
derived pullback (`dmStackDerivedPullback_eq`). -/
structure StackBaseChangeData {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) (F : ModEt[C.X])
    (iF : (single₀[M.X]).obj
        ((Sheaf.moduleDirectImage πEt⟨π, hC, hM⟩).obj F) ≅
      (unboundedTotalDirectImage πEt⟨π, hC, hM⟩).obj ((single₀[C.X]).obj F))
    (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) : Prop where
  finite : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack T])
    ((Sheaf.moduleDirectImage qEt⟨π, g, hC, hM, T⟩).obj
      ((rStar⟨C, π, g, hC, hM, T⟩).obj F))
  ordinary : IsIso ((stackOrdinaryBaseChange π hC hM T g).app F)
  derived : ∀ n : ℤ, IsIso ((dBC⟨C, π, g, hC, hM, T⟩).app
    ((DerivedCategory.singleFunctor (ModEt[C.X]) n).obj F))
  compat : StackBaseChangeCompat π hC hM F iF T g

/-- The output of the stack form of the acyclic-pushforward base-change theorem: a natural
family of degree-zero identifications `π_*F[0] ≅ Rπ_*(F[0])` for fibre-acyclic finite locally
free `F`, finite local freeness of `π_*F`, and base-change data along every `g : T → M`
from a scheme `T`. -/
structure StackAcyclicPushforwardData {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) where
  iDeg0 : ∀ (F : ModEt[C.X]), SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F →
    StackFibreAcyclic π hC hM F →
      ((single₀[M.X]).obj
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj F) ≅
        (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj
          ((single₀[C.X]).obj F))
  naturality : ∀ (F G : ModEt[C.X])
    (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F) (hFV : StackFibreAcyclic π hC hM F)
    (hG : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) G) (hGV : StackFibreAcyclic π hC hM G)
    (φ : F ⟶ G),
      (single₀[M.X]).map
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).map φ) ≫
        (iDeg0 G hG hGV).hom =
      (iDeg0 F hF hFV).hom ≫
        (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).map
          ((single₀[C.X]).map φ)
  finite : ∀ (F : ModEt[C.X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hM F),
      SheafOfModules.isFiniteLocallyFree (Oet[M.X])
        ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj F)
  baseChange : ∀ (F : ModEt[C.X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hM F) (T : Scheme.{0})
    (g : StackInGroupoids.Hom (schemeStack T) M.X),
      StackBaseChangeData π hC hM F (iDeg0 F hF hFV) T g

end HodgeAtoms.Stack
