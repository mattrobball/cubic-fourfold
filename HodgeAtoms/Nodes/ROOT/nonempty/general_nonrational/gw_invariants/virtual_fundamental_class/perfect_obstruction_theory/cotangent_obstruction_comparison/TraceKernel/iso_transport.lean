module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.mate_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_conormal_comparison
public meta import HodgeAtoms.Blueprint.Attr
public noncomputable section
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
set_option autoImplicit false

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option quotPrecheck false in
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction


open HodgeAtoms.SchemeEtaleZariski
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)


set_option quotPrecheck false
local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)

/-- If a mate agrees with a scheme map on pulled sections over all opens,
the étale map agrees with that scheme map in the pullback model. -/
theorem traceKernel_chart_iso_transport {U P : Scheme.{u}} (i : U ⟶ P)
    (N : P.Modules) (L : U.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B C : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf P A)
    (s : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (t : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj L.val ≅ schemeEtaleZariskiModulePresheaf U C)
    (f : (Scheme.Modules.pullback i).obj N ⟶ L) [IsIso f] (b : B ⟶ C) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    ∀ (m : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ B)
      (d : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ C),
    isChartModulePullbackMap i N A B r s m → m ≫ b = d →
    (∀ (W : P.Opens) (x : Γ(N,W)),
      t.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (f.app _ (i.pullbackSections N W x))) =
        chartMateSection i ((Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv A C d)
          W (r.hom.app (op W) (ULift.up x))) →
    ∀ (V : U.Opens) (y : Γ((Scheme.Modules.pullback i).obj N,V)),
      cast (etaleZariskiDirectImage_obj_eq_top U C V)
        (t.hom.app (op V) (ULift.up (f.app V y))) =
      (b.val.app (op (OpenAt U V))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U B V) (s.hom.app (op V) (ULift.up y))) := by
  refine fun m d hm hd hf V y => ?_
  obtain ⟨e,hev⟩ := traceKernel_model_comp t f
  have h := traceKernel_mate_transport i N A B C r s e b m d hm hd
    (fun W x => (hev (i ⁻¹ᵁ W) (i.pullbackSections N W x)).trans (hf W x)) V y
  exact (congrArg (cast (etaleZariskiDirectImage_obj_eq_top U C V)) (hev V y).symm).trans h

/-- For a flat cartesian base change, the conormal comparison in the ideal models is invertible. -/
theorem traceKernel_conormal_flat_iso
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {j : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j] [Flat r] (sq : IsPullback j h r i) :
    IsIso ((Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
        conormalSquareMap sq.w ≫ j.conormalObjIsoPullbackKer.hom) := by
  rw [← traceKernel_conormal_comparison sq]
  infer_instance

end HodgeAtoms.Stack
