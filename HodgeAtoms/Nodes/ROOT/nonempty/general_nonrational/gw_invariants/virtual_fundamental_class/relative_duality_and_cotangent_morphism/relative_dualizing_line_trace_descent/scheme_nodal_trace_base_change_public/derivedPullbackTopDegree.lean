module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.native_derived_pullback_iso_stacks
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedQuasicoherentDerivedSquare
import StacksFrontier.AlgebraicGeometry.Duality.C1590Private.RelativeDualizingSheaf

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- The derived pullback along any morphism of a complex with cohomology in degrees at most zero has
cohomology in degrees at most zero, and quasi-coherent degree zero cohomology if the complex has. -/
theorem derivedPullback_isLE_and_isQuasicoherent {X S : Scheme.{u}} (f : X ⟶ S)
    (E : DerivedCategory S.Modules) (hLE : E.IsLE 0)
    (hE : ((DerivedCategory.homologyFunctor S.Modules 0).obj E).IsQuasicoherent) :
    (L[f].obj E).IsLE 0 ∧
      ((DerivedCategory.homologyFunctor X.Modules 0).obj (L[f].obj E)).IsQuasicoherent := by
  have hc : ∀ {Y : Scheme.{u}} (K : DerivedCategory Y.Modules),
      @DerivedCategory.IsLE Y.Modules _ _
        (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y)
        ((Stacks.StacksDraft.DerivedModel.schemeModulesComparison Y).functor.obj K) 0 ↔ K.IsLE 0 := by
    intro Y K
    rw [@DerivedCategory.isLE_iff Y.Modules _ _ (HasDerivedCategory.standard _),
      @DerivedCategory.isLE_iff Y.Modules _ _
        (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y)]
    exact forall_congr' fun i => forall_congr' fun _ =>
      ((Stacks.StacksDraft.DerivedModel.grothendieckModelEquivHomologyIso (C := Y.Modules) i).app
        K).isZero_iff
  let G := (Stacks.StacksDraft.DerivedModel.schemeModulesComparison S).functor.obj E
  have hG := (hc E).2 hLE
  let e := (SchemeEtaleZariski.nativeDerivedPullbackIsoStacks f).app E
  have h1 := Stacks.AlgebraicGeometry.C1590Private.isLE_derivedPullback_obj f G 0 hG
  have h2 : @DerivedCategory.IsLE X.Modules _ _
      (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X)
      ((Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor.obj (L[f].obj E)) 0 := by
    have : (@DerivedCategory.TStructure.t X.Modules _ _
        (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X)).IsLE
      (((Stacks.StacksDraft.DerivedModel.schemeModulesComparison S).functor ⋙
        Stacks.Duality.derivedPullback f).obj E) 0 := h1
    exact (@DerivedCategory.TStructure.t X.Modules _ _
      (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X)).isLE_of_iso e.symm 0
  refine ⟨(hc _).1 h2, ?_⟩
  let i := ((Stacks.StacksDraft.DerivedModel.grothendieckModelEquivHomologyIso
      (C := X.Modules) 0).app (L[f].obj E)).symm ≪≫
    (@DerivedCategory.homologyFunctor X.Modules _ _
      (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X) 0).mapIso e ≪≫
    Stacks.AlgebraicGeometry.C1590Private.homologyDerivedPullbackTopDegreeIso f G 0 hG ≪≫
    (Scheme.Modules.pullback f).mapIso ((Stacks.StacksDraft.DerivedModel.grothendieckModelEquivHomologyIso
      (C := S.Modules) 0).app E)
  have hq : SheafOfModules.IsQuasicoherent ((Scheme.Modules.pullback f).obj
    ((DerivedCategory.homologyFunctor S.Modules 0).obj E)) := inferInstance
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso i.symm hq

end HodgeAtoms
