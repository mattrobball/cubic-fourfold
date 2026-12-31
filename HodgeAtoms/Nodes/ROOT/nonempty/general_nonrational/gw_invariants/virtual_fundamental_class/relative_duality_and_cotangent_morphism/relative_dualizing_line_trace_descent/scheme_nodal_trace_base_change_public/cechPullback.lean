module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.cechPullback.topCohomologyPullbackCechIso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback derivedAdjunction)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open Opposite TopologicalSpace
open CategoryTheory.Limits (IsTerminal isTerminalTop)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor


/-- The comparison of Čech cohomology with sheaf cohomology commutes with pullback along a morphism
of schemes. -/
theorem cohomologyPullback_homologyCechComplexIso {X Y : Scheme.{u}} (g : Y ⟶ X) {ι : Type u}
    (U : ι → X.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hU' : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf fun i => g ⁻¹ᵁ U i))
    (hcover' : ⨆ i, g ⁻¹ᵁ U i = ⊤) (M : X.Modules) [M.IsQuasicoherent] (M' : Y.Modules)
    [M'.IsQuasicoherent] (φ : M ⟶ (Scheme.Modules.pushforward g).obj M') (n : ℕ)
    (x : ((cechComplexFunctor U).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj).homology n) :
    (cohomologyFunctor Y n).map (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M
          M').symm φ) (g.cohomologyPullback M n
        ((Scheme.Modules.homologyCechComplexIsoCohomology U hU hcover M n).hom x)) =
      (Scheme.Modules.homologyCechComplexIsoCohomology (fun i => g ⁻¹ᵁ U i) hU' hcover' M' n).hom
        (HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map
              ((SheafOfModules.toSheaf X.ringCatSheaf).map φ).hom ≫
            (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g.base) U
              ((SheafOfModules.toSheaf Y.ringCatSheaf).obj M').obj
              fun _ _ ↦ inferInstance).inv) n x) := by
  -- Vanishing of the higher cohomology of quasi-coherent sheaves on affine opens,
  -- giving the Leray hypotheses for both covers.
  have hM : ∀ s : Finset ι, s.Nonempty → ∀ k,
      Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj M).H' (k + 1) (s.inf U)) :=
    fun s hs k ↦ Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M (hU s hs) k
  have hM' : ∀ s : Finset ι, s.Nonempty → ∀ k,
      Subsingleton (((SheafOfModules.toSheaf Y.ringCatSheaf).obj M').H' (k + 1)
        (s.inf fun i ↦ g ⁻¹ᵁ U i)) :=
    fun s hs k ↦ Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M' (hU' s hs) k
  -- Both comparisons of Čech cohomology with cohomology are Leray's isomorphism.
  rw [Scheme.Modules.homologyCechComplexIsoCohomology_def U hU hcover M hM n,
    Scheme.Modules.homologyCechComplexIsoCohomology_def (fun i ↦ g ⁻¹ᵁ U i) hU' hcover' M' hM' n]
  -- Unfold the pullback on cohomology (it is `Sheaf.H.pullback` followed by the map of the
  -- comparison), applied to elements; all of these unfoldings are definitional.
  rw [AlgebraicGeometry.Scheme.Hom.cohomologyPullback_def]
  set ψ := ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M M').symm φ
  have hpush : ∀ w, (cohomologyFunctor Y n).map ψ w =
      CategoryTheory.Sheaf.H.map ((SheafOfModules.toSheaf Y.ringCatSheaf).map ψ) n w :=
    fun _ ↦ rfl
  erw [hpush _]
  have hcomp : ∀ w, ((CategoryTheory.Sheaf.H.map
        ((AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison g).app M) n).comp
        (CategoryTheory.Sheaf.H.pullback
          ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
          ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
            (AddCommGrpCat.of (ULift ℤ))).inv
          ((Scheme.Modules.toSheaf X).obj M) n)) w =
      CategoryTheory.Sheaf.H.map
          ((AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison g).app M) n
        (CategoryTheory.Sheaf.H.pullback
          ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
          ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
            (AddCommGrpCat.of (ULift ℤ))).inv
          ((Scheme.Modules.toSheaf X).obj M) n w) :=
    fun _ ↦ rfl
  erw [hcomp _, ← CategoryTheory.Sheaf.H.map_comp_apply]
  -- The adjoint comparison on underlying sheaves, as a map of sheaves on Y.
  have hmate : (AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison g).app M ≫
        (SheafOfModules.toSheaf Y.ringCatSheaf).map ψ =
      (((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv
          ((Scheme.Modules.toSheaf X).obj M)
          ((SheafOfModules.toSheaf Y.ringCatSheaf).obj M')).symm
        ((Scheme.Modules.toSheaf X).map φ) := by
    apply (((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv _ _).injective
    erw [Equiv.apply_symm_apply, Adjunction.homEquiv_apply, Functor.map_comp, ← Category.assoc,
      ← AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison_unit g M]
    show (SheafOfModules.toSheaf X.ringCatSheaf).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) ≫
        (SheafOfModules.toSheaf X.ringCatSheaf).map
          ((Scheme.Modules.pushforward g).map ψ) =
      (SheafOfModules.toSheaf X.ringCatSheaf).map φ
    calc (SheafOfModules.toSheaf X.ringCatSheaf).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) ≫
        (SheafOfModules.toSheaf X.ringCatSheaf).map
          ((Scheme.Modules.pushforward g).map ψ)
        = (SheafOfModules.toSheaf X.ringCatSheaf).map
            ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
              (Scheme.Modules.pushforward g).map ψ) :=
          (Functor.map_comp _ _ _).symm
      _ = (SheafOfModules.toSheaf X.ringCatSheaf).map φ := by
          congr 1
          show (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M M' ψ = φ
          exact Equiv.apply_symm_apply _ _
  erw [hmate]
  -- The topological comparison pulled back along `g.base` closes the diagram.
  have hkey := topCohomologyPullbackCechIso g.base U hcover
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)
    ((SheafOfModules.toSheaf Y.ringCatSheaf).obj M')
    hM hM' hcover'
    ((SheafOfModules.toSheaf X.ringCatSheaf).map φ) n
  exact (ConcreteCategory.congr_hom hkey x).symm

end HodgeAtoms
