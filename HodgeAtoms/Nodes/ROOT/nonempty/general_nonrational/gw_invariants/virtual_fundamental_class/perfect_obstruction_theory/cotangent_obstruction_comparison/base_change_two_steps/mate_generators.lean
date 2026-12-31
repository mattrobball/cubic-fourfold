module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.section_map_comparison.etale_zariski_pullback_hom
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.mate
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "εP" X:arg => etaleZariskiRingedToposMorphism X

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

/-- To compute a mate on a pulled-back scheme module it suffices to
compare the images of sections from the base on all its opens. -/
theorem chartMateSection_of_generators {V U Z : Scheme.{u}} (h : V ⟶ U) (g : U ⟶ Z)
    (N : Z.Modules) (B : V.Modules)
    (MU : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing V)))
    (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback g).obj N).val ≅ schemeEtaleZariskiModulePresheaf U MU)
    (rV : uliftModulePresheaf.{u + 1} V.ringCatSheaf.obj B.val ≅ schemeEtaleZariskiModulePresheaf V MV)
    (m : MU ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap h)
      (SDM U) (SDM V))).obj MV)
    (f : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj N) ⟶ B)
    (hf : ∀ (W : Z.Opens) (y : Γ(N, W)),
      rV.hom.app (op (h ⁻¹ᵁ (g ⁻¹ᵁ W))) (ULift.up (f.app _
        (h.pullbackSections _ (g ⁻¹ᵁ W) (g.pullbackSections N W y)))) =
      chartMateSection h m (g ⁻¹ᵁ W)
        (rU.hom.app (op (g ⁻¹ᵁ W)) (ULift.up (g.pullbackSections N W y)))) :
    ∀ (W : U.Opens) (y : Γ((Scheme.Modules.pullback g).obj N, W)),
      rV.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (f.app _ (h.pullbackSections _ W y))) =
        chartMateSection h m W (rU.hom.app (op W) (ULift.up y)) := by
  obtain ⟨e, he, _⟩ := etaleZariskiPullbackHom h MU MV
    ((Scheme.Modules.pullback g).obj N) B rU rV _ (schemeEtaleZariskiRingedSquare h).choose m
  let adj := (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv
    ((Scheme.Modules.pullback g).obj N) B
  have he' (W : U.Opens) (y : Γ((Scheme.Modules.pullback g).obj N, W)) :
      rV.hom.app (op (h ⁻¹ᵁ W)) (ULift.up ((adj e).app W y)) =
        chartMateSection h m W (rU.hom.app (op W) (ULift.up y)) := by
    let t := chartMateSection h m W (rU.hom.app (op W) (ULift.up y))
    have ht : ULift.up ((adj e).app W y) = rV.inv.app (op (h ⁻¹ᵁ W)) t := by
      unfold t
      rw [chartMateSection_def]
      exact he W y
    exact (congrArg (rV.hom.app (op (h ⁻¹ᵁ W))) ht).trans
      (congrArg (fun k => k.app (op (h ⁻¹ᵁ W)) t) rV.inv_hom_id)
  have hfe : adj f = adj e := by
    apply Scheme.Modules.pullback_hom_ext (g := g) (M := N)
    intro W y
    have hx := (hf W y).trans (he' _ _).symm
    have hh := congrArg (rV.inv.app (op (h ⁻¹ᵁ (g ⁻¹ᵁ W)))) hx
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← PresheafOfModules.comp_app, rV.hom_inv_id] at hh
    dsimp only [adj]
    rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
    exact congrArg ULift.down hh
  intro W y
  have hs := he' W y
  rw [← hfe] at hs
  dsimp only [adj] at hs
  rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply] at hs
  exact hs

end HodgeAtoms.Stack
