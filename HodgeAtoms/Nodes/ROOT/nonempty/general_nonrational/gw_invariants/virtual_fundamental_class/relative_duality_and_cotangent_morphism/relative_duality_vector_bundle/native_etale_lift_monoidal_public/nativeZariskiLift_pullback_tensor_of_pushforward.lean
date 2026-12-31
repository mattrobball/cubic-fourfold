module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.tensorOfMateComparisons

public section
open CategoryTheory MonoidalCategory AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
universe u

attribute [local irreducible] nativeZariskiModuleLift zariskiLiftedRingedToposMorphism
  CategoryTheory.Sheaf.modulePullback CategoryTheory.Sheaf.moduleDirectImage
  CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction
set_option backward.isDefEq.respectTransparency false

/-- The ordinary pullback comparison preserves the canonical tensorators whenever
the mate comparison does so on the source scheme. -/
theorem nativeZariskiLift_pullback_tensor_of_pushforward {C T : Scheme.{u}} (g : C ⟶ T)
    (M N : T.Modules)
    (h : ∀ M N : C.Modules,
      let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} g
      nativeZariskiModuleLiftTensor T ((Scheme.Modules.pushforward g).obj M)
          ((Scheme.Modules.pushforward g).obj N) ≫
        (nativeZariskiModuleLift T).map
          (Functor.LaxMonoidal.μ (Scheme.Modules.pushforward g) M N) ≫
        (nativeZariskiModuleLift_pushforward g).choose.hom.app (M ⊗ N) =
      ((nativeZariskiModuleLift_pushforward g).choose.hom.app M ⊗ₘ
          (nativeZariskiModuleLift_pushforward g).choose.hom.app N) ≫
        moduleDirectImageLaxMonoidalMu φ
          ((nativeZariskiModuleLift C).obj M) ((nativeZariskiModuleLift C).obj N) ≫
        (moduleDirectImage φ).map (nativeZariskiModuleLiftTensor C M N)) :
    let RT := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let RC := (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
    let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} g
    letI := modulePullbackMonoidal RT RC φ
    letI := Scheme.Modules.pullbackOplaxMonoidal g
    Functor.LaxMonoidal.μ (modulePullback RT RC φ)
        ((nativeZariskiModuleLift T).obj M) ((nativeZariskiModuleLift T).obj N) ≫
      (modulePullback RT RC φ).map (nativeZariskiModuleLiftTensor T M N) ≫
      (HodgeAtoms.Stack.nativeZariskiLift_pullback g).app (M ⊗ N) ≫
      (nativeZariskiModuleLift C).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N) =
    ((HodgeAtoms.Stack.nativeZariskiLift_pullback g).app M ⊗ₘ
        (HodgeAtoms.Stack.nativeZariskiLift_pullback g).app N) ≫
      nativeZariskiModuleLiftTensor C
        ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N) := by
  let RT := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let RC := (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
  let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} g
  letI := modulePullbackMonoidal RT RC φ
  letI := moduleDirectImageLaxMonoidal RT RC φ
  letI := (nativeZariskiModuleLift_monoidal_exists T).choose
  letI := (nativeZariskiModuleLift_monoidal_exists C).choose
  exact tensorOfMateComparisons
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (modulePullbackDirectImageAdjunction RT RC φ)
    (G := nativeZariskiModuleLift T) (H := nativeZariskiModuleLift C)
    (nativeZariskiLift_pullback g) (nativeZariskiModuleLift_pushforward g).choose.hom
    (nativeZariskiLift_pullback_mateEquiv g)
    (nativeZariskiModuleLiftTensor T) (nativeZariskiModuleLiftTensor C)
    (nativeZariskiModuleLift_monoidal_exists T).choose_spec.1
    (nativeZariskiModuleLift_monoidal_exists C).choose_spec.1 M N
    (by rw [Adjunction.leftAdjointOplaxMonoidal_δ])
    (leftAdjoint_δ_comp_modulePullbackMonoidal_μ RT RC φ _ _) h

end HodgeAtoms
