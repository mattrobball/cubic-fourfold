module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_pullback_zero
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed

namespace HodgeAtoms.Stack

universe u

/-- A monomorphism of lines defines the dual-tensor Cartier ideal, and its
canonical section vanishes on a test scheme precisely when the map pulls back to zero. -/
theorem forgettingCartier_of_line_map
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (P N : SheafOfModules.{u + 1, u + 1, u + 1, u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    [TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) P]
    [TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) N]
    (f : P ⟶ N) [Mono f] :
    ∃ D : StackEffectiveCartierDivisor X hX,
      Nonempty (D.ideal ≅ TauCeti.SheafOfModules.tensorProduct
        (structureSheafCommRing X.toSchPseudofunctor) P N.dual) ∧
      ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
        letI := StackEffectiveCartierDivisor.isInvertible_lineBundle hX D
        (locallyFreeSectionZeroSubstack hX
          (StackEffectiveCartierDivisor.lineBundle hX D)
          ⟨inferInstance, inferInstance⟩
          (StackEffectiveCartierDivisor.canonicalSection hX D)).objects.prop ⟨op T⟩ x ↔
        (dmModulePullback
          (projectiveBundlePoint (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
          hX (schemeStack_isDeligneMumford T)).map f = 0 := by
  obtain ⟨D,e,he⟩ := forgettingCartier_divisor_of_mono hX P N f
  refine ⟨D,⟨e⟩,?_⟩
  intro T x
  refine (canonicalSection_zero_iff hX D T x).trans ?_
  let g := projectiveBundlePoint (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck)
  let hT := schemeStack_isDeligneMumford T
  let R := structureSheafCommRing X.toSchPseudofunctor
  let S := structureSheafCommRing (schemeStack T).toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism g hX hT
  let F := Sheaf.modulePullback R S φ
  have : F.Monoidal := Sheaf.modulePullbackMonoidal R S φ
  have : F.Additive := by
    have h := dmModulePullback_additive g hX hT
    rw [dmModulePullback_def] at h
    exact h
  let B := TauCeti.SheafOfModules.ringCatSheaf R
  let bridge : TauCeti.SheafOfModules.tensorProduct R P N.dual ≅ P ⊗ N.dual :=
    TauCeti.SheafOfModules.tensorProductIso R P N.dual ≪≫
      (SheafOfModules.tensorUnderlyingIso P N.dual).symm
  have : IsIso ((ihom.ev N).app (SheafOfModules.unit B)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible.{u + 1} (R := R) N
  let eval : N ⊗ N.dual ≅ SheafOfModules.unit B :=
    asIso ((ihom.ev N).app (SheafOfModules.unit B))
  rw [dmModulePullback_def, he, Functor.map_comp]
  exact (Preadditive.IsIso.comp_left_eq_zero (F.map e.hom) _).trans
    (forgettingCartier_pullback_inclusion_zero F f eval bridge)

end HodgeAtoms.Stack
