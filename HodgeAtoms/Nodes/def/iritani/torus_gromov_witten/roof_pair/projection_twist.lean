module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.gluing
import HodgeAtoms.Nodes.def.chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.def.stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- Two projection isomorphisms detect equivalences of the mixed stable map
stack for an arbitrary rank-two torus representation. -/
theorem mixedProjectionTwist_pair_isEquivalence
    (Y : SmoothProjectiveComplexVariety) (G : Grp (Over S)) (hG : IsSplitTorusOver G)
    [ModObj G.X Y.over] (ρ : T ⟶ G) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 2 v d) :
    let M := stableMapEquivariantChowStack Y G hG n β ρ
    let q := stackActionQuotientForget T M.stack M.action
    let D := (a.mixed q).X.toSchPseudofunctor
    ∀ (τ : D ⟶ D),
      (τ ≫ fst.{1,0} q.left a.classifying.left ≅ fst.{1,0} q.left a.classifying.left) →
      (τ ≫ snd.{1,0} q.left a.classifying.left ≅ snd.{1,0} q.left a.classifying.left) →
      ∀ V : Scheme.{0}, (τ.app ⟨op V⟩).toFunctor.IsEquivalence := by
  intro M q D τ i j V
  have hT : IsSplitTorusOver T :=
    ⟨ULift (Fin 2), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  refine Stack.isEquivalence_of_gluing_field_pair hT q.left a.classifying.left τ i j ?_ V
  intro z hz hk K inst B x r hs hn t
  refine mixedNaturalUnit_orbit_constant Y G hG ρ n β a z hz hk K x r ?_ hn t
  intro W b u
  rw [hs]
  rfl

end HodgeAtoms
