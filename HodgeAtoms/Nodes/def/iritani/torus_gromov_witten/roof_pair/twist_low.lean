module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.projection_twist
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.gluing_field
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.gluing_orbit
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

/-- Projection-preserving changes of the chosen torsor map in the two ranks
used for graph restriction. -/
theorem mixedProjectionTwist_lowRank
    (Y : SmoothProjectiveComplexVariety) (G : Grp (Over S)) (hG : IsSplitTorusOver G)
    [ModObj G.X Y.over] {m : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin m)) ⟶ G)
    (hm : m = 1 ∨ m = 2) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d) :
    let M := stableMapEquivariantChowStack Y G hG n β ρ
    let q := stackActionQuotientForget (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin m))) M.stack M.action
    ∀ (L : StackOver.Hom (a.mixed q) (a.mixed q)),
      L.left.vcomp (StackOver.twoFibreProductFst q a.classifying).left =
        (StackOver.twoFibreProductFst q a.classifying).left →
      L.left.vcomp (StackOver.twoFibreProductSnd q a.classifying).left =
        (StackOver.twoFibreProductSnd q a.classifying).left →
      L.left.IsFiberwiseEquiv := by
  rcases hm with rfl | rfl
  · intro M q L hf hg
    have hT : IsSplitTorusOver (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))) :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
    intro V
    refine Stack.isEquivalence_of_gluing_field hT q.left a.classifying.left L.left
      (eqToIso hf) (eqToIso hg) ?_ V
    intro z hz hk K inst x e
    obtain ⟨r, hs, hn, h1, t, hendpoint⟩ := Stack.gluing_orbit_natural hT q.left a.classifying.left
      z hz hk _ x e
    rw [← hendpoint, ← h1]
    refine mixedNaturalUnit_orbit_constant Y G hG ρ n β a z hz hk K x r ?_ hn t
    intro W b u
    rw [hs]
    rfl
  · intro M q L hf hg
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
      (mixedProjectionTwist_pair_isEquivalence Y G hG ρ n β a L.left (eqToIso hf) (eqToIso hg))

end HodgeAtoms
