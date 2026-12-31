module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

section

variable {ι Y Z : Type} [Finite ι] [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
  [ContinuousSMul (ι → ℂˣ) Y] [TopologicalSpace Z] [MulAction (ι → ℂˣ) Z]
  [ContinuousSMul (ι → ℂˣ) Z]

/-- In degrees at most `2m`, the stage-`m` component of an identity-torus Borel pullback is the
singular cohomology pullback along the descended stage map. -/
@[blueprint "torus_borel_pullback_id_stage"]
theorem torusBorelPullback_id_stage_apply (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = t • f y) (x : torusBorelCohomology ι Z) (m : ℕ)
    {d : ℕ} (hd : d ≤ 2 * m) :
    ((torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id f hf x).val m) d =
      (TopCat.singularCohomologyMap
        (torusBorelDescend (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _) (fun _ _ => rfl) f hf) d).hom
        ((x.val m) d) := by
  let D : torusBorelApproximation ι Y m ⟶ torusBorelApproximation ι Z m :=
    torusBorelDescend (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _) (fun _ _ => rfl) f hf
  let S := torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y m
  -- The target map for `f` is the target map for the identity followed by the descended map.
  have hfac : torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id Y)
        (fun _ _ => rfl) m ≫ D =
      torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ)) f hf m := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
    letI := torusRoofAction (Y := Y) (MonoidHom.id (ι → ℂˣ)) m
    obtain ⟨v, q, rfl⟩ := torusBorelRoof_exists_rep (MonoidHom.id (ι → ℂˣ)) m p
    exact (congrArg D.hom (torusBorelRoofTarget_cast_mk (MonoidHom.id (ι → ℂˣ))
        (ContinuousMap.id Y) (fun _ _ => rfl) m v q)).trans
      ((torusBorelDescend_mk (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _) (fun _ _ => rfl) f hf
        q.1 q.2).trans
        (torusBorelRoofTarget_cast_mk (MonoidHom.id (ι → ℂˣ)) f hf m v q).symm)
  have h1 := torusBorelRoof_id_pullback_eq_of_le (ordinaryCohomologyPullback ℂ D.hom (x.val m)) hd
  rw [← ordinaryCohomologyPullback_comp_stage (torusBorelRoofTarget (MonoidHom.id (ι → ℂˣ))
      (ContinuousMap.id Y) (fun _ _ => rfl) m) D, hfac,
    ← torusBorelPullback_spec (MonoidHom.id (ι → ℂˣ)) continuous_id f hf x m] at h1
  have hSiso : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) S d) :=
    (torusBorelRoofSource_isNConnected (MonoidHom.id (ι → ℂˣ)) continuous_id
      m).isIso_singularCohomologyMap ℂ ℂ (ModuleCat.of ℂ ℂ) (m := d) (by omega)
  have hinj : Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) S d).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have h2 := hinj ((Stack.ordinaryCohomologyPullback_apply ℂ S _ d).symm.trans
    (h1.trans (Stack.ordinaryCohomologyPullback_apply ℂ S _ d)))
  exact h2.symm.trans (Stack.ordinaryCohomologyPullback_apply ℂ D (x.val m) d)

end

end HodgeAtoms
