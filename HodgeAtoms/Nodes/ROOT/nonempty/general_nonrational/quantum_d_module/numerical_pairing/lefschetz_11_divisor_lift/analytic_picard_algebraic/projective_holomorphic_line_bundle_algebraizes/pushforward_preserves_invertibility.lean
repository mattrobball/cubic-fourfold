module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.CategoryTheory.Sites.Spaces
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms

public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- Pushforward along a continuous functor of opens that lifts covers, with bijective scalar
components, preserves TauCeti invertibility. -/
@[blueprint "pushforward_preserves_invertibility"]
theorem pushforward_preserves_invertibility
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : (Opens Y) ⥤ (Opens X))
    [F.IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)]
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    (hφ : ∀ V : Opens Y, Function.Bijective (ConcreteCategory.hom (φ.hom.app (op V))))
    (M : SheafOfModules R)
    [hM : TauCeti.SheafOfModules.IsInvertible M]
    (hlift : ∀ {ι : Type} (U : ι → Opens X),
      (Opens.grothendieckTopology X).CoversTop U →
      ∃ V : ι → Opens Y,
        (Opens.grothendieckTopology Y).CoversTop V ∧
          ∀ i, F.obj (V i) ≤ U i) :
    TauCeti.SheafOfModules.IsInvertible ((SheafOfModules.pushforward φ).obj M) := by
  let atlas := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
  obtain ⟨V, hVcover, hVle⟩ := hlift atlas.X atlas.coversTop
  let γ : ∀ i : atlas.I,
      SheafOfModules.unit (R.over (atlas.X i)) ≅ M.over (atlas.X i) := fun i =>
    (TauCeti.SheafOfModules.freePUnitIsoUnit (R.over (atlas.X i))).symm ≪≫ atlas.iso i
  let frame : ∀ i : atlas.I, M.val.obj (op (atlas.X i)) := fun i =>
    (SheafOfModules.overSectionsEquiv M (atlas.X i))
      ((M.over (atlas.X i)).unitHomEquiv (γ i).hom)
  let framePush : ∀ i : atlas.I,
      ((SheafOfModules.pushforward φ).obj M).val.obj (op (V i)) := fun i =>
    M.val.map (homOfLE (hVle i)).op (frame i)
  have hγ : ∀ i : atlas.I,
      (M.over (atlas.X i)).unitHomEquiv.symm
        ((SheafOfModules.overSectionsEquiv M (atlas.X i)).symm (frame i)) =
        (γ i).hom := by
    intro i
    dsimp only [frame]
    simp only [Equiv.symm_apply_apply]
  -- (A) Atlas frames have bijective multiplication on every subopen of atlas.X i.
  have hbij_frame : ∀ (i : atlas.I) (Z : Opens X) (g : Z ⟶ atlas.X i),
      Function.Bijective fun r : R.obj.obj (op Z) =>
        r • M.val.map g.op (frame i) := by
    intro i Z g
    have happ : ∀ r : R.obj.obj (op Z),
        ConcreteCategory.hom ((γ i).hom.val.app (op (Over.mk g))) r =
          r • M.val.map g.op (frame i) := by
      intro r
      rw [← hγ i]
      exact TauCeti.SheafOfModules.unitHomEquiv_symm_overSectionsEquiv_symm_val_app
        (frame i) (Over.mk g) r
    have : IsIso (γ i).hom.val := by
      change IsIso ((SheafOfModules.forget _).map (γ i).hom)
      infer_instance
    have : IsIso ((PresheafOfModules.evaluation _ (op (Over.mk g))).map (γ i).hom.val) :=
      inferInstance
    have hbij : Function.Bijective
        (ConcreteCategory.hom
          ((PresheafOfModules.evaluation _ (op (Over.mk g))).map (γ i).hom.val)) :=
      (ConcreteCategory.isIso_iff_bijective _).1 ‹_›
    simp only [PresheafOfModules.evaluation_map] at hbij
    have hfun :
        (fun r : R.obj.obj (op Z) => r • M.val.map g.op (frame i)) =
          ConcreteCategory.hom ((γ i).hom.val.app (op (Over.mk g))) := by
      funext r
      exact (happ r).symm
    rwa [hfun]
  refine TauCeti.SheafOfModules.IsInvertible.of_bijective_smul V hVcover framePush ?_
  intro i W f
  -- (B) Pushed multiplication = old multiplication along F(W) ≤ atlas.X i, after φ.
  have hfun :
      (fun r : S.obj.obj (op W) =>
        r • ((SheafOfModules.pushforward φ).obj M).val.map f.op (framePush i)) =
      (fun r' : R.obj.obj (op (F.obj W)) =>
          r' • (M.val.map (F.map f ≫ homOfLE (hVle i)).op (frame i) :
            M.val.obj (op (F.obj W)))) ∘
        ConcreteCategory.hom (φ.hom.app (op W)) := by
    funext r
    -- Expand via restrictScalars.smul_def on the pushforward carrier.
    erw [ModuleCat.restrictScalars.smul_def (φ.hom.app (op W)).hom r]
    -- Goal: φ(r) • (show M from push.map f framePush) = φ(r) • M.map (F.map f ≫ le) frame.
    congr 1
    -- Underlying: push.map f (restr frame) = M.map (F.map f ≫ le) frame.
    dsimp only [framePush]
    erw [PresheafOfModules.pushforward_obj_map_apply (φ := φ.hom) M.val f.op
      (M.val.map (homOfLE (hVle i)).op (frame i))]
    -- M.map (F.map f).op (M.map le.op frame) = M.map (F.map f ≫ le).op frame
    simp only [Quiver.Hom.unop_op]
    exact (PresheafOfModules.map_comp_apply M.val (homOfLE (hVle i)).op (F.map f).op
      (frame i)).symm
  rw [hfun]
  exact (hbij_frame i (F.obj W) (F.map f ≫ homOfLE (hVle i))).comp (hφ W)

end HodgeAtoms
