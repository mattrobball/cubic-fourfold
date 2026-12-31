module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.OverPullbackLeft

/-!
# An affine scheme groupoid as a groupoid scheme over the terminal scheme

Step of `finite_inertia_slice_splitting_neighbourhood`: an affine scheme groupoid
(`AffineSchemeGroupoid U R`) is a groupoid scheme over the terminal scheme, with object
scheme `U`, arrow scheme `R`, and source, target, identity, inverse and composition the
given maps (composition precomposed with the identification of the underlying scheme of
the over-category pullback and the pullback swap).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- An affine scheme groupoid, transported to a groupoid scheme over the terminal scheme
with the same underlying source, target, identity, inverse and composition maps. -/
@[blueprint "finite_inertia_slice_splitting_neighbourhood_to_groupoid_scheme"]
theorem finiteInertia_sliceSplittingNeighbourhood_toGroupoidScheme
    (U R : Scheme.{u}) (G : AffineSchemeGroupoid U R) :
    ∃ GS : Stacks.Groupoids.GroupoidScheme (CategoryTheory.Limits.terminal Scheme.{u}),
      ∃ ho : GS.objects.left = U, ∃ ha : GS.arrows.left = R,
      ∃ hs : GS.source.left ≫ eqToHom ho = eqToHom ha ≫ G.source,
      ∃ ht : GS.target.left ≫ eqToHom ho = eqToHom ha ≫ G.target,
        (eqToHom ho ≫ G.unit = GS.identity.left ≫ eqToHom ha) ∧
        (GS.inverse.left ≫ eqToHom ha = eqToHom ha ≫ G.inverse) ∧
        (GS.comp.left ≫ eqToHom ha =
          (Stacks.AlgebraicGeometry.overPullbackLeftIso GS.source GS.target).hom ≫
            pullback.lift (pullback.snd GS.source.left GS.target.left ≫ eqToHom ha)
              (pullback.fst GS.source.left GS.target.left ≫ eqToHom ha)
              (by
                have hcond := congrArg (· ≫ eqToHom ho)
                  (pullback.condition (f := GS.source.left) (g := GS.target.left))
                simp only [Category.assoc] at hcond
                simp only [Category.assoc, ← hs, ← ht]
                exact hcond.symm) ≫ G.composition) := by
  let srcO : Over.mk (CategoryTheory.Limits.terminal.from R) ⟶
      Over.mk (CategoryTheory.Limits.terminal.from U) :=
    Over.homMk G.source (CategoryTheory.Limits.terminal.hom_ext _ _)
  let tgtO : Over.mk (CategoryTheory.Limits.terminal.from R) ⟶
      Over.mk (CategoryTheory.Limits.terminal.from U) :=
    Over.homMk G.target (CategoryTheory.Limits.terminal.hom_ext _ _)
  have hsrcO : srcO.left = G.source := rfl
  have htgtO : tgtO.left = G.target := rfl
  let swapL : pullback G.source G.target ⟶ pullback G.target G.source :=
    pullback.lift (pullback.snd G.source G.target) (pullback.fst G.source G.target)
      (pullback.condition).symm
  have hswapfst : swapL ≫ pullback.fst G.target G.source =
      pullback.snd G.source G.target := pullback.lift_fst _ _ _
  have hswapsnd : swapL ≫ pullback.snd G.target G.source =
      pullback.fst G.source G.target := pullback.lift_snd _ _ _
  have key : ∀ {T : Over (CategoryTheory.Limits.terminal Scheme.{u})}
      (a b : T ⟶ Over.mk (CategoryTheory.Limits.terminal.from R))
      (w : a ≫ srcO = b ≫ tgtO),
      (pullback.lift a b w).left ≫
          ((Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom ≫ swapL ≫ G.composition) =
        pullback.lift b.left a.left (by
          have hw := congrArg Over.Hom.left w
          simp only [Over.comp_left, hsrcO, htgtO] at hw
          exact hw.symm) ≫ G.composition := by
    intro T a b w
    have hw : b.left ≫ G.target = a.left ≫ G.source := by
      have h := congrArg Over.Hom.left w
      simp only [Over.comp_left, hsrcO, htgtO] at h
      exact h.symm
    have hfst : (pullback.lift a b w).left ≫ (pullback.fst srcO tgtO).left = a.left := by
      have h := congrArg Over.Hom.left (pullback.lift_fst a b w)
      simpa only [Over.comp_left, Over.homMk_left] using h
    have hsnd : (pullback.lift a b w).left ≫ (pullback.snd srcO tgtO).left = b.left := by
      have h := congrArg Over.Hom.left (pullback.lift_snd a b w)
      simpa only [Over.comp_left, Over.homMk_left] using h
    have hlift : (pullback.lift a b w).left ≫
        (Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom =
        pullback.lift a.left b.left hw.symm := by
      apply pullback.hom_ext
      · rw [Category.assoc, Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_fst, hfst]
        exact (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_snd, hsnd]
        exact (pullback.lift_snd _ _ _).symm
    rw [← Category.assoc, hlift, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, hswapfst, pullback.lift_snd, pullback.lift_fst]
    · rw [Category.assoc, hswapsnd, pullback.lift_fst, pullback.lift_snd]
  let GS : Stacks.Groupoids.GroupoidScheme (CategoryTheory.Limits.terminal Scheme.{u}) :=
    { objects := Over.mk (CategoryTheory.Limits.terminal.from U)
      arrows := Over.mk (CategoryTheory.Limits.terminal.from R)
      source := srcO
      target := tgtO
      comp := Over.homMk ((Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom ≫ swapL ≫
          G.composition) (CategoryTheory.Limits.terminal.hom_ext _ _)
      identity := Over.homMk G.unit (CategoryTheory.Limits.terminal.hom_ext _ _)
      inverse := Over.homMk G.inverse (CategoryTheory.Limits.terminal.hom_ext _ _)
      source_identity := Over.OverMorphism.ext G.unit_source
      target_identity := Over.OverMorphism.ext G.unit_target
      source_inverse := Over.OverMorphism.ext G.inverse_source
      target_inverse := Over.OverMorphism.ext G.inverse_target
      source_comp := Over.OverMorphism.ext (by
        have hsnd := Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_snd srcO tgtO
        simp only [Over.comp_left, Over.homMk_left, hsrcO, htgtO]
        rw [← hsnd]
        simp only [Category.assoc, G.composition_source, hsrcO, htgtO]
        congr 1
        rw [← Category.assoc, hswapfst]
        rfl)
      target_comp := Over.OverMorphism.ext (by
        have hfst := Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_fst srcO tgtO
        simp only [Over.comp_left, Over.homMk_left, hsrcO, htgtO]
        rw [← hfst]
        simp only [Category.assoc, G.composition_target, hsrcO, htgtO]
        congr 1
        rw [← Category.assoc, hswapsnd]
        rfl)
      left_identity := by
        intro T f w
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left]
        rw [key (f ≫ tgtO ≫ Over.homMk G.unit (CategoryTheory.Limits.terminal.hom_ext _ _)) f w]
        simp only [Over.comp_left, Over.homMk_left, htgtO]
        exact G.right_unit f.left
      right_identity := by
        intro T f w
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left]
        rw [key f (f ≫ srcO ≫ Over.homMk G.unit (CategoryTheory.Limits.terminal.hom_ext _ _)) w]
        simp only [Over.comp_left, Over.homMk_left, hsrcO]
        exact G.left_unit f.left
      left_inverse := by
        intro T f w
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left]
        rw [key (f ≫ Over.homMk G.inverse (CategoryTheory.Limits.terminal.hom_ext _ _)) f w]
        simp only [Over.comp_left, Over.homMk_left]
        exact G.left_inverse f.left
      right_inverse := by
        intro T f w
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left]
        rw [key f (f ≫ Over.homMk G.inverse (CategoryTheory.Limits.terminal.hom_ext _ _)) w]
        simp only [Over.comp_left, Over.homMk_left]
        exact G.right_inverse f.left
      assoc := by
        intro T f g h wfg wgh w1 w2
        have wfg' : f.left ≫ G.source = g.left ≫ G.target := by
          have hh := congrArg Over.Hom.left wfg
          simpa only [Over.comp_left, hsrcO, htgtO] using hh
        have wgh' : g.left ≫ G.source = h.left ≫ G.target := by
          have hh := congrArg Over.Hom.left wgh
          simpa only [Over.comp_left, hsrcO, htgtO] using hh
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left]
        rw [key (pullback.lift f g wfg ≫
            Over.homMk ((Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom ≫ swapL ≫
              G.composition) (CategoryTheory.Limits.terminal.hom_ext _ _)) h w1,
          key f (pullback.lift g h wgh ≫
            Over.homMk ((Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom ≫ swapL ≫
              G.composition) (CategoryTheory.Limits.terminal.hom_ext _ _)) w2]
        simp only [Over.comp_left, Over.homMk_left]
        simp only [key f g wfg, key g h wgh]
        exact (G.associativity h.left g.left f.left wgh'.symm wfg'.symm).symm }
  have hGSsrc : GS.source.left = G.source := rfl
  have hGStgt : GS.target.left = G.target := rfl
  have hGSid : GS.identity.left = G.unit := rfl
  have hGSinv : GS.inverse.left = G.inverse := rfl
  have hGScomp : GS.comp.left =
      (Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom ≫ swapL ≫ G.composition := rfl
  refine ⟨GS, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp, hGSsrc]
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp, hGStgt]
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp, hGSid]
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp, hGSinv]
  · simp only [eqToHom_refl, Category.comp_id, hGScomp]
    rfl

end HodgeAtoms.Stack
