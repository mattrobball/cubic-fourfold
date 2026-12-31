module
import Mathlib.AlgebraicGeometry.Sites.Fpqc
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_unique
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.product_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.frame_change_exists
import TauCeti.CategoryTheory.EffectiveEpi.Over

public section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms

variable {S : Scheme} {G U X B H : Over S} [GrpObj G] [ModObj G U] [GrpObj H] [ModObj H X]
    {π : U ⟶ B} [IsFppfGTorsor (G := G) π]
    {Y : Over B.left} {c : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {a : G ⊗ X ⟶ X}

/-- A second action commuting with the torsor group descends to its associated bundle. -/
theorem residualCoverAction
    (h : IsAlgebraicAssociatedBundle γ[G, U] a π Y c)
    (comm : ∀ {Z : Over S} (g : Z ⟶ G) (t : Z ⟶ H) (x : Z ⟶ X),
      t • (lift g x ≫ a) = lift g (t • x) ≫ a) :
    ∃ m : ModObj H ((Over.map B.hom).obj Y),
      ∀ {Z : Over S} (t : Z ⟶ H) (u : Z ⟶ U) (x : Z ⟶ X),
        lift t (lift u x ≫ c) ≫ m.smul = lift u (t • x) ≫ c := by
  obtain ⟨pb, inv⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp h
  have orb {Z : Over S} (g : Z ⟶ G) (u : Z ⟶ U) (x : Z ⟶ X) :
      lift (g • u) (lift g x ≫ a) ≫ c = lift u x ≫ c := by
    have e := congrArg (fun f => lift g (lift u x) ≫ f) inv
    simpa only [comp_lift, ← Category.assoc, lift_whiskerLeft, lift_fst, lift_snd,
      Hom.smul_def] using e
  have fib {Z : Over S} (u v : Z ⟶ U) (x y : Z ⟶ X)
      (e : lift u x ≫ c = lift v y ≫ c) :
      ∃ g : Z ⟶ G, g • u = v ∧ lift g x ≫ a = y := by
    have e' := congrArg (fun f => f ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B)) e
    simp only [Category.assoc, pb.w, lift_fst_assoc] at e'
    obtain ⟨g,hg,_⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) π u v e'
    have ee : lift (g • u) (lift g x ≫ a) = lift v y :=
      pb.hom_ext ((orb g u x).trans e) (by rw [lift_fst, lift_fst, hg])
    exact ⟨g,hg,by simpa using congrArg (fun f => f ≫ snd U X) ee⟩
  have pc := pb.map (Over.forget S)
  have flat : Flat c.left := MorphismProperty.of_isPullback (P := @Flat) pc.flip
    (IsFppfGTorsor.isFlat (G := G) (π := π))
  have sur : Surjective c.left := MorphismProperty.of_isPullback (P := @Surjective) pc.flip
    (IsFppfGTorsor.isSurjective (G := G) (π := π))
  have lfp : LocallyOfFinitePresentation c.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) pc.flip
      (IsFppfGTorsor.locallyOfFinitePresentation (G := G) (π := π))
  have wh := isPullback_whiskerLeft_snd_left H c
  have : Flat (H ◁ c).left := MorphismProperty.of_isPullback (P := @Flat) wh flat
  have : Surjective (H ◁ c).left := MorphismProperty.of_isPullback (P := @Surjective) wh sur
  have : LocallyOfFinitePresentation (H ◁ c).left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) wh lfp
  let f := lift (snd H (U ⊗ X) ≫ fst U X)
    ((fst H (U ⊗ X)) • (snd H (U ⊗ X) ≫ snd U X)) ≫ c
  have compat {Z : Over S} (p q : Z ⟶ H ⊗ (U ⊗ X)) (e : p ≫ H ◁ c = q ≫ H ◁ c) :
      p ≫ f = q ≫ f := by
    have et := congrArg (fun f => f ≫ fst H _) e
    have ex := congrArg (fun f => f ≫ snd H _) e
    simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd] at et ex
    let u := fun r : Z ⟶ H ⊗ (U ⊗ X) => r ≫ snd _ _ ≫ fst U X
    let x := fun r : Z ⟶ H ⊗ (U ⊗ X) => r ≫ snd _ _ ≫ snd U X
    obtain ⟨g,hu,hx⟩ := fib (u p) (u q) (x p) (x q) (by
      simpa only [u, x, ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc] using ex)
    simp only [f, ← Category.assoc, comp_lift, ModObj.comp_smul, et]
    change lift (u p) ((q ≫ fst _ _) • x p) ≫ c = lift (u q) ((q ≫ fst _ _) • x q) ≫ c
    rw [← hu, ← hx, comm, orb]
  have hEff : EffectiveEpi (H ◁ c) := Over.effectiveEpi_of_effectiveEpi_left _
  let s := EffectiveEpi.desc (H ◁ c) f compat
  have hs {Z : Over S} (t : Z ⟶ H) (u : Z ⟶ U) (x : Z ⟶ X) :
      lift t (lift u x ≫ c) ≫ s = lift u (t • x) ≫ c := by
    have e := congrArg (fun m => lift t (lift u x) ≫ m) (EffectiveEpi.fac (H ◁ c) f compat)
    simpa only [s, f, ← Category.assoc, lift_whiskerLeft, comp_lift, ModObj.comp_smul,
      lift_fst, lift_snd] using e
  have ep {Z : Over S} (z : Z ⟶ (Over.map B.hom).obj Y) :
      Epi (pullback.fst z c) := by
    have sq := (IsPullback.of_hasPullback z c).map (Over.forget S)
    have : Flat (pullback.fst z c).left := MorphismProperty.of_isPullback (P := @Flat) sq.flip flat
    have : Surjective (pullback.fst z c).left :=
      MorphismProperty.of_isPullback (P := @Surjective) sq.flip sur
    have : LocallyOfFinitePresentation (pullback.fst z c).left :=
      MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq.flip lfp
    have hE : EffectiveEpi (pullback.fst z c) := Over.effectiveEpi_of_effectiveEpi_left _
    infer_instance
  have hs' {Z : Over S} (t : Z ⟶ H) (p : Z ⟶ U ⊗ X) :
      lift t (p ≫ c) ≫ s = lift (p ≫ fst U X) (t • (p ≫ snd U X)) ≫ c := by
    simpa only [← comp_lift, lift_fst_snd, Category.comp_id] using hs t (p ≫ fst U X) (p ≫ snd U X)
  suffices ∃ m : ModObj H ((Over.map B.hom).obj Y), m.smul = s by
    obtain ⟨m, hm⟩ := this
    exact ⟨m, fun t u x => by rw [hm, hs]⟩
  apply modObj_of_points
  · intro Z z
    have := ep z
    apply (cancel_epi (pullback.fst z c)).mp
    rw [← Category.assoc, comp_lift, MonObj.comp_one, pullback.condition, hs', one_smul,
      ← comp_lift, lift_fst_snd, Category.comp_id]
  · intro Z t r z
    have := ep z
    apply (cancel_epi (pullback.fst z c)).mp
    rw [← Category.assoc, comp_lift, MonObj.comp_mul, pullback.condition, hs', mul_smul,
      ← Category.assoc, comp_lift, ← Category.assoc, comp_lift, pullback.condition, hs', hs]
end HodgeAtoms
