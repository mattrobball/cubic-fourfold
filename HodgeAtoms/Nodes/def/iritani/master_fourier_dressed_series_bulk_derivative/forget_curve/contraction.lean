module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.pullback_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.extra_mark_step.pullback_contraction
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.glued_good_quotient
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

variable {V S T W : Scheme.{0}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n+1)} {G : PrestableMap q n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}

/-- Cancellation on the source curve suffices to test equality after stabilization. -/
theorem mixedForgetEpi (hf : IsForgottenMarkFiberContraction F G 0 ρ hρ)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase) :
    Epi ρ := by
  have : Surjective ρ := ⟨isForgottenMarkFiberContraction_surjective hf⟩
  have h := isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hf hF hG
  apply epi_of_surjective_of_injective_app ρ
  intro U
  have := Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit ρ h U
  exact (ConcreteCategory.bijective_of_isIso (ρ.app U)).1

/-- The pullback comparison and a target translation preserve the contraction, including
the retained markings and the map to the translated target. -/
theorem mixedForgetPullContraction (hf : IsForgottenMarkFiberContraction F G 0 ρ hρ)
    (hm : ρ ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ ρ = G.curve.marking i)
    (g : T ⟶ S) {r : W ⟶ T} (h : Limits.pullback q g ⟶ W) [IsIso h]
    (hh : h ≫ r = Limits.pullback.snd q g) (k : W ≅ W) (hk : k.hom ≫ r = r) :
    let A := ((F.pullback g).postcomp h hh).postcomp k.hom hk
    let B := ((G.pullback g).postcomp h hh).postcomp k.hom hk
    let t := Limits.pullback.map F.curve.toBase g G.curve.toBase g ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp)
    ∃ ht : t ≫ B.curve.toBase = A.curve.toBase,
      t ≫ B.map = A.map ∧
      (∀ i : Fin n, A.curve.marking i.succ ≫ t = B.curve.marking i) ∧
      IsForgottenMarkFiberContraction A B 0 t ht := by
  intro A B t
  have hfst : t ≫ pullback.fst G.curve.toBase g = pullback.fst F.curve.toBase g ≫ ρ :=
    Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
  have hsnd : t ≫ pullback.snd G.curve.toBase g = pullback.snd F.curve.toBase g := by
    simp [t]
  refine ⟨hsnd, ?_, ?_, ?_⟩
  · have hmap : t ≫ (G.pullback g).map = (F.pullback g).map := by
      apply Limits.pullback.hom_ext (f := q) (g := g)
      · erw [Category.assoc, G.pullback_map_fst, F.pullback_map_fst, ← Category.assoc,
          hfst, Category.assoc, hm]
      · erw [Category.assoc, (G.pullback g).w, (F.pullback g).w]
        exact hsnd
    change t ≫ ((G.pullback g).map ≫ h) ≫ k.hom = ((F.pullback g).map ≫ h) ≫ k.hom
    erw [← Category.assoc, ← Category.assoc, hmap]
    rfl
  · intro i
    change (F.curve.pullback g).marking i.succ ≫ t = (G.curve.pullback g).marking i
    apply Limits.pullback.hom_ext (f := G.curve.toBase) (g := g)
    · erw [Category.assoc, hfst, ← Category.assoc, F.curve.pullback_marking_fst,
        G.curve.pullback_marking_fst, Category.assoc, hs]
    · erw [Category.assoc, hsnd, F.curve.pullback_marking_snd, G.curve.pullback_marking_snd]
  · have hw : (h ≫ k.hom) ≫ r = pullback.snd q g := by rw [Category.assoc, hk, hh]
    have H := isForgottenMarkFiberContraction_pullback_postcomp 0 hf g (h ≫ k.hom) hw
      (hρg := hsnd)
    exact Stack.isForgottenMarkFiberContraction_congr_map 0
      (Category.assoc (F.pullback g).map h k.hom).symm
      (Category.assoc (G.pullback g).map h k.hom).symm H

end HodgeAtoms
