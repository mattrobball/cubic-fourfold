module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.pushout_legs

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

theorem OneNodeCurveGlued.mono_legs {T : Scheme.{u}} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {A₁ : MarkedCurveFamily T n₁} {A₂ : MarkedCurveFamily T n₂} {A : MarkedCurveFamily T k}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) :
    Mono G.left.left.hom ∧ Mono G.right.left.hom := by
  obtain ⟨U, hU⟩ := G.etaleLocally
  have key {n : ℕ} {B : MarkedCurveFamily T n} (l : B.space ⟶ A.space)
      (localleg : ∀ i : U.I₀, ∃ (X Y : Scheme.{u})
        (d : pullback B.space.hom.hom (yoneda.map (U.f i)) ≅ yoneda.obj X)
        (c : pullback A.space.hom.hom (yoneda.map (U.f i)) ≅ yoneda.obj Y)
        (a : X ⟶ Y), Mono a ∧
        yoneda.map a ≫ c.inv ≫ pullback.fst _ _ = d.inv ≫ pullback.fst _ _ ≫ l.left.hom ∧
        yoneda.map a ≫ c.inv ≫ pullback.snd _ _ = d.inv ≫ pullback.snd _ _) :
      Mono l.left.hom := by
    constructor
    intro F f g h
    have w : l.left.hom ≫ A.space.hom.hom = B.space.hom.hom :=
      congrArg (fun m => m.hom) (Over.w l)
    have hg : g ≫ B.space.hom.hom = f ≫ B.space.hom.hom := by
      rw [← w, ← Category.assoc, ← Category.assoc, h]
    let π := f ≫ B.space.hom.hom
    obtain ⟨_, _, uniq⟩ := sheafHomGlue U.f (cover_sieve_mem_fppf U)
      (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isSheaf B.space.left.property)
      π B.space.hom.hom (fun i => pullback.fst π (yoneda.map (U.f i)) ≫ f)
      (fun i => by rw [Category.assoc]; exact pullback.condition)
      (fun _ _ _ _ _ _ _ _ => by rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc])
    refine (uniq f ⟨rfl, fun _ => rfl⟩).trans (uniq g ⟨hg, fun i => ?_⟩).symm
    obtain ⟨X, Y, d, c, a, ha, h₁, h₂⟩ := localleg i
    let r := pullback.fst π (yoneda.map (U.f i))
    let s := pullback.snd π (yoneda.map (U.f i))
    let x := pullback.lift (r ≫ g) s (show (r ≫ g) ≫ B.space.hom.hom = s ≫ yoneda.map (U.f i) by
      rw [Category.assoc, hg]; exact pullback.condition)
    let y := pullback.lift (r ≫ f) s (show (r ≫ f) ≫ B.space.hom.hom = s ≫ yoneda.map (U.f i) by
      rw [Category.assoc]; exact pullback.condition)
    have xy : x = y := by
      apply (cancel_mono d.hom).mp
      apply (cancel_mono (yoneda.map a)).mp
      apply (cancel_mono c.inv).mp
      apply pullback.hom_ext
      · simp only [Category.assoc, h₁, Iso.hom_inv_id_assoc, x, y, pullback.lift_fst_assoc, h]
      · simp only [Category.assoc, h₂, Iso.hom_inv_id_assoc, x, y, pullback.lift_snd]
    exact (pullback.lift_fst _ _ _).symm.trans
      ((congrArg (fun z => z ≫ pullback.fst _ _) xy).trans (pullback.lift_fst _ _ _))
  constructor
  · apply key (B := A₁) G.left
    intro i
    obtain ⟨P, Q, R, d, _, c, a, b, _, hp, ha, _, hs, _⟩ := hU i
    have := (isClosedImmersion_of_isPushout_legs hp).1
    exact ⟨_, _, d, c, a, inferInstance, ha, hs⟩
  · apply key (B := A₂) G.right
    intro i
    obtain ⟨P, Q, R, _, d, c, a, b, _, hp, _, hb, _, hs⟩ := hU i
    have := (isClosedImmersion_of_isPushout_legs hp).2
    exact ⟨_, _, d, c, b, inferInstance, hb, hs⟩

end HodgeAtoms
