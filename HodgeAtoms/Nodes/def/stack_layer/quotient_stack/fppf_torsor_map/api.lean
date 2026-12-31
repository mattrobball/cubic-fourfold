module

public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map
import all HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- The first component of the torsor map `fppfTorsorMap π h` is the action map. -/
theorem fppfTorsorMap_fst {S : Scheme.{u}} {G T E : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ T) (h : γ[G, E] ≫ π = snd G E ≫ π) :
    fppfTorsorMap π h ≫ pullback.fst π.left π.left = γ[G, E].left :=
  pullback.lift_fst _ _ (by rw [← Over.comp_left, ← Over.comp_left, h])

/-- The second component of the torsor map `fppfTorsorMap π h` is the second projection
`G ×_S E ⟶ E`. -/
theorem fppfTorsorMap_snd {S : Scheme.{u}} {G T E : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ T) (h : γ[G, E] ≫ π = snd G E ≫ π) :
    fppfTorsorMap π h ≫ pullback.snd π.left π.left = (snd G E).left :=
  pullback.lift_snd _ _ (by rw [← Over.comp_left, ← Over.comp_left, h])

/-- Two points of an fppf torsor over the same point of the base differ by a unique point of the
group. -/
theorem IsFppfGTorsor.existsUnique_smul_eq {S : Scheme.{u}} {G T E : Over S} [GrpObj G]
    [ModObj G E] (π : E ⟶ T) [h : IsFppfGTorsor (G := G) π] {Z : Over S} (s t : Z ⟶ E)
    (hst : s ≫ π = t ≫ π) : ∃! m : Z ⟶ G, m • s = t := by
  have : IsIso (fppfTorsorMap π h.actOver) := h.isTorsorIso
  have key : ∀ m : Z ⟶ G, (lift m s).left ≫ fppfTorsorMap π h.actOver =
      pullback.lift (m • s).left s.left (by
        rw [← Over.comp_left, ← Over.comp_left, Hom.smul_def, Category.assoc, h.actOver,
          lift_snd_assoc]) := fun m => by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, fppfTorsorMap, pullback.lift_fst, ← Over.comp_left,
        Hom.smul_def]
    · rw [Category.assoc, pullback.lift_snd, fppfTorsorMap, pullback.lift_snd, ← Over.comp_left,
        lift_snd]
  let k : Z.left ⟶ pullback π.left π.left := pullback.lift t.left s.left (by
    rw [← Over.comp_left, ← Over.comp_left, hst])
  let n₀ : Z.left ⟶ (G ⊗ E).left := k ≫ inv (fppfTorsorMap π h.actOver)
  have hn₀ : n₀ ≫ fppfTorsorMap π h.actOver = k := by simp [n₀]
  have hγ : n₀ ≫ (γ[G, E]).left = t.left := by
    have := congrArg (· ≫ pullback.fst _ _) hn₀
    simpa [fppfTorsorMap, k] using this
  have hsnd : n₀ ≫ (snd G E).left = s.left := by
    have := congrArg (· ≫ pullback.snd _ _) hn₀
    simpa [fppfTorsorMap, k] using this
  let n : Z ⟶ G ⊗ E := Over.homMk n₀ (by
    rw [← Over.w (snd G E), ← Category.assoc, hsnd, Over.w])
  have hn : lift (n ≫ fst G E) s = n := by
    ext1
    · simp
    · rw [lift_snd]
      exact (Over.OverMorphism.ext hsnd).symm
  refine ⟨n ≫ fst G E, ?_, fun m hm => ?_⟩
  · change lift (n ≫ fst G E) s ≫ γ[G, E] = t
    rw [hn]
    exact Over.OverMorphism.ext hγ
  · have h1 : (lift m s).left = n₀ := by
      rw [← cancel_mono (fppfTorsorMap π h.actOver), hn₀, key m]
      subst hm
      rfl
    have h2 : lift m s = n := Over.OverMorphism.ext h1
    rw [← h2, lift_fst]

end HodgeAtoms.Stack
