module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_mod

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- Base change of an fppf `G`-torsor along `T' → T` remains an fppf `G`-torsor, and the composite
map to `P` remains `G`-equivariant. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_is_fppf_g_torsor"]
theorem pullback_isFppfGTorsor {G P T T' : Over S} [GrpObj G] [ModObj G P]
    (t : T' ⟶ T) (x : QuotientStackObj G P T) :
    @IsFppfGTorsor S G T' (pullback x.π t) _ (pullbackModObj x.π t x.isTorsor.actOver)
      (pullback.snd x.π t) ∧
      (letI := pullbackModObj x.π t x.isTorsor.actOver
       IsModHom G (pullback.fst x.π t ≫ x.eps)) := by
  let E' : Over S := pullback x.π t
  let π' : E' ⟶ T' := pullback.snd x.π t
  let h₀ : γ[G, x.E] ≫ x.π = snd G x.E ≫ x.π := x.isTorsor.actOver
  let act' : ModObj G E' := pullbackModObj x.π t h₀
  have hAct : act'.smul ≫ π' = snd G E' ≫ π' := by
    change pullbackSMul x.π t h₀ ≫ pullback.snd x.π t = snd G E' ≫ pullback.snd x.π t
    exact pullback.lift_snd _ _ _
  have hForget :
      (PreservesPullback.iso (Over.forget (S)) x.π t).hom ≫
        pullback.snd x.π.left t.left = π'.left :=
    PreservesPullback.iso_hom_snd (Over.forget (S)) x.π t
  have hFlat : Flat π'.left := by
    rw [← hForget]
    infer_instance
  have hSurj : Surjective π'.left := by
    rw [← hForget]
    infer_instance
  have hLfp : LocallyOfFinitePresentation π'.left := by
    rw [← hForget]
    infer_instance
  have hIso : IsIso (fppfTorsorMap π' (by simpa [act', π', E'] using hAct)) := by
    let := act'
    let φ := fppfTorsorMap x.π h₀
    have hφ : IsIso φ := x.isTorsor.isTorsorIso
    let ρ := PreservesPullback.iso (Over.forget (S)) x.π t
    have hρfst := PreservesPullback.iso_hom_fst (Over.forget (S)) x.π t
    have hρsnd := PreservesPullback.iso_hom_snd (Over.forget (S)) x.π t
    let γ' : G ⊗ E' ⟶ E' := pullbackSMul x.π t h₀
    let α : G ⊗ E' ⟶ x.E := (G ◁ pullback.fst x.π t) ≫ γ[G, x.E]
    let β : G ⊗ E' ⟶ T' := snd G E' ≫ π'
    have hγfst : γ' ≫ pullback.fst x.π t = α := by
      simp [γ', α, pullbackSMul]
    have hγsnd : γ' ≫ π' = β := by
      dsimp [γ', β, π', E']
      exact pullback.lift_snd _ _ _
    have hγ'fst : γ'.left ≫ (pullback.fst x.π t).left = α.left := by
      simpa using congrArg (fun f : G ⊗ E' ⟶ x.E => f.left) hγfst
    have hγ'snd : γ'.left ≫ π'.left = β.left := by
      simpa using congrArg (fun f : G ⊗ E' ⟶ T' => f.left) hγsnd
    let φ' := fppfTorsorMap π' (by simpa [act', π', E'] using hAct)
    have hφ'fst : φ' ≫ pullback.fst π'.left π'.left = γ'.left := by
      dsimp only [φ', fppfTorsorMap]
      rw [pullback.lift_fst]
      unfold ModObj.smul
      dsimp only [this, act', pullbackModObj, γ']
    have hφ'snd : φ' ≫ pullback.snd π'.left π'.left = (snd G E').left := by
      simp [φ', fppfTorsorMap]
    have hφfst : φ ≫ pullback.fst x.π.left x.π.left = γ[G, x.E].left := by
      simp [φ, fppfTorsorMap]
    have hφsnd : φ ≫ pullback.snd x.π.left x.π.left = pullback.snd G.hom x.E.hom := by
      simp [φ, fppfTorsorMap]
    have hOver : (pullback.fst x.π t).left ≫ x.π.left = π'.left ≫ t.left := by
      simpa using congrArg (fun f : E' ⟶ T => f.left) (pullback.condition (f := x.π) (g := t))
    have hcomp :
        (pullback.fst π'.left π'.left ≫ (pullback.fst x.π t).left) ≫ x.π.left =
        (pullback.snd π'.left π'.left ≫ (pullback.fst x.π t).left) ≫ x.π.left := by
      calc
        (pullback.fst π'.left π'.left ≫ (pullback.fst x.π t).left) ≫ x.π.left
            = pullback.fst π'.left π'.left ≫ (π'.left ≫ t.left) := by
              simp [Category.assoc, hOver]
          _ = (pullback.snd π'.left π'.left ≫ π'.left) ≫ t.left := by
              rw [← Category.assoc, pullback.condition, Category.assoc]
          _ = (pullback.snd π'.left π'.left ≫ (pullback.fst x.π t).left) ≫ x.π.left := by
              simp [Category.assoc, hOver]
    let toEE : pullback π'.left π'.left ⟶ pullback x.π.left x.π.left :=
      pullback.lift
        (pullback.fst π'.left π'.left ≫ (pullback.fst x.π t).left)
        (pullback.snd π'.left π'.left ≫ (pullback.fst x.π t).left) hcomp
    let toGE : pullback π'.left π'.left ⟶ (G ⊗ x.E).left := toEE ≫ inv φ
    have hinvSnd : inv φ ≫ pullback.snd G.hom x.E.hom = pullback.snd x.π.left x.π.left := by
      apply (cancel_epi φ).1
      simp [hφsnd, IsIso.hom_inv_id_assoc]
    have htoGEsnd :
        toGE ≫ pullback.snd G.hom x.E.hom =
          pullback.snd π'.left π'.left ≫ (pullback.fst x.π t).left := by
      simp [toGE, hinvSnd, toEE]
    have hψeq :
        (toGE ≫ pullback.fst G.hom x.E.hom) ≫ G.hom =
          pullback.snd π'.left π'.left ≫ E'.hom := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, htoGEsnd, Category.assoc, Over.w]
    let ψ : pullback π'.left π'.left ⟶ (G ⊗ E').left :=
      pullback.lift (toGE ≫ pullback.fst G.hom x.E.hom)
        (pullback.snd π'.left π'.left) hψeq
    have hψfst : ψ ≫ pullback.fst G.hom E'.hom = toGE ≫ pullback.fst G.hom x.E.hom := by
      simp [ψ, E']
    have hψsnd : ψ ≫ pullback.snd G.hom E'.hom = pullback.snd π'.left π'.left := by
      simp [ψ, E']
    have hwisk : ψ ≫ (G ◁ pullback.fst x.π t).left = toGE := by
      apply pullback.hom_ext
      · rw [Category.assoc, Over.whiskerLeft_left_fst, hψfst]
      · dsimp only [E'] at hψsnd
        rw [Category.assoc, Over.whiskerLeft_left_snd, ← Category.assoc (ψ), hψsnd, ← htoGEsnd]
    have hγleft : γ[G, x.E].left = φ ≫ pullback.fst x.π.left x.π.left := hφfst.symm
    have hγ'snd' : γ'.left ≫ (pullback.snd x.π t).left = β.left := by
      simpa [π'] using hγ'snd
    have hρsnd' : ρ.hom ≫ pullback.snd x.π.left t.left = (pullback.snd x.π t).left := hρsnd
    have hψγ :
        ψ ≫ γ'.left = pullback.fst π'.left π'.left := by
      apply (cancel_mono ρ.hom).1
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hρfst]
        rw [show (Over.forget (S)).map (pullback.fst x.π t) =
            (pullback.fst x.π t).left from Over.forget_map]
        rw [hγ'fst]
        dsimp only [α]
        rw [Over.comp_left, ← Category.assoc, hwisk, hγleft]
        dsimp only [toGE]
        rw [Category.assoc, IsIso.inv_hom_id_assoc]
        simp only [toEE, pullback.lift_fst]
        rw [Category.assoc, hρfst]
        rw [show (Over.forget (S)).map (pullback.fst x.π t) =
            (pullback.fst x.π t).left from Over.forget_map]
      · rw [Category.assoc, Category.assoc, hρsnd]
        rw [show (Over.forget (S)).map (pullback.snd x.π t) =
            (pullback.snd x.π t).left from Over.forget_map]
        rw [hγ'snd']
        dsimp only [β]
        rw [Over.comp_left, Over.snd_left, ← Category.assoc, hψsnd, ← pullback.condition,
          Category.assoc]
        simp only [π', Over.forget_map]
        rw [← hρsnd']
    have hright : ψ ≫ φ' = 𝟙 (pullback π'.left π'.left) := by
      apply pullback.hom_ext
      · rw [Category.id_comp, Category.assoc, hφ'fst, hψγ]
      · rw [Category.id_comp, Category.assoc, hφ'snd, Over.snd_left, hψsnd]
    have hshear : φ' ≫ toEE = (G ◁ pullback.fst x.π t).left ≫ φ := by
      apply pullback.hom_ext
      · rw [Category.assoc]
        simp only [toEE, pullback.lift_fst]
        rw [← Category.assoc, hφ'fst, hγ'fst]
        dsimp only [α]
        rw [Over.comp_left, hγleft, Category.assoc]
      · rw [Category.assoc]
        simp only [toEE, pullback.lift_snd]
        rw [← Category.assoc, hφ'snd, Over.snd_left, Category.assoc, hφsnd,
          ← Over.whiskerLeft_left_snd]
    have hleft : φ' ≫ ψ = 𝟙 (G ⊗ E').left := by
      apply pullback.hom_ext
      · rw [Category.id_comp, Category.assoc, hψfst]
        dsimp only [toGE]
        rw [Category.assoc, ← Category.assoc, hshear, Category.assoc, IsIso.hom_inv_id_assoc,
          Over.whiskerLeft_left_fst]
      · rw [Category.id_comp, Category.assoc, hψsnd, hφ'snd, Over.snd_left]
    exact ⟨⟨ψ, hleft, hright⟩⟩
  let := act'
  have hEq : IsModHom G (pullback.fst x.π t ≫ x.eps) := by
    refine { smul_hom := ?_ }
    change pullbackSMul x.π t h₀ ≫ pullback.fst x.π t ≫ x.eps = _
    simp only [pullbackSMul, pullback.lift_fst_assoc, Category.assoc, IsModHom.smul_hom,
      selfLeftAction_actionHomRight, whiskerLeft_comp_assoc]
  exact ⟨⟨by simpa [act', π', E'] using hAct, hFlat, hSurj, hLfp, hIso⟩, hEq⟩

end HodgeAtoms.Stack.QuotientStack
