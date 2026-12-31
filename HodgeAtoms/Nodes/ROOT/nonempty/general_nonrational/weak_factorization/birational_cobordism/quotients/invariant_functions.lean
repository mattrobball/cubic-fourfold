module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
The invariant-function sheaf `(π_* O_W)^G`, canonical comparison `O_Q ⟶ (π_* O_W)^G`,
equalizer inclusion, and section characterization for an invariant morphism `π : W ⟶ Q`
over an arbitrary base scheme `S` with an arbitrary monoid-object action `G` in `Over S`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- For an arbitrary base scheme `S`, a monoid object `G` in `Over S`, `S`-schemes `W` and `Q`
with an action of `G` on `W` over `S`, and an invariant `S`-morphism `pi : W ⟶ Q`, constructs
the invariant-function sheaf `(pi_* O_W)^G` as the equalizer of the action and projection
pullbacks, together with the canonical comparison `O_Q ⟶ (pi_* O_W)^G`, the equalizer
inclusion, and the section characterization. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions"]
def invariantFunctions {S : Scheme.{u}} {G : Over S} [MonObj G]
    {W Q : Scheme.{u}} (w : W ⟶ S) (q : Q ⟶ S) (act : ModObj G (Over.mk w))
    (pi : Over.mk w ⟶ Over.mk q)
    (invariant : letI := act; γ[G, Over.mk w] ≫ pi = snd G (Over.mk w) ≫ pi) :=
  letI := act
  let P := (G ⊗ Over.mk w).left
  let sigma : P ⟶ W := (γ[G, Over.mk w]).left
  let pr : P ⟶ W := (snd G (Over.mk w)).left
  let h : P ⟶ Q := pr ≫ pi.left
  let e : sigma ≫ pi.left = h := congrArg Over.Hom.left invariant
  let A := (TopCat.Sheaf.pushforward CommRingCat pi.left.base).obj W.sheaf
  let B := (TopCat.Sheaf.pushforward CommRingCat h.base).obj P.sheaf
  let E : (TopCat.Sheaf.pushforward CommRingCat (sigma ≫ pi.left).base).obj P.sheaf = B :=
    congrArg (fun f : P ⟶ Q =>
      (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf) e
  let sigmaC : W.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat sigma.base).obj P.sheaf := ⟨sigma.c⟩
  let prC : W.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat pr.base).obj P.sheaf := ⟨pr.c⟩
  let a : A ⟶ B :=
    (TopCat.Sheaf.pushforward CommRingCat pi.left.base).map
      sigmaC ≫ eqToHom E
  let b : A ⟶ B :=
    (TopCat.Sheaf.pushforward CommRingCat pi.left.base).map
      prC
  let p : Q.sheaf ⟶ A := ObjectProperty.homMk pi.left.c
  let hp : p ≫ a = p ≫ b := by
    have hc : ∀ (f g : P ⟶ Q) (he : f = g),
        (ObjectProperty.homMk f.c : Q.sheaf ⟶
          (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf) ≫
          eqToHom (congrArg (fun k : P ⟶ Q =>
            (TopCat.Sheaf.pushforward CommRingCat k.base).obj P.sheaf) he) =
        ObjectProperty.homMk g.c := by
      intro f g he
      subst g
      exact Category.comp_id _
    exact hc (sigma ≫ pi.left) h e
  let I := equalizer a b
  let c : Q.sheaf ⟶ I := equalizer.lift p hp
  let sectionCharacterization : ∀ U : Q.Opens,
      ∀ s : A.presheaf.obj (.op U),
      (∃! t : I.presheaf.obj (.op U), (equalizer.ι a b).hom.app (.op U) t = s) ↔
        a.hom.app (.op U) s = b.hom.app (.op U) s := by
    intro U s
    let ev := TopCat.Sheaf.forget CommRingCat Q.toPresheafedSpace.carrier ⋙
      (evaluation _ CommRingCat).obj (.op U) ⋙ forget CommRingCat
    let f₁ := TopCat.Sheaf.forget CommRingCat Q.toPresheafedSpace.carrier
    let f₂ := (evaluation Q.Opensᵒᵖ CommRingCat).obj (Opposite.op U)
    let f₃ := forget CommRingCat
    have h₁ : PreservesLimit (parallelPair a b) f₁ := by
      dsimp [f₁]
      infer_instance
    have h₂ : PreservesLimit (parallelPair a b ⋙ f₁) f₂ := by
      exact evaluation_preservesLimit (parallelPair a b ⋙ f₁) (Opposite.op U)
    have h₃ : PreservesLimit ((parallelPair a b ⋙ f₁) ⋙ f₂) f₃ := by
      dsimp [f₃]
      infer_instance
    let : PreservesLimit (parallelPair a b) ev := by
      change PreservesLimit (parallelPair a b) ((f₁ ⋙ f₂) ⋙ f₃)
      infer_instance
    have ht := isLimitForkMapOfIsLimit ev (equalizer.condition a b)
      (equalizerIsEqualizer a b)
    constructor
    · rintro ⟨t, rfl, _⟩
      exact congrArg (fun f => f.hom.app (.op U) t) (equalizer.condition a b)
    · intro hs
      exact Types.unique_of_type_equalizer _ _ ht s hs
  (show Σ J : TopCat.Sheaf CommRingCat Q.toPresheafedSpace.carrier,
      Σ cc : Q.sheaf ⟶ J,
        {i : J ⟶ A // cc ≫ i = p ∧
          ∀ U : Q.Opens, ∀ s : A.presheaf.obj (.op U),
            (∃! t : J.presheaf.obj (.op U), i.hom.app (.op U) t = s) ↔
              a.hom.app (.op U) s = b.hom.app (.op U) s}
    from ⟨I, c, equalizer.ι a b, equalizer.lift_ι p hp, sectionCharacterization⟩)

end HodgeAtoms
