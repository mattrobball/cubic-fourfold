module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_over_eqs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_linearization_leg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_cocycle_squares

public section

open AlgebraicGeometry CategoryTheory Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- Group the two three-arrow strings before comparing pullback squares. -/
private theorem pullbackCocycleRegroup.{v} {C : Type*} [Category.{v} C]
    {A B D E F H I J K L : C}
    {m₁ : A ⟶ B} {m₂ : B ⟶ D} {m₃ : D ⟶ E} {q : E ⟶ F}
    {a : A ⟶ H} {b₁ : H ⟶ I} {b₂ : I ⟶ J} {b₃ : J ⟶ K}
    {d : K ⟶ L} {r : L ⟶ F} :
    (m₁ ≫ m₂ ≫ m₃ ≫ q = a ≫ b₁ ≫ b₂ ≫ b₃ ≫ d ≫ r) ↔
      ((m₁ ≫ m₂ ≫ m₃) ≫ q = a ≫ (b₁ ≫ b₂ ≫ b₃) ≫ d ≫ r) := by
  simp only [Category.assoc]

/-- The three comparison squares transport a cocycle of a module map
through a diagram of schemes. -/
private theorem pullbackCocycleDiagram {X P V : Scheme}
    {aX qX : P ⟶ X} {mX bX rX : V ⟶ P}
    {E : X.Modules} {ψ : (pullback aX).obj E ⟶ (pullback qX).obj E}
    ⦃hmaX : mX ≫ aX = bX ≫ aX⦄ ⦃hbqX : bX ≫ qX = rX ≫ aX⦄ ⦃hmqX : mX ≫ qX = rX ≫ qX⦄
    (law : (pullbackComp mX aX).inv.app E ≫ (pullback mX).map ψ ≫
        (pullbackComp mX qX).hom.app E ≫ (pullbackCongr hmqX).hom.app E =
      (pullbackCongr hmaX).hom.app E ≫ (pullbackComp bX aX).inv.app E ≫
        (pullback bX).map ψ ≫ (pullbackComp bX qX).hom.app E ≫
        (pullbackCongr hbqX).hom.app E ≫ (pullbackComp rX aX).inv.app E ≫
        (pullback rX).map ψ ≫ (pullbackComp rX qX).hom.app E)
    ⦃Y Q W : Scheme⦄
    (j : Y ⟶ X) (Gj : Q ⟶ P) (Gj2 : W ⟶ V)
    (aY qY : Q ⟶ Y) (mY bY rY : W ⟶ Q)
    (hjA : aY ≫ j = Gj ≫ aX) (hjQ : Gj ≫ qX = qY ≫ j)
    (hmGj : mY ≫ Gj = Gj2 ≫ mX) (hbGj : bY ≫ Gj = Gj2 ≫ bX)
    (hrGj : rY ≫ Gj = Gj2 ≫ rX)
    (hmaY : mY ≫ aY = bY ≫ aY) (hbqY : bY ≫ qY = rY ≫ aY) (hmqY : mY ≫ qY = rY ≫ qY)
    (φ : (pullback aY).obj ((pullback j).obj E) ⟶ (pullback qY).obj ((pullback j).obj E))
    (square : ∀ (f : W ⟶ Q) (g : V ⟶ P), f ≫ Gj = Gj2 ≫ g →
      ∀ (sa : CommSq (f ≫ aY) Gj2 j (g ≫ aX)) (sq : CommSq (f ≫ qY) Gj2 j (g ≫ qX)),
        ((pullbackComp f aY).inv.app ((pullback j).obj E) ≫
          (pullback f).map φ ≫ (pullbackComp f qY).hom.app ((pullback j).obj E)) ≫
          (pullbackCompIsoOfCommSq sq).hom.app E =
        (pullbackCompIsoOfCommSq sa).hom.app E ≫ (pullback Gj2).map
          ((pullbackComp g aX).inv.app E ≫ (pullback g).map ψ ≫ (pullbackComp g qX).hom.app E))
    (N : Y.Modules) (θ : (pullback aY).obj N ⟶ (pullback qY).obj N)
    (hN : N = (pullback j).obj E) (hθ : HEq θ φ) :
    (pullbackComp mY aY).inv.app N ≫ (pullback mY).map θ ≫
      (pullbackComp mY qY).hom.app N ≫
      (pullbackCongr hmqY).hom.app N =
    (pullbackCongr hmaY).hom.app N ≫
      (pullbackComp bY aY).inv.app N ≫ (pullback bY).map θ ≫
      (pullbackComp bY qY).hom.app N ≫
      (pullbackCongr hbqY).hom.app N ≫
      (pullbackComp rY aY).inv.app N ≫ (pullback rY).map θ ≫
      (pullbackComp rY qY).hom.app N := by
  subst N
  obtain rfl := eq_of_heq hθ
  have act (f : W ⟶ Q) (g : V ⟶ P)
      (h : f ≫ Gj = Gj2 ≫ g) : CommSq (f ≫ aY) Gj2 j (g ≫ aX) :=
    ⟨by rw [Category.assoc, hjA, ← Category.assoc, h, Category.assoc]⟩
  have pr (f : W ⟶ Q) (g : V ⟶ P)
      (h : f ≫ Gj = Gj2 ≫ g) : CommSq (f ≫ qY) Gj2 j (g ≫ qX) :=
    ⟨by rw [Category.assoc, ← hjQ, ← Category.assoc, h, Category.assoc]⟩
  have hc := Iff.mp pullbackCocycleRegroup law
  have result := pullbackCocycleSquares j Gj2 E
    (mX ≫ aX) (mX ≫ qX) (bX ≫ aX) (bX ≫ qX) (rX ≫ aX) (rX ≫ qX)
    (mY ≫ aY) (mY ≫ qY) (bY ≫ aY) (bY ≫ qY) (rY ≫ aY) (rY ≫ qY)
    hmaX hbqX hmqX hmaY hbqY hmqY
    (act mY mX hmGj) (pr mY mX hmGj) (act bY bX hbGj) (pr bY bX hbGj)
    (act rY rX hrGj) (pr rY rX hrGj)
    _ _ _ _ _ _
    (square mY mX hmGj (act mY mX hmGj) (pr mY mX hmGj))
    (square bY bX hbGj (act bY bX hbGj) (pr bY bX hbGj))
    (square rY rX hrGj (act rY rX hrGj) (pr rY rX hrGj)) hc
  have ungrouped := Iff.mpr pullbackCocycleRegroup result
  exact ungrouped

theorem pullbackCocycleEq
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] [IsLocallyNoetherian X]
    {Y : Scheme} (pY : Y ⟶ S) [ModObj G (Over.mk pY)] [IsLocallyNoetherian Y]
    (E : X.Modules)
    (lin : CoherentLinearizationGeneral (G := G) p E)
    (j : Y ⟶ X) (hj : j ≫ p = pY)
    (Gj : (G ⊗ Over.mk pY).left ⟶ (G ⊗ Over.mk p).left)
    (hjA : (ModObj.smul (M := G) (X := Over.mk pY)).left ≫ j =
      Gj ≫ (ModObj.smul (M := G) (X := Over.mk p)).left)
    (hjQ : Gj ≫ (snd G (Over.mk p)).left =
      (snd G (Over.mk pY)).left ≫ j)
    (φ : (pullback ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))).obj
      ((pullback j).obj E) ⟶
      (pullback ((Over.forget S).map (snd G (Over.mk pY)))).obj
        ((pullback j).obj E))
    (hφ : φ =
      (pullbackComp (ModObj.smul (M := G) (X := Over.mk pY)).left j).hom.app E ≫
      (pullbackCongr hjA).hom.app E ≫
      (pullbackComp Gj (ModObj.smul (M := G) (X := Over.mk p)).left).inv.app E ≫
      (pullback Gj).map lin.pullbackIso.hom ≫
      (pullbackComp Gj (snd G (Over.mk p)).left).hom.app E ≫
      (pullbackCongr hjQ).hom.app E ≫
      (pullbackComp (snd G (Over.mk pY)).left j).inv.app E)
    (hjF : Gj ≫ (fst G (Over.mk p)).left =
      (fst G (Over.mk pY)).left) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY))
    let q := (Over.forget S).map (snd G (Over.mk pY))
    let m := (Over.forget S).map (μ[G] ▷ (Over.mk pY))
    let b := (Over.forget S).map
      ((α_ G G (Over.mk pY)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk pY)))
    let r := (Over.forget S).map ((α_ G G (Over.mk pY)).hom ≫ snd G (G ⊗ (Over.mk pY)))
    ∀ ⦃hma : m ≫ a = b ≫ a⦄ ⦃hbq : b ≫ q = r ≫ a⦄ ⦃hmq : m ≫ q = r ≫ q⦄
      (θ : (pullback a).obj ((pullback j).obj E) ⟶
      (pullback q).obj ((pullback j).obj E)), HEq θ φ →
    (pullbackComp m a).inv.app ((pullback j).obj E) ≫
      (pullback m).map θ ≫
      (pullbackComp m q).hom.app ((pullback j).obj E) ≫
      (pullbackCongr hmq).hom.app ((pullback j).obj E) =
    (pullbackCongr hma).hom.app ((pullback j).obj E) ≫
      (pullbackComp b a).inv.app ((pullback j).obj E) ≫
      (pullback b).map θ ≫
      (pullbackComp b q).hom.app ((pullback j).obj E) ≫
      (pullbackCongr hbq).hom.app ((pullback j).obj E) ≫
      (pullbackComp r a).inv.app ((pullback j).obj E) ≫
      (pullback r).map θ ≫
      (pullbackComp r q).hom.app ((pullback j).obj E) := by
  intro aY qY mY bY rY hmaY hbqY hmqY θ hθ
  let qX := (Over.forget S).map (snd G (Over.mk p))
  have hGj : Gj ≫ (G ⊗ Over.mk p).hom = (G ⊗ Over.mk pY).hom := by
    calc Gj ≫ (G ⊗ Over.mk p).hom
        = Gj ≫ ((snd G (Over.mk p)).left ≫ p) :=
          congrArg (Gj ≫ ·) (Over.w (snd G (Over.mk p))).symm
      _ = (Gj ≫ qX) ≫ p := (Category.assoc Gj (snd G (Over.mk p)).left p).symm
      _ = (qY ≫ j) ≫ p := congrArg (· ≫ p) hjQ
      _ = qY ≫ pY := by rw [Category.assoc]; exact congrArg (qY ≫ ·) hj
      _ = (G ⊗ Over.mk pY).hom := by
          exact Over.w (snd G (Over.mk pY))
  let GjOver : G ⊗ Over.mk pY ⟶ G ⊗ Over.mk p := Over.homMk Gj hGj
  have hjFover : GjOver ≫ fst G (Over.mk p) = fst G (Over.mk pY) := by
    apply CommaMorphism.ext
    · simp only [Over.comp_left, GjOver, Over.homMk_left]
      exact hjF
    · rfl
  have hjQover : GjOver ≫ snd G (Over.mk p) =
      snd G (Over.mk pY) ≫ (Over.homMk j hj : Over.mk pY ⟶ Over.mk p) := by
    apply CommaMorphism.ext
    · simp only [Over.comp_left, GjOver, Over.homMk_left]
      exact hjQ
    · rfl
  have hjAover : ModObj.smul (M := G) (X := Over.mk pY) ≫
        (Over.homMk j hj : Over.mk pY ⟶ Over.mk p) =
      GjOver ≫ ModObj.smul (M := G) (X := Over.mk p) := by
    apply CommaMorphism.ext
    · simp only [Over.comp_left, GjOver, Over.homMk_left]
      exact hjA
    · rfl
  let Gj2Over : (G ⊗ G) ⊗ Over.mk pY ⟶ (G ⊗ G) ⊗ Over.mk p :=
    CartesianMonoidalCategory.lift (fst (G ⊗ G) (Over.mk pY))
      (snd (G ⊗ G) (Over.mk pY) ≫ (Over.homMk j hj : Over.mk pY ⟶ Over.mk p))

  let Gj2 : ((G ⊗ G) ⊗ Over.mk pY).left ⟶ ((G ⊗ G) ⊗ Over.mk p).left :=
    Gj2Over.left
  let mX := (Over.forget S).map (μ[G] ▷ Over.mk p)
  let bX := (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)))
  let rX := (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p))
  have hmOver := pullbackMOverEq pY p j hj GjOver hjFover hjQover
  have hbOver := pullbackBOverEq pY p j hj GjOver hjFover hjQover hjAover
  have hrOver := pullbackROverEq pY p j hj GjOver hjFover hjQover
  have hmGj : mY ≫ Gj = Gj2 ≫ mX := congrArg CommaMorphism.left hmOver
  have hbGj : bY ≫ Gj = Gj2 ≫ bX := congrArg CommaMorphism.left hbOver
  have hrGj : rY ≫ Gj = Gj2 ≫ rX := congrArg CommaMorphism.left hrOver
  have square := pullbackLinearizationLeg p pY E lin j hj Gj hjA hjQ φ hφ Gj2
  -- Infer the source maps and the three congruence proofs from the original
  -- law before supplying the target. This keeps the kernel comparison small.
  have transfer := pullbackCocycleDiagram lin.cocycle
  exact transfer (Y := (Over.forget S).obj (Over.mk pY))
      (Q := (Over.forget S).obj (G ⊗ Over.mk pY))
      (W := (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pY))
      j Gj Gj2 aY qY mY bY rY hjA hjQ hmGj hbGj hrGj hmaY hbqY hmqY
      φ square ((pullback j).obj E) θ rfl hθ

end HodgeAtoms
