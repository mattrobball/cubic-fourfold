module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- An isomorphism of the pullbacks of two families to the overlap induces one for their fibre
powers: a common scheme which is the pullback of both fibre powers. -/
theorem exists_fibrePower_roof_of_iso {B₁ B₂ Ω : Over S} (l₁ : Ω ⟶ B₁) (l₂ : Ω ⟶ B₂) (n : ℕ)
    (Ya : Over B₁.left) (Yc : Over B₂.left)
    (ψ : pullback Ya.hom l₁.left ≅ pullback Yc.hom l₂.left)
    (hψ : ψ.hom ≫ pullback.snd _ _ = pullback.snd _ _) :
    let Pa := (Over.map B₁.hom).obj (∏ᶜ fun _ : Fin n => Ya)
    let Pc := (Over.map B₂.hom).obj (∏ᶜ fun _ : Fin n => Yc)
    ∃ (R : Over S) (p : R ⟶ Pa) (p' : R ⟶ Pc) (πW : R ⟶ Ω),
      IsPullback p πW (Over.homMk (∏ᶜ fun _ : Fin n => Ya).hom rfl : Pa ⟶ B₁) l₁ ∧
      IsPullback p' πW (Over.homMk (∏ᶜ fun _ : Fin n => Yc).hom rfl : Pc ⟶ B₂) l₂ ∧
      ∀ (k : Fin n) (h : R.left ⟶ pullback Ya.hom l₁.left),
        h ≫ pullback.fst _ _ = p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left →
        h ≫ pullback.snd _ _ = πW.left →
        h ≫ ψ.hom ≫ pullback.fst _ _ = p'.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left := by
  intro Pa Pc
  let fYa : Pa ⟶ B₁ := Over.homMk (∏ᶜ fun _ : Fin n => Ya).hom rfl
  let fYc : Pc ⟶ B₂ := Over.homMk (∏ᶜ fun _ : Fin n => Yc).hom rfl
  let R := pullback fYa l₁
  let p := pullback.fst fYa l₁
  let πW := pullback.snd fYa l₁
  have hπYa : ∀ k : Fin n, (Pi.π (fun _ : Fin n => Ya) k).left ≫ Ya.hom =
      (∏ᶜ fun _ : Fin n => Ya).hom := fun k => Over.w (Pi.π (fun _ : Fin n => Ya) k)
  have hπYc : ∀ k : Fin n, (Pi.π (fun _ : Fin n => Yc) k).left ≫ Yc.hom =
      (∏ᶜ fun _ : Fin n => Yc).hom := fun k => Over.w (Pi.π (fun _ : Fin n => Yc) k)
  have hwYa : ∀ k : Fin n,
      (p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) ≫ Ya.hom = πW.left ≫ l₁.left := by
    intro k
    rw [Category.assoc, hπYa k]
    exact congrArg Over.Hom.left (pullback.condition (f := fYa) (g := l₁))
  have hπwYa : p.left ≫ (∏ᶜ fun _ : Fin n => Ya).hom = πW.left ≫ l₁.left :=
    congrArg Over.Hom.left (pullback.condition (f := fYa) (g := l₁))
  have hψ' : ψ.inv ≫ pullback.snd Ya.hom l₁.left = pullback.snd Yc.hom l₂.left := by
    rw [← hψ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- the maps into the Y_a factors, lifted to the scheme pullback
  let v : ∀ k : Fin n, R.left ⟶ pullback Ya.hom l₁.left := fun k =>
    pullback.lift (p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) πW.left (hwYa k)
  have hvψ : ∀ k : Fin n,
      (v k ≫ ψ.hom ≫ pullback.fst Yc.hom l₂.left) ≫ Yc.hom = πW.left ≫ l₂.left := by
    intro k
    have hvdef : v k = pullback.lift (p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) πW.left
        (hwYa k) := rfl
    calc (v k ≫ ψ.hom ≫ pullback.fst Yc.hom l₂.left) ≫ Yc.hom
        = v k ≫ (ψ.hom ≫ (pullback.fst Yc.hom l₂.left ≫ Yc.hom)) := by
          rw [Category.assoc, Category.assoc]
      _ = v k ≫ (ψ.hom ≫ (pullback.snd Yc.hom l₂.left ≫ l₂.left)) := by
          rw [pullback.condition]
      _ = v k ≫ ((ψ.hom ≫ pullback.snd Yc.hom l₂.left) ≫ l₂.left) := by
          rw [(Category.assoc ψ.hom (pullback.snd Yc.hom l₂.left) l₂.left).symm]
      _ = v k ≫ (pullback.snd Ya.hom l₁.left ≫ l₂.left) := by
          rw [hψ]
      _ = (v k ≫ pullback.snd Ya.hom l₁.left) ≫ l₂.left := by
          rw [← Category.assoc]
      _ = πW.left ≫ l₂.left := by
          rw [hvdef, pullback.lift_snd]
  let Rc : Over B₂.left := Over.mk (πW.left ≫ l₂.left)
  let hu : ∀ k : Fin n, Rc ⟶ Yc := fun k => Over.homMk (v k ≫ ψ.hom ≫
    pullback.fst Yc.hom l₂.left) (hvψ k)
  let u := Pi.lift hu
  have hu_hom : u.left ≫ (∏ᶜ fun _ : Fin n => Yc).hom = Rc.hom := Over.w u
  have hRc : Rc.hom = πW.left ≫ l₂.left := rfl
  have hu_left : ∀ k : Fin n, u.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left =
      v k ≫ ψ.hom ≫ pullback.fst Yc.hom l₂.left := by
    intro k
    show (Pi.lift hu).left ≫ (Pi.π (fun _ : Fin n => Yc) k).left = _
    have h2 : (hu k).left = v k ≫ ψ.hom ≫ pullback.fst Yc.hom l₂.left := rfl
    rw [← Over.comp_left (Pi.lift hu) (Pi.π (fun _ : Fin n => Yc) k), ← h2, Pi.lift_comp_π hu k]
  have hp' : u.left ≫ Pc.hom = R.hom := by
    show u.left ≫ ((∏ᶜ fun _ : Fin n => Yc).hom ≫ B₂.hom) = R.hom
    rw [← Category.assoc, hu_hom, hRc, Category.assoc, Over.w l₂, Over.w πW]
  let p' : R ⟶ Pc := Over.homMk u.left hp'
  have hp'f : p' ≫ fYc = πW ≫ l₂ := by
    apply Over.OverMorphism.ext
    show u.left ≫ (∏ᶜ fun _ : Fin n => Yc).hom = πW.left ≫ l₂.left
    rw [hu_hom]
    exact hRc
  have h1 : IsPullback p πW fYa l₁ :=
    IsPullback.of_hasPullback fYa l₁
  refine ⟨R, p, p', πW, h1, ?_, ?_⟩
  · -- Goal 2: IsPullback p' πW fYc l₂
    show IsPullback p' πW fYc l₂
    have proj_extYa : ∀ {Z : Scheme} {g₁ g₂ : Z ⟶ (∏ᶜ fun _ : Fin n => Ya).left},
        g₁ ≫ (∏ᶜ fun _ : Fin n => Ya).hom = g₂ ≫ (∏ᶜ fun _ : Fin n => Ya).hom →
        (∀ b : Fin n, g₁ ≫ (Pi.π (fun _ : Fin n => Ya) b).left =
          g₂ ≫ (Pi.π (fun _ : Fin n => Ya) b).left) → g₁ = g₂ := by
      intro Z g₁ g₂ h0 hk
      let G1 : Over.mk (g₁ ≫ (∏ᶜ fun _ : Fin n => Ya).hom) ⟶
          ∏ᶜ fun _ : Fin n => Ya := Over.homMk g₁ rfl
      let G2 : Over.mk (g₁ ≫ (∏ᶜ fun _ : Fin n => Ya).hom) ⟶
          ∏ᶜ fun _ : Fin n => Ya := Over.homMk g₂ h0.symm
      have hGG : G1 = G2 := by
        apply Pi.hom_ext
        intro b
        apply Over.OverMorphism.ext
        show g₁ ≫ (Pi.π (fun _ : Fin n => Ya) b).left =
          g₂ ≫ (Pi.π (fun _ : Fin n => Ya) b).left
        exact hk b
      exact congrArg Over.Hom.left hGG
    have proj_extYc : ∀ {Z : Scheme} {g₁ g₂ : Z ⟶ (∏ᶜ fun _ : Fin n => Yc).left},
        g₁ ≫ (∏ᶜ fun _ : Fin n => Yc).hom = g₂ ≫ (∏ᶜ fun _ : Fin n => Yc).hom →
        (∀ b : Fin n, g₁ ≫ (Pi.π (fun _ : Fin n => Yc) b).left =
          g₂ ≫ (Pi.π (fun _ : Fin n => Yc) b).left) → g₁ = g₂ := by
      intro Z g₁ g₂ h0 hk
      let G1 : Over.mk (g₁ ≫ (∏ᶜ fun _ : Fin n => Yc).hom) ⟶
          ∏ᶜ fun _ : Fin n => Yc := Over.homMk g₁ rfl
      let G2 : Over.mk (g₁ ≫ (∏ᶜ fun _ : Fin n => Yc).hom) ⟶
          ∏ᶜ fun _ : Fin n => Yc := Over.homMk g₂ h0.symm
      have hGG : G1 = G2 := by
        apply Pi.hom_ext
        intro b
        apply Over.OverMorphism.ext
        show g₁ ≫ (Pi.π (fun _ : Fin n => Yc) b).left =
          g₂ ≫ (Pi.π (fun _ : Fin n => Yc) b).left
        exact hk b
      exact congrArg Over.Hom.left hGG
    have wz : ∀ (s : PullbackCone fYc l₂) (k : Fin n),
        (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) ≫ Yc.hom =
          s.snd.left ≫ l₂.left := by
      intro s k
      rw [Category.assoc, hπYc k]
      exact congrArg Over.Hom.left s.condition
    have hk' : ∀ (s : PullbackCone fYc l₂) (k : Fin n),
        (pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) s.snd.left
            (wz s k) ≫ ψ.inv ≫ pullback.fst Ya.hom l₁.left) ≫ Ya.hom =
          s.snd.left ≫ l₁.left := by
      intro s k
      rw [Category.assoc, Category.assoc ψ.inv _ Ya.hom, pullback.condition,
        ← Category.assoc ψ.inv _ l₁.left, hψ', ← Category.assoc, pullback.lift_snd]
    have wA' : ∀ s : PullbackCone fYc l₂,
        (Pi.lift fun k => Over.homMk (U := Over.mk (s.snd.left ≫ l₁.left)) (V := Ya)
          (pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) s.snd.left
            (wz s k) ≫ ψ.inv ≫ pullback.fst Ya.hom l₁.left)
          (hk' s k)).left ≫ Pa.hom = s.pt.hom := by
      intro s
      let TA : Over B₁.left := Over.mk (s.snd.left ≫ l₁.left)
      let hk : ∀ k : Fin n, TA ⟶ Ya := fun k => Over.homMk
        (pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) s.snd.left
          (wz s k) ≫ ψ.inv ≫ pullback.fst Ya.hom l₁.left)
        (hk' s k)
      have hw : (Pi.lift hk).left ≫ (∏ᶜ fun _ : Fin n => Ya).hom = TA.hom :=
        Over.w (Pi.lift hk)
      show (Pi.lift hk).left ≫ ((∏ᶜ fun _ : Fin n => Ya).hom ≫ B₁.hom) =
        s.pt.hom
      rw [← Category.assoc, hw]
      show (s.snd.left ≫ l₁.left) ≫ B₁.hom = s.pt.hom
      rw [Category.assoc, Over.w l₁]
      exact Over.w s.snd
    let hAfun : ∀ s : PullbackCone fYc l₂, s.pt ⟶ Pa := fun s =>
      Over.homMk (Pi.lift fun k => Over.homMk (U := Over.mk (s.snd.left ≫ l₁.left))
        (V := Ya)
        (pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) s.snd.left
          (wz s k) ≫ ψ.inv ≫ pullback.fst Ya.hom l₁.left)
        (hk' s k)).left (wA' s)
    have wA : ∀ s : PullbackCone fYc l₂, hAfun s ≫ fYa = s.snd ≫ l₁ := by
      intro s
      apply Over.OverMorphism.ext
      show (Pi.lift fun k => Over.homMk (U := Over.mk (s.snd.left ≫ l₁.left)) (V := Ya)
          (pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) s.snd.left
            (wz s k) ≫ ψ.inv ≫ pullback.fst Ya.hom l₁.left)
          (hk' s k)).left ≫ (∏ᶜ fun _ : Fin n => Ya).hom = s.snd.left ≫ l₁.left
      exact Over.w (Pi.lift _)
    have hcomp : ∀ (s : PullbackCone fYc l₂) (k : Fin n),
        (hAfun s).left ≫ (Pi.π (fun _ : Fin n => Ya) k).left =
          pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) s.snd.left
            (wz s k) ≫ ψ.inv ≫ pullback.fst Ya.hom l₁.left := by
      intro s k
      exact congrArg Over.Hom.left (Pi.lift_comp_π _ k)
    let liftS : ∀ s : PullbackCone fYc l₂, s.pt ⟶ R :=
      fun s => h1.lift (hAfun s) s.snd (wA s)
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hp'f liftS ?fac_left ?fac_right ?uniq)
    · intro s
      have hm2lift : (h1.lift (hAfun s) s.snd (wA s)).left ≫ πW.left = s.snd.left :=
        congrArg Over.Hom.left (h1.lift_snd (hAfun s) s.snd (wA s))
      have hliftfst : (h1.lift (hAfun s) s.snd (wA s)).left ≫ p.left = (hAfun s).left :=
        congrArg Over.Hom.left (h1.lift_fst (hAfun s) s.snd (wA s))
      have hfstlift : ∀ k : Fin n, (h1.lift (hAfun s) s.snd (wA s)).left ≫
          p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left =
          (hAfun s).left ≫ (Pi.π (fun _ : Fin n => Ya) k).left := by
        intro k
        rw [← Category.assoc, hliftfst]
      have hnat' : ∀ k : Fin n, (h1.lift (hAfun s) s.snd (wA s)).left ≫ v k =
          pullback.lift (pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left)
              s.snd.left (wz s k) ≫ ψ.inv ≫ pullback.fst Ya.hom l₁.left) s.snd.left
            (hk' s k) := by
        intro k
        have hvdef : v k = pullback.lift
            (p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) πW.left (hwYa k) := rfl
        rw [hvdef]
        apply pullback.hom_ext
        · rw [Category.assoc _ _ _]
          simp only [pullback.lift_fst]
          rw [hfstlift k, hcomp s k]
        · rw [Category.assoc _ _ _]
          simp only [pullback.lift_snd]
          rw [hm2lift]
      have keyl' : ∀ k : Fin n,
          pullback.lift (pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left)
              s.snd.left (wz s k) ≫ ψ.inv ≫ pullback.fst Ya.hom l₁.left) s.snd.left
            (hk' s k)
          = pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) s.snd.left
              (wz s k) ≫ ψ.inv := by
        intro k
        apply pullback.hom_ext
        · simp only [pullback.lift_fst]
          rw [Category.assoc]
        · simp only [pullback.lift_snd]
          rw [Category.assoc, hψ', pullback.lift_snd]
      apply Over.OverMorphism.ext
      apply proj_extYc
      · have hAg : (liftS s ≫ p').left = (h1.lift (hAfun s) s.snd (wA s)).left ≫ u.left :=
          rfl
        rw [hAg, Category.assoc _ u.left (∏ᶜ fun _ : Fin n => Yc).hom, hu_hom, hRc,
          ← Category.assoc _ πW.left l₂.left, hm2lift]
        exact (congrArg Over.Hom.left s.condition).symm
      · intro k
        have hAg : (liftS s ≫ p').left = (h1.lift (hAfun s) s.snd (wA s)).left ≫ u.left :=
          rfl
        rw [hAg]
        calc ((h1.lift (hAfun s) s.snd (wA s)).left ≫ u.left) ≫
                (Pi.π (fun _ : Fin n => Yc) k).left
            = (h1.lift (hAfun s) s.snd (wA s)).left ≫
                (u.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) := by
              rw [Category.assoc]
          _ = (h1.lift (hAfun s) s.snd (wA s)).left ≫
                (v k ≫ ψ.hom ≫ pullback.fst Yc.hom l₂.left) := by
              rw [hu_left k]
          _ = pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left)
                s.snd.left (wz s k) ≫ pullback.fst Yc.hom l₂.left := by
              rw [← Category.assoc _ (v k) _,
                ← Category.assoc _ ψ.hom _, hnat' k, keyl' k,
                Category.assoc _ ψ.inv ψ.hom, Iso.inv_hom_id, Category.comp_id]
          _ = s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left :=
              pullback.lift_fst _ _ _
    · intro s
      exact h1.lift_snd (hAfun s) s.snd (wA s)
    · intro s m h₁ h₂
      have hm2l : m.left ≫ πW.left = s.snd.left := congrArg Over.Hom.left h₂
      have hml' : m.left ≫ u.left = s.fst.left := congrArg Over.Hom.left h₁
      have natw : ∀ k : Fin n,
          (m.left ≫ p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) ≫ Ya.hom =
            s.snd.left ≫ l₁.left := by
        intro k
        rw [Category.assoc m.left _ Ya.hom, hwYa k,
          ← Category.assoc m.left πW.left l₁.left, hm2l]
      have nnat : ∀ k : Fin n, m.left ≫ v k =
          pullback.lift (m.left ≫ p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left)
            s.snd.left (natw k) := by
        intro k
        have hvdef : v k = pullback.lift
            (p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) πW.left (hwYa k) := rfl
        rw [hvdef]
        apply pullback.hom_ext
        · rw [Category.assoc m.left _ _]
          simp only [pullback.lift_fst]
        · rw [Category.assoc m.left _ _]
          simp only [pullback.lift_snd]
          rw [hm2l]
      have hfst' : ∀ k : Fin n,
          (m.left ≫ v k) ≫ pullback.fst Ya.hom l₁.left =
            m.left ≫ p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left := by
        intro k
        rw [nnat k, pullback.lift_fst]
      have hsplit : ∀ k : Fin n, (m.left ≫ v k) ≫ ψ.hom =
          pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) s.snd.left
            (wz s k) := by
        intro k
        have hvdef : v k = pullback.lift
            (p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) πW.left (hwYa k) := rfl
        have e : ((m.left ≫ v k) ≫ ψ.hom) ≫ pullback.fst Yc.hom l₂.left =
            s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left := by
          calc ((m.left ≫ v k) ≫ ψ.hom) ≫ pullback.fst Yc.hom l₂.left
              = m.left ≫ (v k ≫ (ψ.hom ≫ pullback.fst Yc.hom l₂.left)) := by
                rw [Category.assoc, Category.assoc]
            _ = m.left ≫ (u.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) := by
                rw [← hu_left k]
            _ = s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left := by
                rw [← Category.assoc m.left u.left
                  ((Pi.π (fun _ : Fin n => Yc) k).left), hml']
        have e2 : ((m.left ≫ v k) ≫ ψ.hom) ≫ pullback.snd Yc.hom l₂.left =
            s.snd.left := by
          calc ((m.left ≫ v k) ≫ ψ.hom) ≫ pullback.snd Yc.hom l₂.left
              = m.left ≫ (v k ≫ (ψ.hom ≫ pullback.snd Yc.hom l₂.left)) := by
                rw [Category.assoc, Category.assoc]
            _ = m.left ≫ (v k ≫ pullback.snd Ya.hom l₁.left) := by
                rw [hψ]
            _ = s.snd.left := by
                rw [hvdef, pullback.lift_snd, hm2l]
        apply pullback.hom_ext
        · exact e.trans (pullback.lift_fst _ _ _).symm
        · exact e2.trans (pullback.lift_snd _ _ _).symm
      have hn' : ∀ k : Fin n, m.left ≫ v k =
          pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) s.snd.left
            (wz s k) ≫ ψ.inv := by
        intro k
        calc m.left ≫ v k = (m.left ≫ v k) ≫ 𝟙 _ := (Category.comp_id _).symm
          _ = (m.left ≫ v k) ≫ ψ.hom ≫ ψ.inv := by rw [Iso.hom_inv_id]
          _ = pullback.lift (s.fst.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left)
                s.snd.left (wz s k) ≫ ψ.inv := by
              rw [← Category.assoc _ ψ.hom ψ.inv, hsplit k]
      have hmp : m ≫ p = hAfun s := by
        apply Over.OverMorphism.ext
        apply proj_extYa
        · show m.left ≫ p.left ≫ (∏ᶜ fun _ : Fin n => Ya).hom =
              (hAfun s).left ≫ (∏ᶜ fun _ : Fin n => Ya).hom
          rw [hπwYa, ← Category.assoc m.left πW.left l₁.left, hm2l]
          exact (congrArg Over.Hom.left (wA s)).symm
        · intro k
          show m.left ≫ p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left =
            (hAfun s).left ≫ (Pi.π (fun _ : Fin n => Ya) k).left
          rw [← hfst' k, hn' k,
            Category.assoc _ ψ.inv (pullback.fst Ya.hom l₁.left), ← hcomp s k]
      exact h1.hom_ext (hmp.trans (h1.lift_fst (hAfun s) s.snd (wA s)).symm)
        (h₂.trans (h1.lift_snd (hAfun s) s.snd (wA s)).symm)
  · intro k h h1 h2
    have hh : h = v k := by
      have hvdef : v k = pullback.lift (p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) πW.left
          (hwYa k) := rfl
      rw [hvdef]
      apply pullback.hom_ext
      · rw [pullback.lift_fst, h1]
      · rw [pullback.lift_snd, h2]
    rw [hh]
    show v k ≫ ψ.hom ≫ pullback.fst Yc.hom l₂.left =
      u.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left
    exact (hu_left k).symm

/-- An isomorphism of the pullbacks of two families to the overlap induces one for their fibre
powers: a common scheme which is the pullback of both fibre powers. -/
theorem exists_fibrePower_roof {r : ℕ} {v d : ℤ} (a c : EdidinGrahamStablePair (K := ℂ) r v d)
    (O : StablePairOverlap a c) (n : ℕ)
    (Ya : Over a.pair.quotient.left) (Yc : Over c.pair.quotient.left)
    (ψ : pullback Ya.hom O.fst.left ≅ pullback Yc.hom O.snd.left)
    (hψ : ψ.hom ≫ pullback.snd _ _ = pullback.snd _ _) :
    let Pa := (Over.map a.pair.quotient.hom).obj (∏ᶜ fun _ : Fin n => Ya)
    let Pc := (Over.map c.pair.quotient.hom).obj (∏ᶜ fun _ : Fin n => Yc)
    ∃ (R : Over S) (p : R ⟶ Pa) (p' : R ⟶ Pc) (πW : R ⟶ O.W),
      IsPullback p πW (Over.homMk (∏ᶜ fun _ : Fin n => Ya).hom rfl : Pa ⟶ a.pair.quotient) O.fst ∧
      IsPullback p' πW (Over.homMk (∏ᶜ fun _ : Fin n => Yc).hom rfl : Pc ⟶ c.pair.quotient) O.snd ∧
      ∀ (k : Fin n) (h : R.left ⟶ pullback Ya.hom O.fst.left),
        h ≫ pullback.fst _ _ = p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left →
        h ≫ pullback.snd _ _ = πW.left →
        h ≫ ψ.hom ≫ pullback.fst _ _ = p'.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left := by
  exact exists_fibrePower_roof_of_iso O.fst O.snd n Ya Yc ψ hψ

end HodgeAtoms.Stack

