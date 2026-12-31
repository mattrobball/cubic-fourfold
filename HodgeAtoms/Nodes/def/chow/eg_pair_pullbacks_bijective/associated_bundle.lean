module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_good_pair
import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action.api
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_translator
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.Data.Matrix.Mul
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackFreeComp
import StacksFrontier.AlgebraicGeometry.Descent.OpenSubsetFpqc
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FpqcEffectiveUnconditional
import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeDescent.Fpqc

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj Matrix

namespace HodgeAtoms.Stack

universe u

private def assocCoordsOf {K : Type u} [Field K] {n : ℕ}
    {X : Over (Spec (CommRingCat.of K))}
    (v : X ⟶ Over.mk ((AffineSpace (ULift.{u} (Fin n)) (Spec (CommRingCat.of K))) ↘
      Spec (CommRingCat.of K))) :
    ULift.{u} (Fin n) → Γ(X.left, ⊤) :=
  fun i => v.left.appTop (AffineSpace.coord (Spec (CommRingCat.of K)) i)

private def assocOfCoords {K : Type u} [Field K] {n : ℕ}
    {X : Over (Spec (CommRingCat.of K))} (v : ULift.{u} (Fin n) → Γ(X.left, ⊤)) :
    X ⟶ Over.mk ((AffineSpace (ULift.{u} (Fin n)) (Spec (CommRingCat.of K))) ↘
      Spec (CommRingCat.of K)) :=
  Over.homMk (AffineSpace.homOfVector X.hom v) (AffineSpace.homOfVector_over _ _)

private def assocActMat {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G] {c_b : ℕ}
    (b : EdidinGrahamGoodPair G c_b)
    {X : Over (Spec (CommRingCat.of K))} (g : X ⟶ G) :
    Matrix (ULift.{u} (Fin b.dimension)) (ULift.{u} (Fin b.dimension)) Γ(X.left, ⊤) :=
  letI : ModObj G (Over.mk ((AffineSpace (ULift.{u} (Fin b.dimension))
      (Spec (CommRingCat.of K))) ↘ Spec (CommRingCat.of K))) := b.action
  fun j i => assocCoordsOf (lift g (assocOfCoords (Pi.single i 1)) ≫ γ[G, _]) j

private lemma assocActMat_props {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G] {c_b : ℕ}
    (b : EdidinGrahamGoodPair G c_b) :
    let S := Spec (CommRingCat.of K)
    let I := ULift.{u} (Fin b.dimension)
    let V_b : Over S := Over.mk ((AffineSpace I S) ↘ S)
    letI : ModObj G V_b := b.action
    (∀ {X : Over S} (g : X ⟶ G) (v : X ⟶ V_b),
      assocActMat b g *ᵥ assocCoordsOf v = assocCoordsOf (lift g v ≫ γ[G, V_b])) ∧
    (∀ {X : Over S} (u : X ⟶ 𝟙_ (Over S)),
      assocActMat b (u ≫ η[G]) = 1) ∧
    (∀ {X : Over S} (g₁ g₂ : X ⟶ G),
      assocActMat b (lift g₁ g₂ ≫ μ[G]) = assocActMat b g₁ * assocActMat b g₂) ∧
    (∀ {X' X : Over S} (u : X' ⟶ X) (g : X ⟶ G),
      (assocActMat b g).map u.left.appTop = assocActMat b (u ≫ g)) := by
  classical
  let S := Spec (CommRingCat.of K)
  let I := ULift.{u} (Fin b.dimension)
  let V_b : Over S := Over.mk ((AffineSpace I S) ↘ S)
  let _ : ModObj G V_b := b.action
  have coords_ofCoords : ∀ {X : Over S} (v : I → Γ(X.left, ⊤)),
      assocCoordsOf (assocOfCoords v) = v := by
    intro X v; funext i; exact AffineSpace.homOfVector_appTop_coord X.hom v i
  have ofCoords_coords : ∀ {X : Over S} (v : X ⟶ V_b),
      assocOfCoords (assocCoordsOf v) = v := by
    intro X v
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (AffineSpace.homOfVector_over X.hom (assocCoordsOf v)).trans v.w.symm
    · intro i; exact AffineSpace.homOfVector_appTop_coord X.hom (assocCoordsOf v) i
  have coords_comp : ∀ {X' X : Over S} (u : X' ⟶ X) (v : X ⟶ V_b),
      assocCoordsOf (u ≫ v) = u.left.appTop ∘ assocCoordsOf v := fun _ _ => rfl
  have actMat_mulVec : ∀ {X : Over S} (g : X ⟶ G) (v : X ⟶ V_b),
      assocActMat b g *ᵥ assocCoordsOf v = assocCoordsOf (lift g v ≫ γ[G, V_b]) := by
    intro X g v
    let _ : X.left.Over S := ⟨X.hom⟩
    obtain ⟨L, hL⟩ := (EdidinGrahamLinearAction.iff_exists_linearMap.mp b.linear) X g
    have hL' : ∀ w : X ⟶ V_b, L (assocCoordsOf w) = assocCoordsOf (lift g w ≫ γ[G, V_b]) :=
      fun w => hL w
    have hbasis : ∀ i : I, L (Pi.single i 1) = fun j => assocActMat b g j i := by
      intro i; rw [← coords_ofCoords (Pi.single i 1), hL']; rfl
    rw [← hL' v]
    have hdecomp : assocCoordsOf v = ∑ i : I, assocCoordsOf v i • Pi.single i (1 : Γ(X.left, ⊤)) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp, map_sum]
    funext j
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      hbasis]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨actMat_mulVec, ?_, ?_, ?_⟩
  · intro X u
    ext j i
    change assocCoordsOf (lift (u ≫ η[G]) (assocOfCoords (Pi.single i 1)) ≫ γ[G, V_b]) j = _
    have h1 : lift (u ≫ η[G]) (assocOfCoords (Pi.single i 1)) ≫ γ[G, V_b] =
        assocOfCoords (Pi.single i 1) := by
      have hfac : lift (u ≫ η[G]) (assocOfCoords (Pi.single i 1)) =
          lift u (assocOfCoords (Pi.single i 1)) ≫ (η[G] ▷ V_b) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [V_b, I, S]
      have h1s : (η[G] ▷ V_b) ≫ γ[G, V_b] = (λ_ V_b).hom := ModObj.one_smul V_b
      rw [hfac, Category.assoc, h1s]; simp
    rw [h1, coords_ofCoords]
    simp [Matrix.one_apply, Pi.single_apply]
  · intro X g₁ g₂
    ext j i
    change assocCoordsOf (lift (lift g₁ g₂ ≫ μ[G]) (assocOfCoords (Pi.single i 1)) ≫ γ[G, V_b]) j = _
    have hassoc : lift (lift g₁ g₂ ≫ μ[G]) (assocOfCoords (Pi.single i 1)) ≫ γ[G, V_b] =
        lift g₁ (lift g₂ (assocOfCoords (Pi.single i 1)) ≫ γ[G, V_b]) ≫ γ[G, V_b] := by
      have hL : lift (lift g₁ g₂ ≫ μ[G]) (assocOfCoords (Pi.single i 1)) =
          lift (lift g₁ g₂) (assocOfCoords (Pi.single i 1)) ≫ (μ[G] ▷ V_b) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [V_b, I, S]
      have hR : lift g₁ (lift g₂ (assocOfCoords (Pi.single i 1)) ≫ γ[G, V_b]) =
          lift (lift g₁ g₂) (assocOfCoords (Pi.single i 1)) ≫ (α_ G G V_b).hom ≫ (G ◁ γ[G, V_b]) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [V_b, I, S]
      have hms : (μ[G] ▷ V_b) ≫ γ[G, V_b] = (α_ G G V_b).hom ≫ (G ◁ γ[G, V_b]) ≫ γ[G, V_b] :=
        ModObj.mul_smul V_b
      rw [hL, hR, Category.assoc, Category.assoc, Category.assoc, hms]
    rw [hassoc, ← actMat_mulVec g₁, ← actMat_mulVec g₂, coords_ofCoords]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Pi.single_apply]
  · intro X' X u g
    ext j i
    simp only [assocActMat]
    have h1 : u ≫ lift g (assocOfCoords (Pi.single i 1)) =
        lift (u ≫ g) (assocOfCoords (Pi.single i 1)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [lift_snd, Category.assoc]
        apply Over.OverMorphism.ext
        have hco : assocCoordsOf (u ≫ assocOfCoords (Pi.single i (1 : Γ(X.left, ⊤)))) =
            assocCoordsOf (assocOfCoords (Pi.single i (1 : Γ(X'.left, ⊤)))) := by
          rw [coords_comp, coords_ofCoords, coords_ofCoords]
          funext k; simp [Pi.single_apply]
        have heq := congrArg assocOfCoords hco
        rw [ofCoords_coords, ofCoords_coords] at heq
        exact congrArg CommaMorphism.left heq
    have hc := congrFun (coords_comp u (lift g (assocOfCoords (Pi.single i 1)) ≫ γ[G, V_b])) j
    rw [← Category.assoc, h1] at hc
    exact hc.symm

private def torsorDelta {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G] {c_a : ℕ}
    (a : EdidinGrahamGoodPair G c_a) :
    letI := a.action
    ∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left} {f₁ f₂ : Y ⟶ a.openTorsor.E.left}
      (_hf₁ : f₁ ≫ a.openTorsor.π.left = q) (_hf₂ : f₂ ≫ a.openTorsor.π.left = q),
      Over.mk (q ≫ a.quotient.hom) ⟶ G :=
  fun {Y q f₁ f₂} hf₁ hf₂ =>
  letI := a.action
  letI : ModObj G a.openTorsor.E := a.openTorsor.act
  letI : IsFppfGTorsor a.openTorsor.π := a.openTorsor.isTorsor
  (fppfTorsorSectionTranslator a.openTorsor.π
    (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
      Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E)
    (Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) :
      Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E)
    (by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, Over.comp_left]
      exact hf₁.trans hf₂.symm)).1

private lemma torsorDelta_props {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G] {c_a : ℕ}
    (a : EdidinGrahamGoodPair G c_a) :
    letI := a.action
    letI : ModObj G a.openTorsor.E := a.openTorsor.act
    (∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left} {f₁ f₂ : Y ⟶ a.openTorsor.E.left}
      (hf₁ : f₁ ≫ a.openTorsor.π.left = q) (hf₂ : f₂ ≫ a.openTorsor.π.left = q),
      lift (torsorDelta a hf₁ hf₂)
        (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
          Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫ γ[G, a.openTorsor.E] =
      Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl)) ∧
    (∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left} {f₁ f₂ : Y ⟶ a.openTorsor.E.left}
      (hf₁ : f₁ ≫ a.openTorsor.π.left = q) (hf₂ : f₂ ≫ a.openTorsor.π.left = q)
      (g : Over.mk (q ≫ a.quotient.hom) ⟶ G),
      lift g (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
          Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫ γ[G, a.openTorsor.E] =
        Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) →
      g = torsorDelta a hf₁ hf₂) ∧
    (∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left} {f : Y ⟶ a.openTorsor.E.left}
      (hf : f ≫ a.openTorsor.π.left = q),
      torsorDelta a hf hf = toUnit _ ≫ η[G]) ∧
    (∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left} {f₁ f₂ f₃ : Y ⟶ a.openTorsor.E.left}
      (hf₁ : f₁ ≫ a.openTorsor.π.left = q) (hf₂ : f₂ ≫ a.openTorsor.π.left = q)
      (hf₃ : f₃ ≫ a.openTorsor.π.left = q),
      torsorDelta a hf₁ hf₃ = lift (torsorDelta a hf₂ hf₃) (torsorDelta a hf₁ hf₂) ≫ μ[G]) ∧
    (∀ {Y' Y : Scheme.{u}} (u : Y' ⟶ Y) (q : Y ⟶ a.quotient.left) (q' : Y' ⟶ a.quotient.left)
      (hq : u ≫ q = q') {f₁ f₂ : Y ⟶ a.openTorsor.E.left}
      (hf₁ : f₁ ≫ a.openTorsor.π.left = q) (hf₂ : f₂ ≫ a.openTorsor.π.left = q)
      {gf₁ gf₂ : Y' ⟶ a.openTorsor.E.left} (hgf₁ : u ≫ f₁ = gf₁) (hgf₂ : u ≫ f₂ = gf₂)
      (hg₁ : gf₁ ≫ a.openTorsor.π.left = q') (hg₂ : gf₂ ≫ a.openTorsor.π.left = q'),
      (Over.homMk u (by
          change u ≫ (q ≫ a.quotient.hom) = q' ≫ a.quotient.hom
          rw [← Category.assoc, hq]) :
        Over.mk (q' ≫ a.quotient.hom) ⟶ Over.mk (q ≫ a.quotient.hom)) ≫
          torsorDelta a hf₁ hf₂ =
        torsorDelta a hg₁ hg₂) := by
  let _ := a.action
  let _ : ModObj G a.openTorsor.E := a.openTorsor.act
  let _ : IsFppfGTorsor a.openTorsor.π := a.openTorsor.isTorsor
  have delta_spec : ∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left}
      {f₁ f₂ : Y ⟶ a.openTorsor.E.left}
      (hf₁ : f₁ ≫ a.openTorsor.π.left = q) (hf₂ : f₂ ≫ a.openTorsor.π.left = q),
      lift (torsorDelta a hf₁ hf₂)
        (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
          Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫ γ[G, a.openTorsor.E] =
      Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) := by
    intro Y q f₁ f₂ hf₁ hf₂
    exact (fppfTorsorSectionTranslator a.openTorsor.π
      (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
        Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E)
      (Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) :
        Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E)
      (by
        apply Over.OverMorphism.ext
        rw [Over.comp_left, Over.comp_left]
        exact hf₁.trans hf₂.symm)).2.1
  have delta_unique : ∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left}
      {f₁ f₂ : Y ⟶ a.openTorsor.E.left}
      (hf₁ : f₁ ≫ a.openTorsor.π.left = q) (hf₂ : f₂ ≫ a.openTorsor.π.left = q)
      (g : Over.mk (q ≫ a.quotient.hom) ⟶ G),
      lift g (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
          Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫ γ[G, a.openTorsor.E] =
        Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) →
      g = torsorDelta a hf₁ hf₂ := by
    intro Y q f₁ f₂ hf₁ hf₂ g hg
    exact (fppfTorsorSectionTranslator a.openTorsor.π
      (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
        Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E)
      (Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) :
        Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E)
      (by
        apply Over.OverMorphism.ext
        rw [Over.comp_left, Over.comp_left]
        exact hf₁.trans hf₂.symm)).2.2 g hg
  refine ⟨delta_spec, delta_unique, ?_, ?_, ?_⟩
  · intro Y q f hf
    symm
    apply delta_unique hf hf
    let x : Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E :=
      Over.homMk f (by rw [← a.openTorsor.π.w, ← Category.assoc, hf]; rfl)
    have hfac : lift (toUnit _ ≫ η[G]) x = lift (toUnit _) x ≫ (η[G] ▷ a.openTorsor.E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h1s : (η[G] ▷ a.openTorsor.E) ≫ γ[G, a.openTorsor.E] = (λ_ a.openTorsor.E).hom :=
      ModObj.one_smul a.openTorsor.E
    rw [hfac, Category.assoc, h1s]; simp [x]
  · intro Y q f₁ f₂ f₃ hf₁ hf₂ hf₃
    symm
    apply delta_unique hf₁ hf₃
    let x₁ : Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E :=
      Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl)
    have hL : lift (lift (torsorDelta a hf₂ hf₃) (torsorDelta a hf₁ hf₂) ≫ μ[G]) x₁ =
        lift (lift (torsorDelta a hf₂ hf₃) (torsorDelta a hf₁ hf₂)) x₁ ≫
          (μ[G] ▷ a.openTorsor.E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hR : lift (torsorDelta a hf₂ hf₃) (lift (torsorDelta a hf₁ hf₂) x₁ ≫ γ[G, a.openTorsor.E]) =
        lift (lift (torsorDelta a hf₂ hf₃) (torsorDelta a hf₁ hf₂)) x₁ ≫
          (α_ G G a.openTorsor.E).hom ≫ (G ◁ γ[G, a.openTorsor.E]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hms : (μ[G] ▷ a.openTorsor.E) ≫ γ[G, a.openTorsor.E] =
        (α_ G G a.openTorsor.E).hom ≫ (G ◁ γ[G, a.openTorsor.E]) ≫ γ[G, a.openTorsor.E] :=
      ModObj.mul_smul a.openTorsor.E
    rw [hL, Category.assoc, hms, ← Category.assoc, ← Category.assoc,
      Category.assoc _ (α_ G G a.openTorsor.E).hom, ← hR,
      delta_spec hf₁ hf₂, delta_spec hf₂ hf₃]
  · intro Y' Y u q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ hg₁ hg₂
    apply delta_unique hg₁ hg₂
    let uOver : Over.mk (q' ≫ a.quotient.hom) ⟶ Over.mk (q ≫ a.quotient.hom) :=
      Over.homMk u (by change u ≫ (q ≫ a.quotient.hom) = q' ≫ a.quotient.hom; rw [← Category.assoc, hq])
    have hfac : lift (uOver ≫ torsorDelta a hf₁ hf₂)
        (Over.homMk gf₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hg₁]; rfl) :
          Over.mk (q' ≫ a.quotient.hom) ⟶ a.openTorsor.E) =
        uOver ≫ lift (torsorDelta a hf₁ hf₂)
          (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
            Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [lift_snd, Category.assoc]
        apply Over.OverMorphism.ext; exact hgf₁.symm
    rw [hfac, Category.assoc, delta_spec hf₁ hf₂]
    apply Over.OverMorphism.ext; exact hgf₂

/-- Associated rank-`b.dimension` finite locally free sheaf on `a.quotient` obtained by fpqc
descent of the linear representation `b.action` along the fppf `G`-torsor `a.openTorsor.π`. -/
@[blueprint "eg_pair_associated_bundle"]
theorem associatedVectorBundle_exists
    {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {c_a c_b : ℕ}
    (a : EdidinGrahamGoodPair G c_a) (b : EdidinGrahamGoodPair G c_b) :
    let S := Spec (CommRingCat.of K)
    let I := ULift.{u} (Fin b.dimension)
    let V_b := Over.mk ((AffineSpace I S) ↘ S)
    letI := a.action
    letI := a.openTorsor.act
    letI := b.action
    ∃ (ℱ : FiniteLocallyFreeSheaf a.quotient.left)
      (triv : (Scheme.Modules.pullback a.openTorsor.π.left).obj ℱ.obj ≅
        (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj),
      (∀ x : a.quotient.left, ℱ.rank x = b.dimension) ∧
      (∀ (Y : Scheme.{u}) (q : Y ⟶ a.quotient.left)
        (f₁ f₂ : Y ⟶ a.openTorsor.E.left)
        (hf₁ : f₁ ≫ a.openTorsor.π.left = q) (hf₂ : f₂ ≫ a.openTorsor.π.left = q)
        (g : Over.mk (q ≫ a.quotient.hom) ⟶ G)
        (_hg : CartesianMonoidalCategory.lift g
          (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl)) ≫
            γ[G, a.openTorsor.E] =
          Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl))
        (s : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pullback q).obj ℱ.obj),
        let coords (f : Y ⟶ a.openTorsor.E.left) (hf : f ≫ a.openTorsor.π.left = q) :
            I → Γ(Y, ⊤) :=
          FiniteLocallyFreeSheaf.unitHomFreeEquiv Y I
            (s ≫ (Scheme.Modules.pullbackCongr hf).inv.app ℱ.obj ≫
              (Scheme.Modules.pullbackComp f a.openTorsor.π.left).inv.app ℱ.obj ≫
              (Scheme.Modules.pullback f).map triv.hom ≫
              (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom)
        let toVb (v : I → Γ(Y, ⊤)) : Over.mk (q ≫ a.quotient.hom) ⟶ V_b :=
          Over.homMk (AffineSpace.homOfVector (q ≫ a.quotient.hom) v)
            (AffineSpace.homOfVector_over _ _)
        coords f₂ hf₂ = fun i =>
          (CartesianMonoidalCategory.lift g (toVb (coords f₁ hf₁)) ≫ γ[G, V_b]).left.appTop
            (AffineSpace.coord S i)) := by
  classical
  let S := Spec (CommRingCat.of K)
  let I := ULift.{u} (Fin b.dimension)
  let V_b : Over S := Over.mk ((AffineSpace I S) ↘ S)
  let _ := a.action
  let _ : ModObj G a.openTorsor.E := a.openTorsor.act
  let _ : ModObj G V_b := b.action
  let _ : IsFppfGTorsor a.openTorsor.π := a.openTorsor.isTorsor
  obtain ⟨actMat_mulVec, actMat_one, actMat_mul, actMat_comp⟩ := assocActMat_props b
  obtain ⟨_, delta_unique, delta_self, delta_comp, delta_pull⟩ := torsorDelta_props a
  -- Construct the quasi-coherent descent datum on the singleton family `{a.openTorsor.π.left}`.
  let fam : PUnit.{1} → Scheme.{u} := fun _ => a.openTorsor.E.left
  let cov : ∀ i : PUnit.{1}, fam i ⟶ a.quotient.left := fun _ => a.openTorsor.π.left
  have hFreeQC : ((FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj).IsQuasicoherent :=
    inferInstance
  let isoFree {Y₁ Y₂ : Scheme.{u}} (f : Y₁ ⟶ Y₂) :
      (Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.free Y₂ I).obj ≅
        (FiniteLocallyFreeSheaf.free Y₁ I).obj :=
    SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I
  let D_raw : Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.DescentData cov :=
    { obj := fun _ => (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj
      hom := fun {Y} q {_ _} f₁ f₂ hf₁ hf₂ =>
        (isoFree f₁).hom ≫
          (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₁ hf₂))).hom ≫
          (isoFree f₂).inv
      hom_self := fun {Y} q {_} g hg => by
        dsimp only [fam, cov] at g hg
        change (isoFree g).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hg hg))).hom ≫
            (isoFree g).inv =
          𝟙 ((Scheme.Modules.pullback g).obj
            (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj)
        rw [delta_self hg, actMat_one, FiniteLocallyFreeSheaf.freeMatrixHom_one]
        change (isoFree g).hom ≫ 𝟙 _ ≫ (isoFree g).inv = 𝟙 _
        rw [Category.id_comp, Iso.hom_inv_id]
      hom_comp := fun {Y} q {_ _ _} f₁ f₂ f₃ hf₁ hf₂ hf₃ => by
        dsimp only [fam, cov] at f₁ f₂ f₃ hf₁ hf₂ hf₃
        change ((isoFree f₁).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₁ hf₂))).hom ≫
            (isoFree f₂).inv) ≫
          ((isoFree f₂).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₂ hf₃))).hom ≫
            (isoFree f₃).inv) =
          (isoFree f₁).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₁ hf₃))).hom ≫
            (isoFree f₃).inv
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (FiniteLocallyFreeSheaf.freeMatrixHom _).hom,
          show (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₁ hf₂))).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₂ hf₃))).hom =
            (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₂ hf₃) *
              assocActMat b (torsorDelta a hf₁ hf₂))).hom from
            congrArg (fun φ : FiniteLocallyFreeSheaf.free Y I ⟶ FiniteLocallyFreeSheaf.free Y I => φ.hom)
              (FiniteLocallyFreeSheaf.freeMatrixHom_mul
                (assocActMat b (torsorDelta a hf₂ hf₃))
                (assocActMat b (torsorDelta a hf₁ hf₂))).symm,
          ← actMat_mul, ← delta_comp hf₁ hf₂ hf₃]
      pullHom_hom := fun {Y' Y} g q q' hq {_ _} f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ => by
        dsimp only [fam, cov] at f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        subst hgf₁ hgf₂ hq
        change (Scheme.Modules.pullbackComp g f₁).inv.app
              (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj ≫
            (Scheme.Modules.pullback g).map
              ((isoFree f₁).hom ≫
                (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₁ hf₂))).hom ≫
                (isoFree f₂).inv) ≫
            (Scheme.Modules.pullbackComp g f₂).hom.app
              (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj =
          (isoFree (g ≫ f₁)).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a
              (show (g ≫ f₁) ≫ a.openTorsor.π.left = g ≫ q by rw [Category.assoc, hf₁])
              (show (g ≫ f₂) ≫ a.openTorsor.π.left = g ≫ q by rw [Category.assoc, hf₂])))).hom ≫
            (isoFree (g ≫ f₂)).inv
        have hcomp1 : (Scheme.Modules.pullbackComp g f₁).inv.app
            (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj ≫
            (Scheme.Modules.pullback g).map (isoFree f₁).hom ≫
            (isoFree g).hom = (isoFree (g ≫ f₁)).hom := by
          exact (((Scheme.Modules.pullbackComp g f₁).app
            (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj).inv_comp_eq).mpr
            (Stacks.SheafOfModules.pullbackComp_hom_app_free_comp_pullbackObjFreeIso_hom
              f₁.toRingCatSheafHom g.toRingCatSheafHom I).symm
        have hcomp2 : (isoFree g).inv ≫
            (Scheme.Modules.pullback g).map (isoFree f₂).inv ≫
            (Scheme.Modules.pullbackComp g f₂).hom.app
              (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj =
            (isoFree (g ≫ f₂)).inv := by
          rw [← Category.id_comp (isoFree (g ≫ f₂)).inv, Iso.eq_comp_inv]
          have h := Stacks.SheafOfModules.pullbackComp_hom_app_free_comp_pullbackObjFreeIso_hom
            f₂.toRingCatSheafHom g.toRingCatSheafHom I
          change (Scheme.Modules.pullbackComp g f₂).hom.app
              (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj ≫
            (isoFree (g ≫ f₂)).hom =
            (Scheme.Modules.pullback g).map (isoFree f₂).hom ≫ (isoFree g).hom at h
          simp only [Category.assoc]
          rw [h, ← Functor.map_comp_assoc, Iso.inv_hom_id, (Scheme.Modules.pullback g).map_id,
            Category.id_comp, Iso.inv_hom_id]
        have hmat' : (Scheme.Modules.pullback g).map
            (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₁ hf₂))).hom =
            (isoFree g).hom ≫
              (FiniteLocallyFreeSheaf.freeMatrixHom
                ((assocActMat b (torsorDelta a hf₁ hf₂)).map g.appTop)).hom ≫
              (isoFree g).inv := by
          rw [← Category.assoc, Iso.eq_comp_inv]
          exact FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom g
            (assocActMat b (torsorDelta a hf₁ hf₂))
        have hpullMat : (assocActMat b (torsorDelta a hf₁ hf₂)).map g.appTop =
            assocActMat b (torsorDelta a
              (show (g ≫ f₁) ≫ a.openTorsor.π.left = g ≫ q by rw [Category.assoc, hf₁])
              (show (g ≫ f₂) ≫ a.openTorsor.π.left = g ≫ q by rw [Category.assoc, hf₂])) := by
          let gOver : Over.mk ((g ≫ q) ≫ a.quotient.hom) ⟶ Over.mk (q ≫ a.quotient.hom) :=
            Over.homMk g rfl
          exact (actMat_comp gOver (torsorDelta a hf₁ hf₂)).trans
            (congrArg (assocActMat b) (delta_pull g q (g ≫ q) rfl hf₁ hf₂ rfl rfl
              (by rw [Category.assoc, hf₁]) (by rw [Category.assoc, hf₂])))
        simp only [Functor.map_comp, hmat', Category.assoc]
        rw [← Category.assoc ((Scheme.Modules.pullback g).map _),
          ← Category.assoc ((Scheme.Modules.pullbackComp g f₁).inv.app _),
          hcomp1, hpullMat]
        simp only [hcomp2] }
  let D : Stacks.AlgebraicGeometry.QuasicoherentDescentData cov := ⟨D_raw, fun _ => hFreeQC⟩
  -- Show `{a.openTorsor.π.left}` is an fpqc covering.
  have hQC_pi : QuasiCompact a.openTorsor.π.left := by
    have _ : IsSeparated a.quotient.hom := a.separated
    have _ : IsOpenImmersion a.openTorsor.eps.left := a.isOpen
    have _ : IsLocallyNoetherian S := inferInstance
    have _ : LocallyOfFiniteType ((AffineSpace (ULift.{u} (Fin a.dimension)) S) ↘ S) :=
      inferInstance
    have _ : IsAffineHom ((AffineSpace (ULift.{u} (Fin a.dimension)) S) ↘ S) := inferInstance
    have _ : CompactSpace (AffineSpace (ULift.{u} (Fin a.dimension)) S) :=
      QuasiCompact.compactSpace_of_compactSpace (f := (AffineSpace (ULift.{u} (Fin a.dimension)) S) ↘ S)
    have _ : IsLocallyNoetherian (AffineSpace (ULift.{u} (Fin a.dimension)) S) :=
      LocallyOfFiniteType.isLocallyNoetherian ((AffineSpace (ULift.{u} (Fin a.dimension)) S) ↘ S)
    have _ : AlgebraicGeometry.IsNoetherian (AffineSpace (ULift.{u} (Fin a.dimension)) S) := ⟨⟩
    have _ : TopologicalSpace.NoetherianSpace
        (Over.mk ((AffineSpace (ULift.{u} (Fin a.dimension)) S) ↘ S)).left :=
      @AlgebraicGeometry.IsNoetherian.noetherianSpace (AffineSpace (ULift.{u} (Fin a.dimension)) S) _
    have hNoethE : TopologicalSpace.NoetherianSpace a.openTorsor.E.left :=
      a.openTorsor.eps.left.isOpenEmbedding.isInducing.noetherianSpace
    have _ : CompactSpace a.openTorsor.E.left := hNoethE.compactSpace
    have _ : QuasiCompact a.openTorsor.E.hom := inferInstance
    have hcomp : a.openTorsor.π.left ≫ a.quotient.hom = a.openTorsor.E.hom := a.openTorsor.π.w
    have _ : QuasiCompact (a.openTorsor.π.left ≫ a.quotient.hom) := by
      rw [hcomp]; infer_instance
    exact QuasiCompact.of_comp a.openTorsor.π.left a.quotient.hom
  have _ : QuasiCompact a.openTorsor.π.left := hQC_pi
  have hfpqc : Presieve.ofArrows fam cov ∈ Scheme.fpqcPrecoverage.{u} a.quotient.left :=
    Stacks.AlgebraicGeometry.ofArrows_unit_mem_fpqcPrecoverage a.openTorsor.π.left
  -- Effectivity of fpqc descent for quasi-coherent modules.
  have heff : D.IsEffective :=
    Stacks.AlgebraicGeometry.QuasicoherentDescentData.isEffective_fpqcPrecoverage ⟨PUnit.{1}, fam, cov⟩ hfpqc D
  obtain ⟨M, φ, hφ⟩ := (Stacks.AlgebraicGeometry.QuasicoherentDescentData.isEffective_iff_exists_iso D).mp heff
  have _ : M.obj.IsQuasicoherent := M.property
  let triv : (Scheme.Modules.pullback a.openTorsor.π.left).obj M.obj ≅
      (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj := φ PUnit.unit
  -- Finite local freeness descends along the fpqc covering.
  have hflf_sf : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M.obj := by
    let 𝒰 : a.quotient.left.Cover.{0} Scheme.fpqcPrecoverage :=
      { I₀ := PUnit.{1}, X := fam, f := cov, mem₀ := hfpqc }
    refine Stacks.AlgebraicGeometry.isFiniteLocallyFree_of_pullback_fpqcCover M.obj 𝒰 fun _ => ?_
    refine Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_of_forall_exists_iso_free_over _
      fun _ => ⟨⊤, trivial, I, inferInstance, ⟨?_⟩⟩
    exact _root_.SheafOfModules.mapFreeIso
        (_root_.SheafOfModules.overFunctor a.openTorsor.E.left.ringCatSheaf ⊤) I (Iso.refl _) ≪≫
      (_root_.SheafOfModules.overFunctor a.openTorsor.E.left.ringCatSheaf ⊤).mapIso triv.symm
  have hflf : Scheme.Modules.isFiniteLocallyFree a.quotient.left M.obj :=
    ⟨inferInstance,
      (Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation
        M.obj).mp hflf_sf |>.2⟩
  let ℱ : FiniteLocallyFreeSheaf a.quotient.left := ⟨M.obj, hflf⟩
  -- Constant rank `b.dimension`.
  have hrank : ∀ x : a.quotient.left, ℱ.rank x = b.dimension := by
    intro x
    obtain ⟨y, hy⟩ := a.openTorsor.π.left.surjective x
    have h1 : ((FiniteLocallyFreeSheaf.pullback a.openTorsor.π.left).obj ℱ).rank y =
        ℱ.rank (a.openTorsor.π.left.base y) :=
      congrFun (congrArg DFunLike.coe (FiniteLocallyFreeSheaf.rank_pullback a.openTorsor.π.left ℱ)) y
    have h2 : ((FiniteLocallyFreeSheaf.pullback a.openTorsor.π.left).obj ℱ).rank y =
        (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).rank y :=
      congrFun (congrArg DFunLike.coe (FiniteLocallyFreeSheaf.rank_eq_of_iso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.openTorsor.π.left ℱ) ≪≫ triv))) y
    rw [← hy, ← h1, h2, FiniteLocallyFreeSheaf.rank_free_apply]
    simp [I]
  refine ⟨ℱ, triv, hrank, ?_⟩
  -- Verify equivariant coordinate transformation on sections.
  intro Y q f₁ f₂ hf₁ hf₂ g hg s
  have hg_eq : g = torsorDelta a hf₁ hf₂ := delta_unique hf₁ hf₂ g hg
  have htrans := @hφ Y q PUnit.unit PUnit.unit f₁ f₂ hf₁ hf₂
  let trivF : (Scheme.Modules.pullback a.openTorsor.π.left).obj ℱ.obj ≅
      (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj := triv
  let c₁ : (Scheme.Modules.pullback q).obj ℱ.obj ⟶ (FiniteLocallyFreeSheaf.free Y I).obj :=
    (Scheme.Modules.pullbackCongr hf₁).inv.app ℱ.obj ≫
    (Scheme.Modules.pullbackComp f₁ a.openTorsor.π.left).inv.app ℱ.obj ≫
    (Scheme.Modules.pullback f₁).map trivF.hom ≫
    (isoFree f₁).hom
  let c₂ : (Scheme.Modules.pullback q).obj ℱ.obj ⟶ (FiniteLocallyFreeSheaf.free Y I).obj :=
    (Scheme.Modules.pullbackCongr hf₂).inv.app ℱ.obj ≫
    (Scheme.Modules.pullbackComp f₂ a.openTorsor.π.left).inv.app ℱ.obj ≫
    (Scheme.Modules.pullback f₂).map trivF.hom ≫
    (isoFree f₂).hom
  have hcanon : ((Stacks.AlgebraicGeometry.canonicalDescentFunctor cov).obj M).obj.hom (i₁ := PUnit.unit) (i₂ := PUnit.unit) q f₁ f₂ hf₁ hf₂ =
      (Scheme.Modules.pullbackComp f₁ a.openTorsor.π.left).hom.app ℱ.obj ≫
      (Scheme.Modules.pullbackCongr hf₁).hom.app ℱ.obj ≫
      (Scheme.Modules.pullbackCongr hf₂).inv.app ℱ.obj ≫
      (Scheme.Modules.pullbackComp f₂ a.openTorsor.π.left).inv.app ℱ.obj := by
    have hmap : ∀ {f : Y ⟶ a.openTorsor.E.left} (hf : f ≫ a.openTorsor.π.left = q),
        (Cat.Hom.toNatIso (Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.mapComp'
            (a.openTorsor.π.left).op.toLoc f.op.toLoc q.op.toLoc (by rw [← hf]; rfl))).app ℱ.obj =
          (Scheme.Modules.pullbackCongr hf).symm.app ℱ.obj ≪≫
            (Scheme.Modules.pullbackComp f a.openTorsor.π.left).symm.app ℱ.obj := by
      intro f hf
      subst hf
      apply Iso.ext
      change ((Scheme.Modules.pullbackComp f a.openTorsor.π.left).symm.app ℱ.obj).hom =
        ((Scheme.Modules.pullbackCongr rfl).symm.app ℱ.obj ≪≫
          (Scheme.Modules.pullbackComp f a.openTorsor.π.left).symm.app ℱ.obj).hom
      simp [Scheme.Modules.pullbackCongr]
    change ((Cat.Hom.toNatIso (Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.mapComp'
        (a.openTorsor.π.left).op.toLoc f₁.op.toLoc q.op.toLoc (by rw [← hf₁]; rfl))).app ℱ.obj).inv ≫
      ((Cat.Hom.toNatIso (Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.mapComp'
        (a.openTorsor.π.left).op.toLoc f₂.op.toLoc q.op.toLoc (by rw [← hf₂]; rfl))).app ℱ.obj).hom = _
    rw [hmap hf₁, hmap hf₂]
    dsimp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.app_hom, Iso.app_inv]
    exact Category.assoc _ _ _
  have hc_rel : c₁ ≫ (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₁ hf₂))).hom = c₂ := by
    have hD : (isoFree f₁).hom ≫
        (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₁ hf₂))).hom =
        (Scheme.Modules.pullback f₁).map trivF.inv ≫
          ((Stacks.AlgebraicGeometry.canonicalDescentFunctor cov).obj M).obj.hom (i₁ := PUnit.unit) (i₂ := PUnit.unit) q f₁ f₂ hf₁ hf₂ ≫
          (Scheme.Modules.pullback f₂).map trivF.hom ≫
          (isoFree f₂).hom := by
      have h1 : ((isoFree f₁).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom (assocActMat b (torsorDelta a hf₁ hf₂))).hom ≫
            (isoFree f₂).inv) ≫ (isoFree f₂).hom =
          ((Scheme.Modules.pullback f₁).map trivF.inv ≫
            ((Stacks.AlgebraicGeometry.canonicalDescentFunctor cov).obj M).obj.hom (i₁ := PUnit.unit) (i₂ := PUnit.unit) q f₁ f₂ hf₁ hf₂ ≫
            (Scheme.Modules.pullback f₂).map trivF.hom) ≫ (isoFree f₂).hom :=
        congrArg (· ≫ (isoFree f₂).hom) htrans
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.assoc] at h1
      exact h1.trans (congrArg ((Scheme.Modules.pullback f₁).map trivF.inv ≫ ·) (Category.assoc _ _ _))
    dsimp only [c₁, c₂]
    rw [Category.assoc, Category.assoc, Category.assoc, hD, hcanon]
    have h1 : (Scheme.Modules.pullback f₁).map trivF.hom ≫ (Scheme.Modules.pullback f₁).map trivF.inv = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    rw [← Category.assoc ((Scheme.Modules.pullback f₁).map trivF.hom), h1, Category.id_comp]
    have hcancel : ∀ {C : Type _} [Category C] {W X Y Z₁ Z₂ U : C}
        (a : W ⟶ X) (b : X ⟶ Y) (b' : Y ⟶ X) (a' : X ⟶ W)
        (r₁ : W ⟶ Z₁) (r₂ : Z₁ ⟶ Z₂) (t : Z₂ ⟶ U),
        b ≫ b' = 𝟙 X → a ≫ a' = 𝟙 W →
        a ≫ b ≫ (b' ≫ a' ≫ r₁ ≫ r₂) ≫ t = r₁ ≫ r₂ ≫ t := by
      intro C _ W X Y Z₁ Z₂ U a b b' a' r₁ r₂ t hb ha
      simp only [Category.assoc]
      rw [← Category.assoc b, hb, Category.id_comp, ← Category.assoc a, ha, Category.id_comp]
    exact hcancel _ _ _ _ _ _ _
      ((Scheme.Modules.pullbackComp f₁ a.openTorsor.π.left).inv_hom_id_app ℱ.obj)
      ((Scheme.Modules.pullbackCongr hf₁).inv_hom_id_app ℱ.obj)
  dsimp only
  change FiniteLocallyFreeSheaf.unitHomFreeEquiv Y I (s ≫ c₂) = _
  rw [← hc_rel, ← Category.assoc, FiniteLocallyFreeSheaf.unitHomFreeEquiv_comp_freeMatrixHom,
    ← hg_eq]
  have hv := actMat_mulVec g
    (assocOfCoords (X := Over.mk (q ≫ a.quotient.hom))
      (FiniteLocallyFreeSheaf.unitHomFreeEquiv Y I (s ≫ c₁)))
  have hco : assocCoordsOf
      (assocOfCoords (X := Over.mk (q ≫ a.quotient.hom))
        (FiniteLocallyFreeSheaf.unitHomFreeEquiv Y I (s ≫ c₁))) =
      FiniteLocallyFreeSheaf.unitHomFreeEquiv Y I (s ≫ c₁) := by
    funext i; exact AffineSpace.homOfVector_appTop_coord _ _ i
  rw [hco] at hv
  exact hv

end HodgeAtoms.Stack
