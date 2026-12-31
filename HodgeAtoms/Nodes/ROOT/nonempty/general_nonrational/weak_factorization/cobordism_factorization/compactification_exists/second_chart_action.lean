module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_center
import Hironaka.Scheme.BlowUp.BlowUpMapSquare
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityConstant

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- An action restricts along an open immersion whose image is stable. -/
theorem exists_modObj_of_openImmersion {S : Scheme.{u}} {G U X : Over S} [GrpObj G] [ModObj G X]
    (i : U ⟶ X) [IsOpenImmersion i.left]
    (h : Set.range ((G ◁ i) ≫ γ[G, X]).left ⊆ Set.range i.left) :
    ∃ _act : ModObj G U, IsModHom G i := by
  have hm : ∀ {T : Over S} (a b : T ⟶ U), a ≫ i = b ≫ i → a = b := by
    intro T a b hab
    apply Over.OverMorphism.ext
    rw [← cancel_mono i.left]
    exact congrArg CommaMorphism.left hab
  let σ : G ⊗ U ⟶ U := Over.homMk (IsOpenImmersion.lift i.left ((G ◁ i) ≫ γ[G, X]).left h) (by
    rw [← Over.w i, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hσ : σ ≫ i = (G ◁ i) ≫ γ[G, X] := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have h1 : η[G] ▷ X ≫ γ[G, X] = (λ_ X).hom := ModObj.one_smul X
  have h2 : μ[G] ▷ X ≫ γ[G, X] = (α_ G G X).hom ≫ (G ◁ γ[G, X]) ≫ γ[G, X] := ModObj.mul_smul X
  have hone : η[G] ▷ U ≫ σ = (λ_ U).hom := by
    apply hm
    rw [Category.assoc, hσ, ← whisker_exchange_assoc, h1, leftUnitor_naturality]
  have hmul : (μ[G] ▷ U) ≫ σ = (α_ G G U).hom ≫ (G ◁ σ) ≫ σ := by
    apply hm
    rw [Category.assoc, hσ, ← whisker_exchange_assoc, h2, Category.assoc, Category.assoc, hσ,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hσ, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_naturality_right_assoc]
  let act : ModObj G U := { smul := σ, one_smul := hone, mul_smul := hmul }
  exact ⟨act, ⟨hσ⟩⟩

/-- The complement of a fixed closed subscheme is stable. -/
theorem range_action_subset_of_compl_fixed {S : Scheme.{u}} {G U X Z : Over S} [GrpObj G]
    [ModObj G Z] (i : U ⟶ Z) (s : X ⟶ Z) (hfix : (G ◁ s) ≫ γ[G, Z] = snd G X ≫ s)
    (hi : Set.range i.left = (Set.range s.left)ᶜ) :
    Set.range ((G ◁ i) ≫ γ[G, Z]).left ⊆ Set.range i.left := by
  have h1 := range_fst_of_isPullback ((isPullback_whiskerLeft_smul_of_fixed s hfix).map
    (Over.forget S))
  have h2 : Set.range (G ◁ s).left = (γ[G, Z]).left ⁻¹' Set.range s.left := h1
  rintro _ ⟨t, rfl⟩
  rw [hi]
  intro hmem
  have h3 : (G ◁ i).left t ∈ Set.range (G ◁ s).left := by
    rw [h2]
    exact hmem
  obtain ⟨t', ht'⟩ := h3
  have h4 : (snd G Z).left ((G ◁ s).left t') = s.left ((snd G X).left t') :=
    congrArg (fun q : G ⊗ X ⟶ Z => q.left t') (whiskerLeft_snd G s)
  have h5 : (snd G Z).left ((G ◁ i).left t) = i.left ((snd G U).left t) :=
    congrArg (fun q : G ⊗ U ⟶ Z => q.left t) (whiskerLeft_snd G i)
  have h6 : i.left ((snd G U).left t) ∈ (Set.range s.left)ᶜ := hi ▸ Set.mem_range_self _
  exact h6 ⟨_, h4.symm.trans ((congrArg _ ht').trans h5)⟩

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- On the second chart of the projective line over `Y` the torus acts with weight minus one. -/
@[blueprint "second_chart_action"]
theorem exists_secondChart_action {Y P : Scheme.{0}} (y : Y ⟶ 𝐒) [Nonempty Y] (r : P ⟶ Y)
    [ModObj 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))] [ModObj 𝐆 (Over.mk (r ≫ y))]
    [IsIntegral (𝐆 ⊗ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y) : Over 𝐒).left] [IsIntegral Y]
    (hcoord : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left.appTop
          (AffineSpace.coord Y PUnit.unit) =
        (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (AffineSpace.coord Y PUnit.unit))
    (j0 j1 : Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (r ≫ y)) [IsModHom 𝐆 j0]
    [IsOpenImmersion j1.left] (hj0 : j0.left ≫ r = AffineSpace PUnit Y ↘ Y)
    (hj1 : j1.left ≫ r = AffineSpace PUnit Y ↘ Y)
    (hinv : (γ[𝐆, Over.mk (r ≫ y)]).left ≫ r = (snd 𝐆 (Over.mk (r ≫ y))).left ≫ r)
    (s0 : Over.mk y ⟶ Over.mk (r ≫ y))
    (hfix : (𝐆 ◁ s0) ≫ γ[𝐆, Over.mk (r ≫ y)] = snd 𝐆 (Over.mk y) ≫ s0)
    (hr1 : Set.range j1.left = (Set.range s0.left)ᶜ)
    (hrel : ∀ (Z : Scheme.{0}) (a b : Z ⟶ AffineSpace PUnit Y), a ≫ j0.left = b ≫ j1.left →
      a.appTop (AffineSpace.coord Y PUnit.unit) * b.appTop (AffineSpace.coord Y PUnit.unit) = 1)
    (hex : ∀ (Z : Scheme.{0}) (a : Z ⟶ AffineSpace PUnit Y),
      IsUnit (a.appTop (AffineSpace.coord Y PUnit.unit)) →
        ∃ b : Z ⟶ AffineSpace PUnit Y, b ≫ j1.left = a ≫ j0.left) :
    ∃ act : ModObj 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)),
      (letI := act; IsModHom 𝐆 j1) ∧
      (letI := act; (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫
          (AffineSpace PUnit Y ↘ Y) =
        (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (AffineSpace PUnit Y ↘ Y)) ∧
      (letI := act; (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left.appTop
          (AffineSpace.coord Y PUnit.unit) *
        (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) =
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (AffineSpace.coord Y PUnit.unit)) := by
  let AA : Over 𝐒 := Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)
  let PP : Over 𝐒 := Over.mk (r ≫ y)
  let act0 : ModObj 𝐆 AA := inferInstance
  have h0 : act0.smul ≫ j0 = (𝐆 ◁ j0) ≫ γ[𝐆, PP] := IsModHom.smul_hom
  obtain ⟨act, hact⟩ := exists_modObj_of_openImmersion (G := 𝐆) j1
    (range_action_subset_of_compl_fixed j1 s0 hfix hr1)
  have h1 : act.smul ≫ j1 = (𝐆 ◁ j1) ≫ γ[𝐆, PP] := hact.smul_hom
  have h1l : act.smul.left ≫ j1.left = (𝐆 ◁ j1).left ≫ (γ[𝐆, PP]).left :=
    congrArg CommaMorphism.left h1
  have hs1 : (𝐆 ◁ j1).left ≫ (snd 𝐆 PP).left = (snd 𝐆 AA).left ≫ j1.left :=
    congrArg CommaMorphism.left (whiskerLeft_snd 𝐆 j1)
  have hover : act.smul.left ≫ (AffineSpace PUnit Y ↘ Y) =
      (snd 𝐆 AA).left ≫ (AffineSpace PUnit Y ↘ Y) := by
    have e : act.smul.left ≫ j1.left ≫ r = (snd 𝐆 AA).left ≫ j1.left ≫ r := by
      rw [reassoc_of% h1l, hinv, reassoc_of% hs1]
    exact (congrArg (act.smul.left ≫ ·) hj1).symm.trans
      (e.trans (congrArg ((snd 𝐆 AA).left ≫ ·) hj1))
  refine ⟨act, hact, hover, ?_⟩
  let N : Scheme := (𝐆 ⊗ AA).left
  let v : Γ(N, ⊤) := (snd 𝐆 AA).left.appTop (AffineSpace.coord Y PUnit.unit)
  let T : N.Opens := N.basicOpen v
  have hcomp : ∀ {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (t : Γ(C, ⊤)),
      (f ≫ g).appTop t = f.appTop (g.appTop t) := by
    intro A B C f g t
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hv : v ≠ 0 := by
    intro hv0
    let q : Over.mk y ⟶ AA := Over.homMk (AffineSpace.homOfVector (𝟙 Y) (fun _ => 1)) (by
      change AffineSpace.homOfVector (𝟙 Y) (fun _ => 1) ≫ (AffineSpace PUnit Y ↘ Y) ≫ y = y
      rw [AffineSpace.homOfVector_over_assoc, Category.id_comp])
    let q' : Over.mk y ⟶ 𝐆 ⊗ AA := lift (toUnit _ ≫ η[𝐆]) q
    have hq : q'.left ≫ (snd 𝐆 AA).left = q.left :=
      congrArg CommaMorphism.left (lift_snd (toUnit _ ≫ η[𝐆]) q)
    have h : q'.left.appTop v = 1 := by
      change q'.left.appTop ((snd 𝐆 AA).left.appTop _) = 1
      rw [← hcomp, hq]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    rw [hv0, map_zero] at h
    have : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
    exact zero_ne_one h
  have hT : Nonempty T := by
    by_contra hne
    have : T = ⊥ := by
      rw [← TopologicalSpace.Opens.not_nonempty_iff_eq_bot]
      rintro ⟨x, hx⟩
      exact hne ⟨⟨x, hx⟩⟩
    exact hv ((basicOpen_eq_bot_iff v).mp this)
  have hinj : Function.Injective T.ι.appTop := by
    rw [Scheme.Opens.ι_appTop]
    have : Nonempty (T.ι ''ᵁ ⊤ : N.Opens) := by
      obtain ⟨x⟩ := hT
      exact ⟨⟨x.1, x, trivial, rfl⟩⟩
    exact map_injective_of_isIntegral N _
  apply hinj
  have hu : IsUnit (T.ι.appTop v) :=
    Stacks.Kummer.isUnit_ι_appTop_basicOpen N v
  obtain ⟨u, hu⟩ := hu
  let x : T.toScheme ⟶ AffineSpace PUnit Y := T.ι ≫ (snd 𝐆 AA).left
  have hxv : x.appTop (AffineSpace.coord Y PUnit.unit) = u := by rw [hu, hcomp]
  let a : T.toScheme ⟶ AffineSpace PUnit Y :=
    AffineSpace.homOfVector (x ≫ (AffineSpace PUnit Y ↘ Y)) (fun _ => (↑u⁻¹ : Γ(T.toScheme, ⊤)))
  have hav : a.appTop (AffineSpace.coord Y PUnit.unit) = (↑u⁻¹ : Γ(T.toScheme, ⊤)) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  obtain ⟨b, hb⟩ := hex _ a (by rw [hav]; exact u⁻¹.isUnit)
  have hbx : b = x := by
    have hv' := hrel _ a b hb.symm
    rw [hav] at hv'
    apply AffineSpace.hom_ext
    · calc b ≫ (AffineSpace PUnit Y ↘ Y) = b ≫ j1.left ≫ r := by rw [hj1]
        _ = a ≫ j0.left ≫ r := by rw [reassoc_of% hb]
        _ = a ≫ (AffineSpace PUnit Y ↘ Y) := by rw [hj0]
        _ = x ≫ (AffineSpace PUnit Y ↘ Y) := AffineSpace.homOfVector_over _ _
    · rintro ⟨⟩
      have : b.appTop (AffineSpace.coord Y PUnit.unit) = u := by
        have h := congrArg (fun t => (u : Γ(T.toScheme, ⊤)) * t) hv'
        simpa using h
      exact this.trans hxv.symm
  rw [hbx] at hb
  let TT : Over 𝐒 := Over.mk (T.ι ≫ (𝐆 ⊗ AA).hom)
  let tι : TT ⟶ 𝐆 ⊗ AA := Over.homMk T.ι rfl
  let aa : TT ⟶ AA := Over.homMk a (by
    change a ≫ (AffineSpace PUnit Y ↘ Y) ≫ y = T.ι ≫ (𝐆 ⊗ AA).hom
    rw [AffineSpace.homOfVector_over_assoc]
    change ((T.ι ≫ (snd 𝐆 AA).left) ≫ (AffineSpace PUnit Y ↘ Y)) ≫ y = _
    rw [Category.assoc, Category.assoc]
    exact congrArg (T.ι ≫ ·) (Over.w (snd 𝐆 AA)))
  let g : TT ⟶ 𝐆 ⊗ AA := lift (tι ≫ fst 𝐆 AA) aa
  have hg : g ≫ (𝐆 ◁ j0) = tι ≫ (𝐆 ◁ j1) := by
    ext1
    · rw [Category.assoc, Category.assoc, whiskerLeft_fst, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerLeft_snd, lift_snd_assoc]
      exact Over.OverMorphism.ext (hb.symm.trans (Category.assoc _ _ _))
  have hkey : g ≫ act0.smul ≫ j0 = tι ≫ act.smul ≫ j1 := by
    rw [h0, h1, reassoc_of% hg]
  have hprod := hrel _ (g ≫ act0.smul).left (tι ≫ act.smul).left (by
    have h := congrArg CommaMorphism.left hkey
    simpa only [Over.comp_left, Category.assoc] using h)
  have e1 : (g ≫ act0.smul).left.appTop (AffineSpace.coord Y PUnit.unit) =
      T.ι.appTop ((fst 𝐆 AA).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)) *
        (↑u⁻¹ : Γ(T.toScheme, ⊤)) := by
    rw [Over.comp_left, hcomp]
    refine (congrArg _ hcoord).trans ?_
    rw [map_mul, ← hcomp, ← hcomp, ← hav, ← hcomp]
    have e2 : g.left ≫ (fst 𝐆 AA).left = T.ι ≫ (fst 𝐆 AA).left :=
      congrArg CommaMorphism.left (lift_fst (tι ≫ fst 𝐆 AA) aa)
    have e3 : g.left ≫ (snd 𝐆 AA).left = a :=
      congrArg CommaMorphism.left (lift_snd (tι ≫ fst 𝐆 AA) aa)
    exact congrArg₂ (fun m n => m * n) (by rw [e2]) (by rw [e3])
  have e4 : (tι ≫ act.smul).left.appTop (AffineSpace.coord Y PUnit.unit) =
      T.ι.appTop (act.smul.left.appTop (AffineSpace.coord Y PUnit.unit)) := by
    rw [Over.comp_left, hcomp]
    rfl
  rw [e1, e4] at hprod
  rw [map_mul]
  change _ = T.ι.appTop v
  rw [← hu]
  have h := congrArg (fun t => (u : Γ(T.toScheme, ⊤)) * t) hprod
  simp only [mul_one] at h
  rw [← h]
  have huu : (u : Γ(T.toScheme, ⊤)) * (↑u⁻¹ : Γ(T.toScheme, ⊤)) = 1 := u.mul_inv
  linear_combination (-(T.ι.appTop (act.smul.left.appTop (AffineSpace.coord Y PUnit.unit)) *
    T.ι.appTop ((fst 𝐆 AA).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)))) * huu

end HodgeAtoms
