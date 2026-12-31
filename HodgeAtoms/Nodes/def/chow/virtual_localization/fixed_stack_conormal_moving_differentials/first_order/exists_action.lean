module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.product_kernel
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.Basic

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The unit section of `G ×_S V`. -/
local notation "unitSec(" G "," V ")" => (λ_ V).inv ≫ η[Grp.X G] ▷ V
/-- The global functions vanishing on a closed subscheme of an affine scheme. -/
local notation "van(" j ")" =>
  (Scheme.Hom.ker j).ideal ⟨⊤, isAffineOpen_top _⟩
/-- Let `U` be a closed subscheme of an affine scheme `W`, and let `V` be étale over `G ×_S W` with a
second map to `W`, units, a composition, and a section over `G ×_S U` which lies over the projection
to `U`. Then the first-order neighbourhood of `U` in `W` has an action of `G` which fixes `U` and lifts
to `V`. -/
theorem exists_firstOrder_action {R : Type u} [CommRing R]
    (G : Grp (Over (Spec (CommRingCat.of R)))) [IsAffine G.X.left]
    {U W V : Over (Spec (CommRingCat.of R))} [IsAffine W.left] [IsAffine V.left]
    (incl : U ⟶ W) [IsClosedImmersion incl.left] (m : V ⟶ G.X ⊗ W) [Etale m.left] (n : V ⟶ W)
    (s₀ : G.X ⊗ U ⟶ V) (hs₁ : s₀ ≫ m = G.X ◁ incl) (hs₂ : s₀ ≫ n = snd _ _ ≫ incl)
    (u : W ⟶ V) (hu₁ : u ≫ m = unitSec(G, W)) (hu₂ : u ≫ n = 𝟙 W)
    (hu₃ : incl ≫ u = unitSec(G, U) ≫ s₀)
    (comp : ∀ (T : Over (Spec (CommRingCat.of R))) (v v' : T ⟶ V),
      v ≫ n = v' ≫ m ≫ snd _ _ → (T ⟶ V))
    (hc₁ : ∀ T v v' h, comp T v v' h ≫ m =
      lift ((v' ≫ m ≫ fst _ _) * (v ≫ m ≫ fst _ _)) (v ≫ m ≫ snd _ _))
    (hc₂ : ∀ T v v' h, comp T v v' h ≫ n = v' ≫ n)
    (hc₃ : ∀ (T T' : Over (Spec (CommRingCat.of R))) (f : T' ⟶ T) (v v' : T ⟶ V) (h h'),
      f ≫ comp T v v' h = comp T' (f ≫ v) (f ≫ v') h')
    (hc₄ : ∀ (T : Over (Spec (CommRingCat.of R))) (g g' : T ⟶ G.X) (x : T ⟶ U) (h),
      comp T (lift g x ≫ s₀) (lift g' x ≫ s₀) h = lift (g' * g) x ≫ s₀) :
    ∃ (W₁ : Over (Spec (CommRingCat.of R))) (κ : W₁ ⟶ W) (_ : ModObj G.X W₁) (j : U ⟶ W₁)
      (s : G.X ⊗ W₁ ⟶ V),
      IsClosedImmersion κ.left ∧ van(κ.left) = van(incl.left) ^ 2 ∧
      Set.range κ.left ⊆ Set.range incl.left ∧ j ≫ κ = incl ∧
      (G.X ◁ j) ≫ γ[G.X, W₁] = snd _ _ ≫ j ∧ s ≫ m = G.X ◁ κ ∧ s ≫ n = γ[G.X, W₁] ≫ κ ∧
      (G.X ◁ j) ≫ s = s₀ := by
  classical
  have over_eq : ∀ {A B : Over (Spec (CommRingCat.of R))} {f g : A ⟶ B},
      f.left = g.left → f = g := by
    intro A B f g h
    ext1
    exact h
  have happTop : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Γ(Z, ⊤)),
      f.appTop.hom (g.appTop.hom a) = (f ≫ g).appTop.hom a := by
    intro X Y Z f g a
    rw [Scheme.Hom.comp_appTop]
    rfl
  -- The first-order neighbourhood `W₁` of `U` in `W`, as the subscheme cut out by `I ^ 2`.
  set κS := Scheme.IdealSheafData.subschemeι ((Scheme.Hom.ker incl.left) ^ 2) with hκSdef
  haveI : IsClosedImmersion κS := by rw [hκSdef]; infer_instance
  haveI : IsAffine (((Scheme.Hom.ker incl.left) ^ 2).subscheme) :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine κS).1
  set W₁ : Over (Spec (CommRingCat.of R)) := Over.mk (κS ≫ W.hom) with hW₁def
  haveI : IsAffine W₁.left := by
    rw [hW₁def]
    exact inferInstanceAs (IsAffine (((Scheme.Hom.ker incl.left) ^ 2).subscheme))
  set κ : W₁ ⟶ W := Over.homMk κS (by rfl) with hκdef
  haveI : Mono κ := by rw [hκdef]; infer_instance
  -- The inclusion `j : U ⟶ W₁`.
  have hle : κS.ker ≤ incl.left.ker := by
    rw [hκSdef, Scheme.IdealSheafData.ker_subschemeι, pow_two]
    calc (Scheme.Hom.ker incl.left) * (Scheme.Hom.ker incl.left)
        ≤ (Scheme.Hom.ker incl.left) * ⊤ := by gcongr; exact le_top
      _ = Scheme.Hom.ker incl.left := by simp
  set jS := IsClosedImmersion.lift κS incl.left hle with hjSdef
  have hjκ : jS ≫ κS = incl.left := IsClosedImmersion.lift_fac κS incl.left hle
  haveI : IsClosedImmersion jS := by rw [hjSdef]; infer_instance
  set j : U ⟶ W₁ := Over.homMk jS (by
    show jS ≫ (κS ≫ W.hom) = U.hom
    rw [← Category.assoc, hjκ]
    exact incl.w) with hjdef
  haveI : IsClosedImmersion j.left := by
    rw [hjdef]; exact inferInstanceAs (IsClosedImmersion jS)
  have hjκOver : j ≫ κ = incl := over_eq (by
    simp only [Over.comp_left, hjdef, hκdef, Over.homMk_left]
    exact hjκ)
  -- `(ker jS.appTop) ^ 2 = ⊥`.
  have hκapp_surj : Function.Surjective κS.appTop.hom := by
    have h := Scheme.IdealSheafData.subschemeι_app_surjective
      ((Scheme.Hom.ker incl.left) ^ 2) ⟨⊤, isAffineOpen_top _⟩
    exact h
  have hkerκapp : RingHom.ker κS.appTop.hom = (RingHom.ker incl.left.appTop.hom) ^ 2 := by
    have e1 : κS.ker.ideal ⟨⊤, isAffineOpen_top _⟩ = RingHom.ker κS.appTop.hom :=
      Scheme.Hom.ker_apply κS ⟨⊤, isAffineOpen_top _⟩
    have e2 : incl.left.ker.ideal ⟨⊤, isAffineOpen_top _⟩ =
        RingHom.ker incl.left.appTop.hom :=
      Scheme.Hom.ker_apply incl.left ⟨⊤, isAffineOpen_top _⟩
    rw [← e1, hκSdef, Scheme.IdealSheafData.ker_subschemeι]
    show ((incl.left.ker).ideal ⟨⊤, isAffineOpen_top _⟩) ^ 2 = _
    rw [e2]
  have hjker2 : (RingHom.ker jS.appTop.hom) ^ 2 = ⊥ := by
    rw [pow_two (RingHom.ker jS.appTop.hom), eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [RingHom.mem_ker] at hx hy
    obtain ⟨a, rfl⟩ := hκapp_surj x
    obtain ⟨b, rfl⟩ := hκapp_surj y
    have ha : a ∈ RingHom.ker incl.left.appTop.hom := by
      rw [RingHom.mem_ker]
      have e : incl.left.appTop.hom a = jS.appTop.hom (κS.appTop.hom a) := by
        rw [happTop jS κS a, hjκ]
      rw [e]
      exact hx
    have hb : b ∈ RingHom.ker incl.left.appTop.hom := by
      rw [RingHom.mem_ker]
      have e : incl.left.appTop.hom b = jS.appTop.hom (κS.appTop.hom b) := by
        rw [happTop jS κS b, hjκ]
      rw [e]
      exact hy
    rw [Ideal.mem_bot, ← map_mul, ← RingHom.mem_ker, hkerκapp,
      pow_two (RingHom.ker incl.left.appTop.hom)]
    exact Ideal.mul_mem_mul ha hb
  have hjthick2 : jS.ker ^ 2 = ⊥ := by
    rw [Scheme.ker_of_isAffine jS]
    ext U
    simp [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ofIdealTop_ideal,
      ← Ideal.map_pow, hjker2]
  haveI : TauCeti.AlgebraicGeometry.IsFirstOrderThickening jS :=
    ⟨by rw [← pow_two]; exact hjthick2⟩
  have thick_whisker : ∀ A : Over (Spec (CommRingCat.of R)),
      TauCeti.AlgebraicGeometry.IsFirstOrderThickening (A ◁ j).left := by
    intro A
    haveI : IsClosedImmersion (A ◁ j).left :=
      MorphismProperty.of_isPullback (isPullback_whiskerLeft_snd_left A j) inferInstance
    have h2 : (A ◁ j).left.ker ^ 2 = ⊥ := by
      have hpb := isPullback_whiskerLeft_snd_left A j
      have e : (A ◁ j).left = hpb.isoPullback.hom ≫ pullback.snd jS (snd A W₁).left :=
        hpb.isoPullback_hom_snd.symm
      rw [e, Scheme.Hom.ker_comp_of_isIso]
      exact Stacks.IdealSheaf.ker_pullback_snd_pow_eq_bot jS _ hjthick2
    exact ⟨by rw [← pow_two]; exact h2⟩
  -- The lift `s` of `s₀` across `G × j`.
  haveI : IsAffine (G.X ⊗ W₁).left := by
    show IsAffine (pullback G.X.hom W₁.hom)
    infer_instance
  haveI : TauCeti.AlgebraicGeometry.IsFirstOrderThickening (G.X ◁ j).left :=
    thick_whisker G.X
  haveI : TauCeti.AlgebraicGeometry.FormallyEtale m.left := inferInstance
  have hs₁' : s₀ ≫ m = (G.X ◁ j) ≫ (G.X ◁ κ) := by
    rw [← whiskerLeft_comp, hjκOver]; exact hs₁
  have hg1 : s₀.left ≫ m.left = (G.X ◁ j).left ≫ (G.X ◁ κ).left := by
    have e := congrArg (fun f => f.left) hs₁'
    simpa only [Over.comp_left] using e
  obtain ⟨sS, hsS1, hsS2⟩ := (TauCeti.AlgebraicGeometry.FormallyEtale.existsUnique_lift
    (G.X ◁ j).left s₀.left (G.X ◁ κ).left hg1).exists
  set s : G.X ⊗ W₁ ⟶ V := Over.homMk sS (by
    show sS ≫ V.hom = (G.X ⊗ W₁).hom
    rw [← m.w, ← Category.assoc, hsS2]
    exact (G.X ◁ κ).w) with hsdef
  have hs_m : s ≫ m = G.X ◁ κ := over_eq (by
    simp only [Over.comp_left, hsdef, Over.homMk_left]
    exact hsS2)
  have hs_j : (G.X ◁ j) ≫ s = s₀ := over_eq (by
    simp only [Over.comp_left, hsdef, Over.homMk_left]
    exact hsS1)
  -- The action `gam`, from `s ≫ n` factoring through `κ`.
  have hs₂S : s₀.left ≫ n.left = (snd G.X U).left ≫ incl.left := by
    have e := congrArg (fun f => f.left) hs₂
    simpa only [Over.comp_left] using e
  have hkerGj : RingHom.ker (G.X ◁ j).left.appTop.hom =
      (RingHom.ker jS.appTop.hom).map (snd G.X W₁).left.appTop.hom :=
    ker_whiskerLeft_appTop G.X j
  have hkerGj2 : (RingHom.ker (G.X ◁ j).left.appTop.hom) ^ 2 = ⊥ := by
    rw [hkerGj, ← Ideal.map_pow, hjker2, Ideal.map_bot]
  have hφI : ∀ x ∈ RingHom.ker incl.left.appTop.hom,
      (s ≫ n).left.appTop.hom x ∈ RingHom.ker (G.X ◁ j).left.appTop.hom := by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    have e1 : (G.X ◁ j).left.appTop.hom ((s ≫ n).left.appTop.hom x) =
        (s₀.left ≫ n.left).appTop.hom x := by
      rw [happTop (G.X ◁ j).left (s ≫ n).left x]
      show (((G.X ◁ j).left ≫ sS) ≫ n.left).appTop.hom x = _
      rw [hsS1]
    rw [e1, hs₂S, ← happTop, hx, map_zero]
  have hle2 : κS.ker ≤ (sS ≫ n.left).ker := by
    rw [Scheme.ker_of_isAffine κS, Scheme.IdealSheafData.ofIdealTop_le_ker_iff, hkerκapp,
      pow_two, Ideal.mul_le]
    intro x hx y hy
    rw [RingHom.mem_ker] at hx hy ⊢
    show (s ≫ n).left.appTop.hom (x * y) = 0
    rw [map_mul]
    have h1 := hφI x (RingHom.mem_ker.mpr hx)
    have h2 := hφI y (RingHom.mem_ker.mpr hy)
    have hmem : (s ≫ n).left.appTop.hom x * (s ≫ n).left.appTop.hom y ∈
        (RingHom.ker (G.X ◁ j).left.appTop.hom) * (RingHom.ker (G.X ◁ j).left.appTop.hom) :=
      Ideal.mul_mem_mul h1 h2
    rw [← pow_two, hkerGj2, Ideal.mem_bot] at hmem
    exact hmem
  set γS := IsClosedImmersion.lift κS (sS ≫ n.left) hle2 with hγSdef
  have hgamfac : γS ≫ κS = sS ≫ n.left := IsClosedImmersion.lift_fac κS (sS ≫ n.left) hle2
  set gam : G.X ⊗ W₁ ⟶ W₁ := Over.homMk γS (by
    show γS ≫ (κS ≫ W.hom) = (G.X ⊗ W₁).hom
    rw [← Category.assoc, hgamfac, Category.assoc, n.w]
    exact s.w) with hgamdef
  have hgam_over : gam ≫ κ = s ≫ n := over_eq (by
    simp only [Over.comp_left, hgamdef, hκdef, hsdef, Over.homMk_left]
    exact hgamfac)
  have hgamj : (G.X ◁ j) ≫ gam = snd G.X U ≫ j := by
    apply (cancel_mono κ).mp
    calc ((G.X ◁ j) ≫ gam) ≫ κ = s₀ ≫ n := by
          rw [Category.assoc, hgam_over, ← Category.assoc, hs_j]
      _ = (snd G.X U ≫ j) ≫ κ := by
          rw [hs₂, Category.assoc, hjκOver]
  -- Cartesian product computation lemmas in `Over S`.
  have unitSec_nat : ∀ {A B : Over (Spec (CommRingCat.of R))} (f : A ⟶ B),
      f ≫ ((λ_ B).inv ≫ η[G.X] ▷ B) = ((λ_ A).inv ≫ η[G.X] ▷ A) ≫ (G.X ◁ f) := by
    intro A B f
    rw [← Category.assoc f (λ_ B).inv (η[G.X] ▷ B), leftUnitor_inv_naturality,
      Category.assoc, whisker_exchange, ← Category.assoc]
  have α_snd : ∀ {A B C : Over (Spec (CommRingCat.of R))},
      (α_ A B C).hom ≫ snd A (B ⊗ C) = (snd A B) ▷ C := by
    intro A B C
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, CartesianMonoidalCategory.associator_hom_snd_fst,
        CartesianMonoidalCategory.associator_hom_snd_snd, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.whiskerRight_snd]
  -- The unit law for `gam`.
  have hgunit : (unitSec(G, U)).left ≫ s₀.left ≫ m.left =
      jS ≫ (unitSec(G, W₁)).left ≫ (G.X ◁ κ).left := by
    have e : unitSec(G, U) ≫ s₀ ≫ m = j ≫ (unitSec(G, W₁) ≫ (G.X ◁ κ)) := by
      rw [hs₁, ← hjκOver, whiskerLeft_comp, ← Category.assoc, ← unitSec_nat j,
        Category.assoc]
    have e2 := congrArg (fun f => f.left) e
    simpa only [Over.comp_left, hjdef, Over.homMk_left] using e2
  obtain ⟨l₀, -, huniq⟩ := TauCeti.AlgebraicGeometry.FormallyEtale.existsUnique_lift
    jS ((unitSec(G, U)).left ≫ s₀.left) ((unitSec(G, W₁)).left ≫ (G.X ◁ κ).left) hgunit
  have ha1 : jS ≫ ((unitSec(G, W₁)).left ≫ sS) = (unitSec(G, U)).left ≫ s₀.left ∧
      ((unitSec(G, W₁)).left ≫ sS) ≫ m.left =
        (unitSec(G, W₁)).left ≫ (G.X ◁ κ).left := by
    constructor
    · have e : j ≫ (unitSec(G, W₁) ≫ s) = unitSec(G, U) ≫ s₀ := by
        rw [← Category.assoc, unitSec_nat j, Category.assoc, hs_j]
      have e2 := congrArg (fun f => f.left) e
      simpa only [Over.comp_left, hjdef, hsdef, Over.homMk_left] using e2
    · have e : (unitSec(G, W₁) ≫ s) ≫ m = unitSec(G, W₁) ≫ (G.X ◁ κ) := by
        rw [Category.assoc, hs_m]
      have e2 := congrArg (fun f => f.left) e
      simpa only [Over.comp_left, hsdef, Over.homMk_left] using e2
  have ha2 : jS ≫ (κS ≫ u.left) = (unitSec(G, U)).left ≫ s₀.left ∧
      (κS ≫ u.left) ≫ m.left = (unitSec(G, W₁)).left ≫ (G.X ◁ κ).left := by
    constructor
    · have e : j ≫ (κ ≫ u) = unitSec(G, U) ≫ s₀ := by
        rw [← Category.assoc, hjκOver]; exact hu₃
      have e2 := congrArg (fun f => f.left) e
      simpa only [Over.comp_left, hjdef, hκdef, Over.homMk_left] using e2
    · have e : (κ ≫ u) ≫ m = unitSec(G, W₁) ≫ (G.X ◁ κ) := by
        rw [Category.assoc, hu₁, unitSec_nat κ]
      have e2 := congrArg (fun f => f.left) e
      simpa only [Over.comp_left, hκdef, Over.homMk_left] using e2
  have hunit_eq : unitSec(G, W₁) ≫ s = κ ≫ u := over_eq (by
    simp only [Over.comp_left, hsdef, hκdef, Over.homMk_left]
    exact (huniq _ ha1).trans (huniq _ ha2).symm)
  have hunitgam : unitSec(G, W₁) ≫ gam = 𝟙 W₁ := by
    apply (cancel_mono κ).mp
    calc (unitSec(G, W₁) ≫ gam) ≫ κ = (κ ≫ u) ≫ n := by
          rw [Category.assoc, hgam_over, ← Category.assoc, hunit_eq]
      _ = 𝟙 W₁ ≫ κ := by rw [Category.assoc, hu₂, Category.comp_id, Category.id_comp]
  -- The associativity law for `gam`.
  set vv : (G.X ⊗ G.X) ⊗ W₁ ⟶ V := (snd G.X G.X ▷ W₁) ≫ s with hvvdef
  set v' : (G.X ⊗ G.X) ⊗ W₁ ⟶ V := (α_ G.X G.X W₁).hom ≫ (G.X ◁ gam) ≫ s with hv'def
  have h3 : vv ≫ n = v' ≫ m ≫ snd G.X W := by
    have e1 : vv ≫ n = (snd G.X G.X ▷ W₁) ≫ gam ≫ κ := by
      rw [hvvdef, Category.assoc, ← hgam_over]
    have e2 : v' ≫ m ≫ snd G.X W = (snd G.X G.X ▷ W₁) ≫ gam ≫ κ := by
      calc v' ≫ m ≫ snd G.X W
          = (α_ G.X G.X W₁).hom ≫ (G.X ◁ gam) ≫ (G.X ◁ κ) ≫ snd G.X W := by
            simp only [hv'def, Category.assoc]
            rw [← Category.assoc s m (snd G.X W), hs_m]
        _ = (α_ G.X G.X W₁).hom ≫ (G.X ◁ (gam ≫ κ)) ≫ snd G.X W := by
            rw [← Category.assoc (G.X ◁ gam) (G.X ◁ κ) (snd G.X W), ← whiskerLeft_comp]
        _ = (snd G.X G.X ▷ W₁) ≫ gam ≫ κ := by
            rw [whiskerLeft_snd, ← Category.assoc ((α_ G.X G.X W₁).hom) (snd G.X (G.X ⊗ W₁)) (gam ≫ κ),
              α_snd]
    rw [e1, e2]
  set L : (G.X ⊗ G.X) ⊗ W₁ ⟶ V := comp ((G.X ⊗ G.X) ⊗ W₁) vv v' h3 with hLdef
  have hfstv : vv ≫ m ≫ fst G.X W = fst (G.X ⊗ G.X) W₁ ≫ snd G.X G.X := by
    simp only [hvvdef, Category.assoc]
    rw [← Category.assoc s m (fst G.X W), hs_m, whiskerLeft_fst, whiskerRight_fst]
  have hfstv' : v' ≫ m ≫ fst G.X W = fst (G.X ⊗ G.X) W₁ ≫ fst G.X G.X := by
    simp only [hv'def, Category.assoc]
    rw [← Category.assoc s m (fst G.X W), hs_m, whiskerLeft_fst, whiskerLeft_fst,
      CartesianMonoidalCategory.associator_hom_fst]
  have hsndv : vv ≫ m ≫ snd G.X W = snd (G.X ⊗ G.X) W₁ ≫ κ := by
    simp only [hvvdef, Category.assoc]
    rw [← Category.assoc s m (snd G.X W), hs_m, whiskerLeft_snd,
      ← Category.assoc (snd G.X G.X ▷ W₁) (snd G.X W₁) κ, whiskerRight_snd]
  have hLm : L ≫ m = (μ[G.X] ▷ W₁) ≫ (G.X ◁ κ) := by
    have e : L ≫ m = lift ((fst (G.X ⊗ G.X) W₁ ≫ fst G.X G.X) *
        (fst (G.X ⊗ G.X) W₁ ≫ snd G.X G.X)) (snd (G.X ⊗ G.X) W₁ ≫ κ) := by
      rw [hLdef, hc₁, hfstv', hfstv, hsndv]
    rw [e]
    apply CartesianMonoidalCategory.hom_ext
    · calc lift ((fst (G.X ⊗ G.X) W₁ ≫ fst G.X G.X) *
            (fst (G.X ⊗ G.X) W₁ ≫ snd G.X G.X)) (snd (G.X ⊗ G.X) W₁ ≫ κ) ≫ fst G.X W
          = (fst (G.X ⊗ G.X) W₁ ≫ fst G.X G.X) *
            (fst (G.X ⊗ G.X) W₁ ≫ snd G.X G.X) := lift_fst _ _
        _ = ((μ[G.X] ▷ W₁) ≫ (G.X ◁ κ)) ≫ fst G.X W := by
            rw [Category.assoc, whiskerLeft_fst, whiskerRight_fst, MonObj.mul_eq_mul,
              MonObj.comp_mul]
    · calc lift ((fst (G.X ⊗ G.X) W₁ ≫ fst G.X G.X) *
            (fst (G.X ⊗ G.X) W₁ ≫ snd G.X G.X)) (snd (G.X ⊗ G.X) W₁ ≫ κ) ≫ snd G.X W
          = snd (G.X ⊗ G.X) W₁ ≫ κ := lift_snd _ _
        _ = ((μ[G.X] ▷ W₁) ≫ (G.X ◁ κ)) ≫ snd G.X W := by
            rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, whiskerRight_snd]
  have hrestr_v : ((G.X ⊗ G.X) ◁ j) ≫ vv =
      lift (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X) (snd ((G.X ⊗ G.X)) U) ≫ s₀ := by
    have e1 : ((G.X ⊗ G.X) ◁ j) ≫ vv = (snd G.X G.X ▷ U) ≫ s₀ := by
      rw [hvvdef, ← Category.assoc, whisker_exchange, Category.assoc, hs_j]
    have e2 : (snd G.X G.X ▷ U) =
        lift (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X) (snd ((G.X ⊗ G.X)) U) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_snd]
    rw [e1, e2]
  have hrestr_v' : ((G.X ⊗ G.X) ◁ j) ≫ v' =
      lift (fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) (snd ((G.X ⊗ G.X)) U) ≫ s₀ := by
    have e1 : ((G.X ⊗ G.X) ◁ j) ≫ v' = (α_ G.X G.X U).hom ≫ (G.X ◁ snd G.X U) ≫ s₀ := by
      calc ((G.X ⊗ G.X) ◁ j) ≫ v'
          = (α_ G.X G.X U).hom ≫ (G.X ◁ (G.X ◁ j)) ≫ (G.X ◁ gam) ≫ s := by
            rw [hv'def, ← Category.assoc, ← Category.assoc, associator_naturality_right, Category.assoc,
              Category.assoc]
        _ = (α_ G.X G.X U).hom ≫ (G.X ◁ snd G.X U) ≫ s₀ := by
            rw [← Category.assoc (G.X ◁ (G.X ◁ j)) (G.X ◁ gam) s, ← whiskerLeft_comp, hgamj,
              whiskerLeft_comp, Category.assoc (G.X ◁ snd G.X U) (G.X ◁ j) s, hs_j]
    have e2 : (α_ G.X G.X U).hom ≫ (G.X ◁ snd G.X U) =
        lift (fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) (snd ((G.X ⊗ G.X)) U) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.associator_hom_fst,
          CartesianMonoidalCategory.associator_hom_snd_snd, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_snd]
    rw [e1, ← Category.assoc, e2]
  have hrestrL : (((G.X ⊗ G.X) ◁ j) ≫ L) =
      lift ((fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) * (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X))
        (snd ((G.X ⊗ G.X)) U) ≫ s₀ := by
    have h'lift : ((lift (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X) (snd ((G.X ⊗ G.X)) U) ≫ s₀) ≫ n) =
        ((lift (fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) (snd ((G.X ⊗ G.X)) U) ≫ s₀) ≫ m ≫
          snd G.X W) := by
      calc ((lift (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X) (snd ((G.X ⊗ G.X)) U) ≫ s₀) ≫ n)
          = snd ((G.X ⊗ G.X)) U ≫ incl := by
            rw [Category.assoc, hs₂, ← Category.assoc, lift_snd]
        _ = ((lift (fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) (snd ((G.X ⊗ G.X)) U) ≫ s₀) ≫ m ≫
              snd G.X W) := by
            rw [← Category.assoc
                ((lift (fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) (snd ((G.X ⊗ G.X)) U)) ≫ s₀) m
                (snd G.X W),
              Category.assoc
                (lift (fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) (snd ((G.X ⊗ G.X)) U)) s₀ m, hs₁,
              Category.assoc
                (lift (fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) (snd ((G.X ⊗ G.X)) U))
                (G.X ◁ incl) (snd G.X W),
              whiskerLeft_snd,
              ← Category.assoc
                (lift (fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) (snd ((G.X ⊗ G.X)) U))
                (snd G.X U) incl, lift_snd]
    have e := hc₃ ((G.X ⊗ G.X) ⊗ W₁) ((G.X ⊗ G.X) ⊗ U) ((G.X ⊗ G.X) ◁ j) vv v' h3 (by
      rw [hrestr_v, hrestr_v']; exact h'lift)
    rw [← hLdef] at e
    rw [e]
    simp only [hrestr_v, hrestr_v']
    exact hc₄ _ _ _ _ _
  have hμlift : (μ[G.X] ▷ U) =
      lift ((fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) * (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X))
        (snd ((G.X ⊗ G.X)) U) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, whiskerRight_fst, MonObj.mul_eq_mul, MonObj.comp_mul]
    · rw [lift_snd, whiskerRight_snd]
  have hrival_restr : (((G.X ⊗ G.X) ◁ j) ≫ ((μ[G.X] ▷ W₁) ≫ s)) =
      lift ((fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) * (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X))
        (snd ((G.X ⊗ G.X)) U) ≫ s₀ := by
    have e1 : (((G.X ⊗ G.X) ◁ j) ≫ ((μ[G.X] ▷ W₁) ≫ s)) = (μ[G.X] ▷ U) ≫ s₀ := by
      rw [← Category.assoc, whisker_exchange, Category.assoc, hs_j]
    rw [e1, hμlift]
  have hgassoc : (lift ((fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) *
        (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X)) (snd ((G.X ⊗ G.X)) U) ≫ s₀).left ≫ m.left =
      ((G.X ⊗ G.X) ◁ j).left ≫ ((μ[G.X] ▷ W₁) ≫ (G.X ◁ κ)).left := by
    have e : (lift ((fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) *
          (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X)) (snd ((G.X ⊗ G.X)) U) ≫ s₀) ≫ m =
        ((G.X ⊗ G.X) ◁ j) ≫ ((μ[G.X] ▷ W₁) ≫ (G.X ◁ κ)) := by
      calc (lift ((fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) *
              (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X)) (snd ((G.X ⊗ G.X)) U) ≫ s₀) ≫ m
          = lift ((fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) *
              (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X)) (snd ((G.X ⊗ G.X)) U) ≫
            (G.X ◁ incl) := by rw [Category.assoc, hs₁]
        _ = (μ[G.X] ▷ U) ≫ (G.X ◁ incl) := by rw [hμlift]
        _ = ((G.X ⊗ G.X) ◁ j) ≫ ((μ[G.X] ▷ W₁) ≫ (G.X ◁ κ)) := by
            rw [← Category.assoc, whisker_exchange, Category.assoc, ← whiskerLeft_comp,
              hjκOver]
    have e2 := congrArg (fun f => f.left) e
    simpa only [Over.comp_left] using e2
  haveI : IsAffine (G.X ⊗ G.X).left := by
    show IsAffine (pullback G.X.hom G.X.hom)
    infer_instance
  haveI : IsAffine ((G.X ⊗ G.X) ⊗ W₁).left := by
    show IsAffine (pullback (G.X ⊗ G.X).hom W₁.hom)
    infer_instance
  haveI : TauCeti.AlgebraicGeometry.IsFirstOrderThickening (((G.X ⊗ G.X) ◁ j).left) :=
    thick_whisker (G.X ⊗ G.X)
  obtain ⟨l₁, -, huniqA⟩ := TauCeti.AlgebraicGeometry.FormallyEtale.existsUnique_lift
    (((G.X ⊗ G.X) ◁ j).left)
    (lift ((fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) * (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X))
      (snd ((G.X ⊗ G.X)) U) ≫ s₀).left
    ((μ[G.X] ▷ W₁) ≫ (G.X ◁ κ)).left hgassoc
  have hLspec : ((G.X ⊗ G.X) ◁ j).left ≫ L.left =
        (lift ((fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) *
          (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X)) (snd ((G.X ⊗ G.X)) U) ≫ s₀).left ∧
      L.left ≫ m.left = ((μ[G.X] ▷ W₁) ≫ (G.X ◁ κ)).left := by
    constructor
    · have e2 := congrArg (fun f => f.left) hrestrL
      simpa only [Over.comp_left] using e2
    · have e2 := congrArg (fun f => f.left) hLm
      simpa only [Over.comp_left] using e2
  have hRspec : ((G.X ⊗ G.X) ◁ j).left ≫ (((μ[G.X] ▷ W₁) ≫ s).left) =
        (lift ((fst ((G.X ⊗ G.X)) U ≫ fst G.X G.X) *
          (fst ((G.X ⊗ G.X)) U ≫ snd G.X G.X)) (snd ((G.X ⊗ G.X)) U) ≫ s₀).left ∧
      (((μ[G.X] ▷ W₁) ≫ s).left) ≫ m.left = ((μ[G.X] ▷ W₁) ≫ (G.X ◁ κ)).left := by
    constructor
    · have e2 := congrArg (fun f => f.left) hrival_restr
      simpa only [Over.comp_left] using e2
    · have e : (((μ[G.X] ▷ W₁) ≫ s)) ≫ m = (μ[G.X] ▷ W₁) ≫ (G.X ◁ κ) := by
        rw [Category.assoc, hs_m]
      have e2 := congrArg (fun f => f.left) e
      simpa only [Over.comp_left] using e2
  have hLA : L = (μ[G.X] ▷ W₁) ≫ s :=
    over_eq ((huniqA _ hLspec).trans (huniqA _ hRspec).symm)
  have hmulgam : (μ[G.X] ▷ W₁) ≫ gam = (α_ G.X G.X W₁).hom ≫ (G.X ◁ gam) ≫ gam := by
    apply (cancel_mono κ).mp
    calc ((μ[G.X] ▷ W₁) ≫ gam) ≫ κ = L ≫ n := by
          rw [Category.assoc, hgam_over, ← Category.assoc, ← hLA]
      _ = v' ≫ n := hc₂ _ _ _ _
      _ = ((α_ G.X G.X W₁).hom ≫ (G.X ◁ gam) ≫ gam) ≫ κ := by
          rw [hv'def, Category.assoc ((α_ G.X G.X W₁).hom) ((G.X ◁ gam) ≫ s) n,
            Category.assoc (G.X ◁ gam) s n, ← hgam_over, ← Category.assoc (G.X ◁ gam) gam κ,
            ← Category.assoc ((α_ G.X G.X W₁).hom) ((G.X ◁ gam) ≫ gam) κ]
  -- Package `gam` as a `ModObj` and conclude.
  set inst : ModObj G.X W₁ := ⟨gam, by
    apply (cancel_epi (λ_ W₁).inv).mp
    show (λ_ W₁).inv ≫ (η[G.X] ▷ W₁) ≫ gam = (λ_ W₁).inv ≫ (λ_ W₁).hom
    rw [← Category.assoc, hunitgam, Iso.inv_hom_id], by
    show (μ[G.X] ▷ W₁) ≫ gam = (α_ G.X G.X W₁).hom ≫ (G.X ◁ gam) ≫ gam
    exact hmulgam⟩ with hinstdef
  refine ⟨W₁, κ, inst, j, s, ?_, ?_, ?_, hjκOver, hgamj, hs_m, ?_, hs_j⟩
  · show IsClosedImmersion κS
    infer_instance
  · show (κS.ker).ideal ⟨⊤, isAffineOpen_top _⟩ =
      ((incl.left.ker).ideal ⟨⊤, isAffineOpen_top _⟩) ^ 2
    simp only [hκSdef, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  · intro y hy
    obtain ⟨x, rfl⟩ := hy
    have hx1 : κS x ∈ ((Scheme.Hom.ker incl.left) ^ 2).support := by
      have hmem : κS x ∈ Set.range
          (Scheme.IdealSheafData.subschemeι ((Scheme.Hom.ker incl.left) ^ 2)) := ⟨x, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at hmem
    have hx2 : κS x ∈ (Scheme.Hom.ker incl.left).support := hx1
    have hx3 : κS x ∈ Set.range incl.left.base := by
      rw [← Stacks.AffineClosedUnion.support_ker_eq_range]
      exact hx2
    exact hx3
  · show s ≫ n = gam ≫ κ
    exact hgam_over.symm

end HodgeAtoms
