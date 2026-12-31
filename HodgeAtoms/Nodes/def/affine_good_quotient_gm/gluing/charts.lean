module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.glued_good_quotient
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.AffineDiagonalTarget

/-!
# Affine good quotients from charts

Let `π : W ⟶ B` be an invariant morphism to a separated scheme. Suppose `W` is covered by affine
invariant opens `U i` lying over affine opens `T i` of `B`, each with an affine good quotient, and
that the intersections of the `U i` are given by nonvanishing of invariant functions. Then `W` has
an affine good quotient, separated over `B`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms

private theorem appLE_congr_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) {U : Y.Opens}
    {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) : f.appLE U V hf = g.appLE U V hg := by
  subst h
  rfl

/-- The pullback of a function on which two morphisms agree is one on which two compatible
morphisms agree. -/
theorem SectionsAgree.appLE {P X P' X' : Scheme.{u}} {a b : P ⟶ X} {a' b' : P' ⟶ X'}
    (κ : X' ⟶ X) (g : P' ⟶ P) (ha : a' ≫ κ = g ≫ a) (hb : b' ≫ κ = g ≫ b) {O : X.Opens}
    {s : Γ(X, O)} (hs : SectionsAgree a b s) {O' : X'.Opens} (e : O' ≤ κ ⁻¹ᵁ O) :
    SectionsAgree a' b' (κ.appLE O O' e s) := by
  rw [sectionsAgree_iff] at hs ⊢
  intro V hVa hVb
  have hU : V ≤ g ⁻¹ᵁ (a ⁻¹ᵁ O ⊓ b ⁻¹ᵁ O) := by
    have h1 : V ≤ (a' ≫ κ) ⁻¹ᵁ O := hVa.trans (a'.preimage_mono e)
    have h2 : V ≤ (b' ≫ κ) ⁻¹ᵁ O := hVb.trans (b'.preimage_mono e)
    rw [ha] at h1
    rw [hb] at h2
    exact le_inf h1 h2
  have h1 : a'.appLE O' V hVa (κ.appLE O O' e s) =
      g.appLE _ V hU (a.appLE O _ inf_le_left s) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact ConcreteCategory.congr_hom (appLE_congr_of_eq ha _ _) s
  have h2 : b'.appLE O' V hVb (κ.appLE O O' e s) =
      g.appLE _ V hU (b.appLE O _ inf_le_right s) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact ConcreteCategory.congr_hom (appLE_congr_of_eq hb _ _) s
  rw [h1, h2, hs]

/-- An invariant morphism from an affine good quotient chart that lands in an affine open of a
separated scheme factors through the quotient. -/
private theorem exists_factor_through_affineOpen {S : Scheme.{u}} (G Y N B : Over S) [GrpObj G]
    (act : ModObj G Y) (q : Y ⟶ N) (hq : act.smul ≫ q = snd G Y ≫ q)
    (hgood : affineGoodQuotient G Y N act q hq) (f : Y ⟶ B)
    (hf : act.smul ≫ f = snd G Y ≫ f) {T : B.left.Opens} (hT : IsAffineOpen T)
    (hfT : ∀ z, f.left z ∈ T) :
    ∃ ρ : N ⟶ B, q ≫ ρ = f ∧ ∀ c, ρ.left c ∈ T := by
  let f₀ : Y.left ⟶ T.toScheme := IsOpenImmersion.lift T.ι f.left (by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hfT z)
  have hf₀ : f₀ ≫ T.ι = f.left := IsOpenImmersion.lift_fac _ _ _
  let j : Over.mk (T.ι ≫ B.hom) ⟶ B := Over.homMk T.ι rfl
  let F : Y ⟶ Over.mk (T.ι ≫ B.hom) := Over.homMk f₀ (by
    change f₀ ≫ T.ι ≫ B.hom = Y.hom
    rw [← Category.assoc, hf₀, Over.w])
  have hj : Mono j := Over.mono_of_mono_left j
  have hFj : F ≫ j = f := Over.OverMorphism.ext hf₀
  have hF : act.smul ≫ F = snd G Y ≫ F := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hFj, hf]
  have hTa : IsAffine (Over.mk (T.ι ≫ B.hom)).left := hT
  obtain ⟨t, ht⟩ := exists_factor_of_isAffine G Y N (Over.mk (T.ι ≫ B.hom)) act q hq hgood F hF
  have htj : q.left ≫ t ≫ T.ι = f.left := by
    rw [← Category.assoc, ht]
    exact hf₀
  have hsurj : Surjective q.left := hgood.2.1
  have hepi : Epi q.left := by
    let := act
    exact epi_of_surjective_of_injective_app q.left fun O =>
      (affineGoodQuotient_sectionwise G Y N q (congrArg Over.Hom.left hq) hgood O).1
  have hw : t ≫ T.ι ≫ B.hom = N.hom := by
    rw [← cancel_epi q.left, ← Category.assoc t, ← Category.assoc, htj, Over.w, Over.w]
  refine ⟨Over.homMk (t ≫ T.ι) (by
    rw [Category.assoc, hw]), Over.OverMorphism.ext htj, fun c => ?_⟩
  change (t ≫ T.ι) c ∈ T
  rw [Scheme.Hom.comp_apply]
  exact (t c).2

/-- Let `π : W ⟶ B` be an invariant morphism to a separated scheme. Let `U i` be affine opens of
`W` lying over affine opens `T i` of `B`, with compatible actions and affine good quotients
`q i : U i ⟶ N i` onto affine schemes. Suppose that for every `i` the opens `U j` with `T j = T i`
cover the preimage of `T i`; that for all `i` and `j` the intersection of `U i` and `U j` is the
nonvanishing locus of an invariant function on the part of `U i` over `T j`; and that for
`T i = T j` this function is defined on `U i` and has an inverse on the intersection that is the
restriction of an invariant function on `U j`. Then `W` has an affine good quotient `Y` with an
open cover by the `N i`, and `Y` is separated over `B`. -/
theorem exists_separated_affineGoodQuotient_of_charts {S : Scheme.{u}} (G W B : Over S) [GrpObj G]
    [ModObj G W] [B.left.IsSeparated] (π : W ⟶ B) (hπ : γ[G, W] ≫ π = snd G W ≫ π) {I : Type u}
    (T : I → B.left.Opens) (hT : ∀ i, IsAffineOpen (T i)) (U : I → W.left.Opens)
    (hUT : ∀ i, U i ≤ π.left ⁻¹ᵁ T i) (hU : ∀ z, ∃ i, z ∈ U i)
    (hUT' : ∀ i z, π.left z ∈ T i → ∃ j, T j = T i ∧ z ∈ U j)
    (act : ∀ i, ModObj G (Over.mk ((U i).ι ≫ W.hom)))
    (hact : ∀ i, let := act i
      IsModHom G (Over.homMk (U i).ι rfl : Over.mk ((U i).ι ≫ W.hom) ⟶ W))
    (N : I → Over S) [∀ i, IsAffine (N i).left]
    (q : ∀ i, Over.mk ((U i).ι ≫ W.hom) ⟶ N i)
    (hq : ∀ i, (act i).smul ≫ q i = snd G (Over.mk ((U i).ι ≫ W.hom)) ≫ q i)
    (hgood : ∀ i, affineGoodQuotient G (Over.mk ((U i).ι ≫ W.hom)) (N i) (act i) (q i) (hq i))
    (hrel : ∀ i j, ∃ s : Γ(W.left, U i ⊓ π.left ⁻¹ᵁ T j),
      SectionsAgree (γ[G, W]).left (snd G W).left s ∧ W.left.basicOpen s = U i ⊓ U j)
    (hsep : ∀ i j, T i = T j → ∃ (s : Γ(W.left, U i)) (t : Γ(W.left, U j)),
      SectionsAgree (γ[G, W]).left (snd G W).left s ∧
      SectionsAgree (γ[G, W]).left (snd G W).left t ∧ W.left.basicOpen s = U i ⊓ U j ∧
      W.left.presheaf.map (homOfLE inf_le_left : U i ⊓ U j ⟶ _).op s *
        W.left.presheaf.map (homOfLE inf_le_right : U i ⊓ U j ⟶ _).op t = 1) :
    ∃ (Y : Over S) (p : W ⟶ Y) (hp : γ[G, W] ≫ p = snd G W ≫ p) (r : Y ⟶ B) (jN : ∀ i, N i ⟶ Y),
      affineGoodQuotient G W Y inferInstance p hp ∧ p ≫ r = π ∧ IsSeparated r.left ∧
      (∀ i, IsOpenImmersion (jN i).left) ∧
      (∀ i, IsPullback (q i).left (U i).ι (jN i).left p.left) ∧
      ∀ z : Y.left, ∃ i c, (jN i).left c = z := by
  let κ : ∀ i, Over.mk ((U i).ι ≫ W.hom) ⟶ W := fun i => Over.homMk (U i).ι rfl
  have hκ : ∀ i, (act i).smul ≫ κ i = (G ◁ κ i) ≫ γ[G, W] := by
    intro i
    let := act i
    have := hact i
    exact IsModHom.smul_hom (f := κ i)
  have hκs : ∀ i, snd G (Over.mk ((U i).ι ≫ W.hom)) ≫ κ i = (G ◁ κ i) ≫ snd G W := fun i =>
    (whiskerLeft_snd G (κ i)).symm
  have hfac : ∀ i, ∃ ρ : N i ⟶ B, q i ≫ ρ = κ i ≫ π ∧ ∀ c, ρ.left c ∈ T i := by
    intro i
    refine exists_factor_through_affineOpen G _ (N i) B (act i) (q i) (hq i) (hgood i) (κ i ≫ π)
      ?_ (hT i) fun z => hUT i z.2
    rw [← Category.assoc, hκ, Category.assoc, hπ, ← Category.assoc, ← hκs, Category.assoc]
  choose ρ hρ hρT using hfac
  have hsat : ∀ i j, ∃ O : (N i).left.Opens, IsAffineOpen O ∧
      (q i).left ⁻¹ᵁ O = (U i).ι ⁻¹ᵁ U j := by
    intro i j
    obtain ⟨s, hs, hsU⟩ := hrel i j
    let O' : (N i).left.Opens := (ρ i).left ⁻¹ᵁ T j
    have hρa : IsAffineHom (ρ i).left :=
      Stacks.AlgebraicGeometry.isAffineHom_of_isAffine_of_isSeparated _
    have hO' : IsAffineOpen O' := (hT j).preimage (ρ i).left
    have hpre : (q i).left ⁻¹ᵁ O' = (U i).ι ⁻¹ᵁ (π.left ⁻¹ᵁ T j) :=
      congrArg (fun f : (U i).toScheme ⟶ B.left => f ⁻¹ᵁ T j) (congrArg Over.Hom.left (hρ i))
    have hle : (q i).left ⁻¹ᵁ O' ≤ (U i).ι ⁻¹ᵁ (U i ⊓ π.left ⁻¹ᵁ T j) := by
      rw [hpre]
      exact fun z hz => ⟨z.2, hz⟩
    let := act i
    obtain ⟨t, ht⟩ := exists_app_eq_of_sectionsAgree G (q i) (hq i) (hgood i) (O := O')
      ((U i).ι.appLE (U i ⊓ π.left ⁻¹ᵁ T j) _ hle s)
      (hs.appLE (U i).ι (G ◁ κ i).left (congrArg Over.Hom.left (hκ i))
        (congrArg Over.Hom.left (hκs i)) hle)
    refine ⟨(N i).left.basicOpen t, hO'.basicOpen t, ?_⟩
    rw [Scheme.preimage_basicOpen, ht, Scheme.basicOpen_appLE, hsU, hpre]
    ext z
    constructor
    · intro hz
      exact hz.2.2
    · intro hz
      exact ⟨hUT j hz, z.2, hz⟩
  obtain ⟨Y, p, hp, r, jN, hY, hpr, hjr, hopen, hpb, hcov⟩ :=
    exists_affineGoodQuotient_of_openCover G W U hU act hact N q hq hgood hsat B π ρ hρ
  refine ⟨Y, p, hp, r, jN, hY, hpr, ?_, hopen, hpb, hcov⟩
  have hrange : ∀ i, p.left ⁻¹ᵁ (jN i).left.opensRange = U i := by
    intro i
    ext z
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨x, -, hx⟩ := Scheme.Pullback.exists_preimage_pullback c z hc
      have h1 : (U i).ι ((hpb i).isoPullback.inv x) = z := by
        rw [← Scheme.Hom.comp_apply, (hpb i).isoPullback_inv_snd, hx]
      rw [← h1]
      exact ((hpb i).isoPullback.inv x).2
    · intro hz
      exact ⟨(q i).left ⟨z, hz⟩,
        congrArg (fun k : (U i).toScheme ⟶ Y.left => k ⟨z, hz⟩) (hpb i).w⟩
  have hsurj : Surjective p.left := hY.2.1
  refine isSeparated_of_affineGoodQuotient G p hp hY r.left fun y₁ y₂ hy => ?_
  have hrπ : ∀ x, r.left (p.left x) = π.left x := by
    intro x
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hpr]
  obtain ⟨x₁, rfl⟩ := p.left.surjective y₁
  obtain ⟨x₂, rfl⟩ := p.left.surjective y₂
  obtain ⟨i, hi⟩ := hU x₁
  obtain ⟨j, hji, hj⟩ := hUT' i x₂ (by
    rw [← hrπ, ← hy, hrπ]
    exact hUT i hi)
  have hC : ∀ k, (jN k).left.opensRange ≤ r.left ⁻¹ᵁ T k := by
    rintro k _ ⟨c, rfl⟩
    change r.left ((jN k).left c) ∈ T k
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hjr]
    exact hρT k c
  obtain ⟨s, t, hs, ht, hst, hst1⟩ := hsep i j hji.symm
  refine ⟨(jN i).left.opensRange, (jN j).left.opensRange, T i, ?_, ?_,
    isAffineOpen_opensRange _, isAffineOpen_opensRange _, hT i, hC i, hji ▸ hC j, ?_⟩
  · change x₁ ∈ p.left ⁻¹ᵁ (jN i).left.opensRange
    rwa [hrange]
  · change x₂ ∈ p.left ⁻¹ᵁ (jN j).left.opensRange
    rwa [hrange]
  · rw [hrange, hrange]
    exact ⟨s, t, hs, ht, hst, hst1⟩

end HodgeAtoms
