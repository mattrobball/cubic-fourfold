module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.of_sectionwise
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Affine good quotients are local on the target

Let `p : W ⟶ Y` be an invariant morphism and `jN i : N i ⟶ Y` an open cover. If each base change
of `p` to `N i` is an affine good quotient, so is `p`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms

/-- Sections over `O` are identified, by pullback along `p`, with the sections over the preimage
of `O` on which the two morphisms `a` and `b` agree. -/
private def SectionsEqualize {P X Y : Scheme.{u}} (a b : P ⟶ X) (p : X ⟶ Y) (O : Y.Opens) : Prop :=
  Function.Injective (p.app O) ∧ ∀ s : Γ(X, p ⁻¹ᵁ O),
    (∀ (V : P.Opens) (ha : V ≤ a ⁻¹ᵁ p ⁻¹ᵁ O) (hb : V ≤ b ⁻¹ᵁ p ⁻¹ᵁ O),
      a.appLE (p ⁻¹ᵁ O) V ha s = b.appLE (p ⁻¹ᵁ O) V hb s) → ∃ t, p.app O t = s

private theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) {U : Y.Opens}
    {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) : f.appLE U V hf = g.appLE U V hg := by
  subst h
  rfl

private theorem appLE_eq_of_app_eq {P X : Scheme.{u}} {a b : P ⟶ X} {U : X.Opens} {s : Γ(X, U)}
    {e : a ⁻¹ᵁ U ≤ b ⁻¹ᵁ U} (h : a.app U s = b.appLE U (a ⁻¹ᵁ U) e s) {V : P.Opens}
    (hVa : V ≤ a ⁻¹ᵁ U) (hVb : V ≤ b ⁻¹ᵁ U) : a.appLE U V hVa s = b.appLE U V hVb s := by
  have h1 : a.appLE U V hVa s = P.presheaf.map (homOfLE hVa).op (a.app U s) := by
    rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
  rw [h1, h, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]

private theorem isIso_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {U : Y.Opens}
    (hU : U ≤ f.opensRange) {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (hV : V = f ⁻¹ᵁ U) :
    IsIso (f.appLE U V e) := by
  subst hV
  rw [← Scheme.Hom.app_eq_appLE]
  exact f.isIso_app U hU

/-- The identification of sections passes from an open subscheme of the target to the target. -/
private theorem SectionsEqualize.of_isPullback {P X Y P' X' N : Scheme.{u}} {a b : P ⟶ X}
    {p : X ⟶ Y} {a' b' : P' ⟶ X'} {q : X' ⟶ N} {jN : N ⟶ Y} {κ : X' ⟶ X} {g : P' ⟶ P}
    [IsOpenImmersion jN] (h : IsPullback q κ jN p) (ha : a' ≫ κ = g ≫ a) (hb : b' ≫ κ = g ≫ b)
    {O : Y.Opens} (hO : O ≤ jN.opensRange) (hq : SectionsEqualize a' b' q (jN ⁻¹ᵁ O)) :
    SectionsEqualize a b p O := by
  have hκ : IsOpenImmersion κ := MorphismProperty.of_isPullback h ‹_›
  have hV : q ⁻¹ᵁ jN ⁻¹ᵁ O = κ ⁻¹ᵁ p ⁻¹ᵁ O := congrArg (fun f : X' ⟶ Y => f ⁻¹ᵁ O) h.w
  have hrange : p ⁻¹ᵁ O ≤ κ.opensRange := by
    intro x hx
    obtain ⟨n, hn⟩ := hO hx
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback n x hn
    refine ⟨h.isoPullback.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd, hz]
  let k := κ.appLE (p ⁻¹ᵁ O) (q ⁻¹ᵁ jN ⁻¹ᵁ O) hV.le
  have hk : IsIso k := isIso_appLE κ hrange hV.le hV
  have hjN : IsIso (jN.app O) := jN.isIso_app O hO
  have hcomm : p.app O ≫ k = jN.app O ≫ q.app (jN ⁻¹ᵁ O) := by
    have h1 := κ.comp_appLE p O (q ⁻¹ᵁ jN ⁻¹ᵁ O) hV.le
    have h2 := q.comp_appLE jN O (q ⁻¹ᵁ jN ⁻¹ᵁ O) le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at h2
    exact h1.symm.trans ((appLE_congr_hom h.w.symm _ _).trans h2)
  have hcomm' : ∀ t, k (p.app O t) = q.app (jN ⁻¹ᵁ O) (jN.app O t) := fun t =>
    ConcreteCategory.congr_hom hcomm t
  have hkinj : Function.Injective k := (ConcreteCategory.bijective_of_isIso k).injective
  have hjNbij : Function.Bijective (jN.app O) := ConcreteCategory.bijective_of_isIso _
  refine ⟨fun t t' ht => ?_, fun s hs => ?_⟩
  · apply hjNbij.injective
    apply hq.1
    rw [← hcomm', ← hcomm', ht]
  · obtain ⟨t, ht⟩ := hq.2 (k s) (by
      intro V hVa hVb
      have hUa : V ≤ g ⁻¹ᵁ (a ⁻¹ᵁ p ⁻¹ᵁ O ⊓ b ⁻¹ᵁ p ⁻¹ᵁ O) := by
        have h1 : V ≤ (a' ≫ κ) ⁻¹ᵁ p ⁻¹ᵁ O := hVa.trans (a'.preimage_mono hV.le)
        have h2 : V ≤ (b' ≫ κ) ⁻¹ᵁ p ⁻¹ᵁ O := hVb.trans (b'.preimage_mono hV.le)
        rw [ha] at h1
        rw [hb] at h2
        exact le_inf h1 h2
      have h1 : a'.appLE (q ⁻¹ᵁ jN ⁻¹ᵁ O) V hVa (k s) =
          g.appLE _ V hUa (a.appLE (p ⁻¹ᵁ O) _ inf_le_left s) := by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
        exact ConcreteCategory.congr_hom (appLE_congr_hom ha _ _) s
      have h2 : b'.appLE (q ⁻¹ᵁ jN ⁻¹ᵁ O) V hVb (k s) =
          g.appLE _ V hUa (b.appLE (p ⁻¹ᵁ O) _ inf_le_right s) := by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
        exact ConcreteCategory.congr_hom (appLE_congr_hom hb _ _) s
      rw [h1, h2, hs])
    obtain ⟨t', rfl⟩ := hjNbij.surjective t
    exact ⟨t', hkinj (by rw [hcomm', ht])⟩

/-- The identification of sections is local on the target. -/
private theorem SectionsEqualize.of_cover {P X Y : Scheme.{u}} {a b : P ⟶ X} {p : X ⟶ Y}
    {I : Type u} (V : I → Y.Opens) (O : Y.Opens) (hV : ∀ i, V i ≤ O) (hcov : O ≤ ⨆ i, V i)
    (h : ∀ i (O' : Y.Opens), O' ≤ V i → SectionsEqualize a b p O') :
    SectionsEqualize a b p O := by
  have hnat : ∀ {O₁ O₂ : Y.Opens} (e : O₁ ≤ O₂) (t : Γ(Y, O₂)),
      p.app O₁ (Y.presheaf.map (homOfLE e).op t) =
        X.presheaf.map (homOfLE (p.preimage_mono e)).op (p.app O₂ t) := by
    intro O₁ O₂ e t
    exact ConcreteCategory.congr_hom (p.naturality (homOfLE e).op) t
  refine ⟨fun t t' ht => ?_, fun s hs => ?_⟩
  · refine Y.sheaf.eq_of_locally_eq' V O (fun i => homOfLE (hV i)) hcov t t' fun i => ?_
    apply (h i (V i) le_rfl).1
    change p.app (V i) (Y.presheaf.map (homOfLE (hV i)).op t) =
      p.app (V i) (Y.presheaf.map (homOfLE (hV i)).op t')
    rw [hnat, hnat, ht]
  · have hex : ∀ i, ∃ t : Γ(Y, V i), p.app (V i) t =
        X.presheaf.map (homOfLE (p.preimage_mono (hV i))).op s := by
      intro i
      refine (h i (V i) le_rfl).2 _ fun Z hZa hZb => ?_
      have h1 := hs Z (hZa.trans (a.preimage_mono (p.preimage_mono (hV i))))
        (hZb.trans (b.preimage_mono (p.preimage_mono (hV i))))
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE,
        Scheme.Hom.map_appLE]
      exact h1
    choose t ht using hex
    obtain ⟨t₀, ht₀, -⟩ := Y.sheaf.existsUnique_gluing' V O (fun i => homOfLE (hV i)) hcov t (by
      intro i j
      apply (h i (V i ⊓ V j) inf_le_left).1
      change p.app (V i ⊓ V j) (Y.presheaf.map (homOfLE inf_le_left).op (t i)) =
        p.app (V i ⊓ V j) (Y.presheaf.map (homOfLE inf_le_right).op (t j))
      rw [hnat, hnat, ht, ht, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl)
    refine ⟨t₀, X.sheaf.eq_of_locally_eq' (fun i => p ⁻¹ᵁ V i) (p ⁻¹ᵁ O)
      (fun i => homOfLE (p.preimage_mono (hV i))) ?_ _ _ fun i => ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov hx)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
    · change X.presheaf.map (homOfLE (p.preimage_mono (hV i))).op (p.app O t₀) =
        X.presheaf.map (homOfLE (p.preimage_mono (hV i))).op s
      rw [← hnat (hV i), ← ht i]
      exact congrArg (p.app (V i)) (ht₀ i)

/-- Let `p : W ⟶ Y` be an invariant morphism and `jN i : N i ⟶ Y` an open cover over `S`. If the
base change of `p` to each `N i` is an affine good quotient of a scheme with an action for which
the projection to `W` is equivariant, then `p` is an affine good quotient. -/
theorem affineGoodQuotient_of_openCover {S : Scheme.{u}} (G : Over S) [GrpObj G] {W Y : Over S}
    [ModObj G W] (p : W ⟶ Y) (hp : γ[G, W] ≫ p = snd G W ≫ p) {I : Type u} (P N : I → Over S)
    (act : ∀ i, ModObj G (P i)) (q : ∀ i, P i ⟶ N i)
    (hq : ∀ i, (act i).smul ≫ q i = snd G (P i) ≫ q i)
    (hgood : ∀ i, affineGoodQuotient G (P i) (N i) (act i) (q i) (hq i))
    (κ : ∀ i, P i ⟶ W) (hκ : ∀ i, let := act i; IsModHom G (κ i)) (jN : ∀ i, N i ⟶ Y)
    [∀ i, IsOpenImmersion (jN i).left] (hcov : ∀ z : Y.left, ∃ i c, (jN i).left c = z)
    (hpb : ∀ i, IsPullback (q i).left (κ i).left (jN i).left p.left) :
    affineGoodQuotient G W Y inferInstance p hp := by
  let 𝒰 : Y.left.OpenCover := Scheme.Cover.mkOfCovers I (fun i => (N i).left)
    (fun i => (jN i).left) hcov (fun _ => inferInstance)
  have hiso : ∀ i, pullback.snd p.left (jN i).left =
      ((hpb i).flip.isoPullback).inv ≫ (q i).left := fun i =>
    ((hpb i).flip.isoPullback_inv_snd).symm
  have hleft : (γ[G, W]).left ≫ p.left = (snd G W).left ≫ p.left := congrArg Over.Hom.left hp
  refine affineGoodQuotient_of_sectionwise G W Y p hleft ?_ ?_ fun O => ?_
  · have : IsZariskiLocalAtTarget @IsAffineHom.{u} :=
      @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
    have haff : ∀ i, IsAffineHom (pullback.snd p.left (jN i).left) := by
      intro i
      have := (hgood i).1
      rw [hiso]
      infer_instance
    exact IsZariskiLocalAtTarget.of_openCover 𝒰 haff
  · refine ⟨fun y => ?_⟩
    obtain ⟨i, c, rfl⟩ := hcov y
    have := (hgood i).2.1
    obtain ⟨z, rfl⟩ := (q i).left.surjective c
    refine ⟨(κ i).left z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, (hpb i).w]
  · have hmain : SectionsEqualize (γ[G, W]).left (snd G W).left p.left O := by
      refine SectionsEqualize.of_cover (fun i => O ⊓ (jN i).left.opensRange) O
        (fun i => inf_le_left) ?_ fun i O' hO' => ?_
      · intro y hy
        obtain ⟨i, c, hc⟩ := hcov y
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hy, c, hc⟩
      · let := act i
        have := hκ i
        have hinv : (γ[G, P i]).left ≫ (q i).left = (snd G (P i)).left ≫ (q i).left :=
          congrArg Over.Hom.left (hq i)
        have ha : (γ[G, P i]).left ≫ (κ i).left = (G ◁ κ i).left ≫ (γ[G, W]).left := by
          rw [← Over.comp_left, ← Over.comp_left, IsModHom.smul_hom]
          rfl
        have hb : (snd G (P i)).left ≫ (κ i).left = (G ◁ κ i).left ≫ (snd G W).left := by
          rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
        refine SectionsEqualize.of_isPullback (hpb i) ha hb (hO'.trans inf_le_right) ?_
        obtain ⟨h1, h2⟩ := affineGoodQuotient_sectionwise G (P i) (N i) (q i) hinv (hgood i)
          ((jN i).left ⁻¹ᵁ O')
        refine ⟨h1, fun s hs => h2 s ?_⟩
        rw [Scheme.Hom.app_eq_appLE]
        exact hs _ _ _
    refine ⟨hmain.1, fun s hs => hmain.2 s fun V hVa hVb => ?_⟩
    exact appLE_eq_of_app_eq hs hVa hVb

end HodgeAtoms
