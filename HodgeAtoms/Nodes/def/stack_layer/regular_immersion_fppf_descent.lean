module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion.stalk_regular_sequence_spreads_out
import StacksFrontier.RingTheory.Koszul.Descent
import StacksFrontier.RingTheory.Dualizing.UpperShriek.CompleteIntersectionLocal
import StacksFrontier.RingTheory.Regular.Ideal
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import Hironaka.Scheme.BlowUp.InverseImage
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.KrullDimension.Regular

/-! # Regular immersions of codimension `d` under flat pullback and fppf descent -/

public section

open CategoryTheory AlgebraicGeometry RingTheory.Sequence IsLocalRing

namespace HodgeAtoms

universe u

/-- Two regular sequences generating the same ideal of a Noetherian local ring have the same
length. -/
private theorem length_eq_of_isRegular {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {a b : List R} (ha : IsRegular R a) (hb : IsRegular R b)
    (h : Ideal.ofList a = Ideal.ofList b) : a.length = b.length := by
  have h₁ := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular a ha
  have h₂ := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular b hb
  rw [← h] at h₂
  have hne : Ideal.ofList a ≠ ⊤ := fun htop =>
    ha.top_ne_smul (by rw [htop, smul_eq_mul, Ideal.mul_top])
  have : Nontrivial (R ⧸ Ideal.ofList a) := Ideal.Quotient.nontrivial_iff.2 hne
  have : IsLocalRing (R ⧸ Ideal.ofList a) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.ofList a)) Ideal.Quotient.mk_surjective
  have hbot : ringKrullDim (R ⧸ Ideal.ofList a) ≠ ⊥ := ringKrullDim_ne_bot
  have htop : ringKrullDim (R ⧸ Ideal.ofList a) ≠ ⊤ := ringKrullDim_lt_top.ne
  obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.1 hbot
  have hx' : x ≠ ⊤ := fun hc => htop (by rw [← hx, hc]; rfl)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hx'
  have h₃ := h₁.trans h₂.symm
  rw [← hx, ← hn] at h₃
  have h₄ : n + a.length = n + b.length := by exact_mod_cast h₃
  omega

/-- A regular sequence stays regular along a flat map of rings, if it generates a proper ideal
there. -/
private theorem isRegular_map_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] {rs : List R} (hrs : IsRegular R rs)
    (hne : Ideal.ofList (rs.map (algebraMap R S)) ≠ ⊤) :
    IsRegular S (rs.map (algebraMap R S)) := by
  refine ⟨hrs.toIsWeaklyRegular.of_flat, fun h => hne ?_⟩
  rw [smul_eq_mul, Ideal.mul_top] at h
  exact h.symm

/-- Regular generators of an ideal descend along a flat local homomorphism of Noetherian local
rings, with the same number of generators. -/
private theorem exists_isRegular_of_flat_local {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
    (φ : A →+* B) [IsLocalHom φ] (hφ : φ.Flat) (J : Ideal A) {rs : List B}
    (hrs : IsRegular B rs) (hspan : J.map φ = Ideal.ofList rs) :
    ∃ a : List A, IsRegular A a ∧ Ideal.ofList a = J ∧ a.length = rs.length := by
  have hne : J.map φ ≠ ⊤ := fun htop =>
    hrs.top_ne_smul (by rw [← hspan, htop, smul_eq_mul, Ideal.mul_top])
  have hJ : J ≤ maximalIdeal A :=
    le_maximalIdeal fun htop => hne (by rw [htop, Ideal.map_top])
  algebraize [φ]
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hff : φ.FaithfullyFlat := this
  have hreg : Stacks.Ideal.IsRegular (J.map φ) := by
    intro p hp
    have h1 : (1 : B) ∉ p.asIdeal := p.asIdeal.ne_top_iff_one.1 p.isPrime.ne_top
    let e : B ≃ₐ[B] Localization.Away (1 : B) := IsLocalization.atOne B _
    have he : ∀ b : B, algebraMap B (Localization.Away (1 : B)) b = e b :=
      fun b => (e.commutes b).symm
    have hl : List.ofFn (fun i : Fin rs.length => algebraMap B (Localization.Away (1 : B))
        (rs.get i)) = rs.map (algebraMap B (Localization.Away (1 : B))) := by
      conv_rhs => rw [← List.ofFn_get rs]
      rw [List.map_ofFn]
      rfl
    refine ⟨1, h1, rs.length, fun i => algebraMap B _ (rs.get i), ?_, ?_⟩
    · rw [hl, show (algebraMap B (Localization.Away (1 : B))) = (e : B →+* _) from
        RingHom.ext he]
      exact hrs.map_of_bijective e.bijective
    · rw [hspan, Ideal.map_ofList, ← hl]
      unfold Ideal.ofList
      congr 1
      ext z
      exact List.mem_ofFn
  have hK : Stacks.Ideal.IsKoszulRegular J :=
    (Stacks.Koszul.regular_ideals_of_faithfullyFlat φ hff J).1 hreg.isKoszulRegular
  obtain ⟨g, hg, n, xs, hxs, hxspan⟩ :=
    Stacks.Dualizing.LocalCompleteIntersection.exists_away_regular_generators_of_isKoszulRegular
      J hK (maximalIdeal A) hJ
  have hu : IsUnit g := notMem_maximalIdeal.1 hg
  let e : A ≃ₐ[A] Localization.Away g := IsLocalization.atUnit A _ g hu
  have ha : IsRegular A ((List.ofFn xs).map (e.symm : Localization.Away g →+* A)) :=
    hxs.map_of_bijective e.symm.bijective
  have haspan : Ideal.ofList ((List.ofFn xs).map (e.symm : Localization.Away g →+* A)) = J := by
    have h₁ : Ideal.ofList (List.ofFn xs) = J.map (algebraMap A (Localization.Away g)) := by
      rw [hxspan]
      unfold Ideal.ofList
      congr 1
      ext z
      exact List.mem_ofFn
    rw [← Ideal.map_ofList, h₁, Ideal.map_map]
    have h₂ : (e.symm : Localization.Away g →+* A).comp
        (algebraMap A (Localization.Away g)) = RingHom.id A :=
      RingHom.ext fun a => e.symm.commutes a
    rw [h₂, Ideal.map_id]
  refine ⟨_, ha, haspan, ?_⟩
  have hmap : Ideal.ofList (((List.ofFn xs).map (e.symm : Localization.Away g →+* A)).map
      (algebraMap A B)) = Ideal.ofList rs := by
    rw [← Ideal.map_ofList, haspan]
    exact hspan
  have hb := isRegular_map_of_flat (S := B) ha (by
    rw [hmap, ← hspan]
    exact hne)
  have hlen := length_eq_of_isRegular hb hrs hmap
  rwa [List.length_map] at hlen

/-- An ideal sheaf which is regular of codimension `d` stays so after pullback along a flat
morphism of schemes. -/
@[blueprint "regular_immersion_flat_pullback"]
theorem isLocallyRegular_comap_of_flat {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g]
    (I : Y.IdealSheafData) (d : ℕ) (h : I.IsLocallyRegular d) :
    (I.comap g).IsLocallyRegular d := by
  rw [Scheme.IdealSheafData.isLocallyRegular_iff]
  intro x hx
  have hgx : g x ∈ I.support := by
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨U, hxU, rs, hlen, hreg, hU⟩ := Scheme.IdealSheafData.isLocallyRegular_iff.1 h (g x) hgx
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ g ⁻¹ᵁ U.1 from hxU)
  have hid : (I.comap g).ideal ⟨W, hW⟩ = Ideal.ofList (rs.map (g.appLE U.1 W hWU).hom) := by
    rw [Stacks.IdealSheaf.ideal_comap_appLE I g U ⟨W, hW⟩ hWU, hU, Ideal.map_ofList]
  have hne : Ideal.ofList (rs.map (g.appLE U.1 W hWU).hom) ≠ ⊤ := by
    intro htop
    have hz := ((I.comap g).mem_support_iff_of_mem (U := ⟨W, hW⟩) hxW).1 hx
    rw [Scheme.mem_zeroLocus_iff] at hz
    refine hz 1 ?_ ((X.mem_basicOpen 1 x hxW).2 (by rw [map_one]; exact isUnit_one))
    rw [hid, htop]
    trivial
  refine ⟨⟨W, hW⟩, hxW, _, (List.length_map _).trans hlen, ?_, hid⟩
  algebraize [(g.appLE U.1 W hWU).hom]
  have : Module.Flat Γ(Y, U.1) Γ(X, W) := g.flat_appLE U.2 hW hWU
  exact isRegular_map_of_flat (S := Γ(X, W)) hreg hne

/-- On a locally Noetherian scheme, being regular of codimension `d` is fppf local for ideal
sheaves. -/
@[blueprint "regular_immersion_fppf_descent"]
theorem isLocallyRegular_of_comap_of_flat {V P : Scheme.{u}} (v : V ⟶ P) [Flat v]
    [LocallyOfFinitePresentation v] [Surjective v] [IsLocallyNoetherian P]
    (I : P.IdealSheafData) (d : ℕ) (h : (I.comap v).IsLocallyRegular d) :
    I.IsLocallyRegular d := by
  rw [Scheme.IdealSheafData.isLocallyRegular_iff]
  intro y hy
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian v
  obtain ⟨z, rfl⟩ : y ∈ Set.range I.subschemeι := by
    rw [I.range_subschemeι]
    exact hy
  obtain ⟨A, hA, hyA, -⟩ := exists_isAffineOpen_mem_and_subset
    (show I.subschemeι z ∈ (⊤ : P.Opens) from trivial)
  have key : ∃ a : List (P.presheaf.stalk (I.subschemeι z)),
      IsRegular (P.presheaf.stalk (I.subschemeι z)) a ∧
      Ideal.ofList a = (I.ideal ⟨A, hA⟩).map (P.presheaf.germ A _ hyA).hom ∧
      a.length = d := by
    obtain ⟨x, hx⟩ := v.surjective (I.subschemeι z)
    revert hyA hy
    rw [← hx]
    intro hy hyA
    have hxs : x ∈ (I.comap v).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hy
    obtain ⟨W, hxW, hWA, rs, hlen, hreg, hW⟩ := h.exists_le hxs (V := v ⁻¹ᵁ A) hyA
    let b := rs.map (V.presheaf.germ W x hxW).hom
    have hbspan : ((I.comap v).ideal W).map (V.presheaf.germ W x hxW).hom = Ideal.ofList b := by
      rw [hW, Ideal.map_ofList]
    have hble : Ideal.ofList b ≤ maximalIdeal (V.presheaf.stalk x) := by
      rw [← hbspan, Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hz := ((I.comap v).mem_support_iff_of_mem hxW).1 hxs
      rw [Scheme.mem_zeroLocus_iff] at hz
      exact hz f hf ((V.mem_basicOpen f x hxW).2 hu)
    have hb : IsRegular (V.presheaf.stalk x) b := by
      let := V.presheaf.algebra_section_stalk ⟨x, hxW⟩
      have := W.2.isLocalization_stalk ⟨x, hxW⟩
      have : Module.Flat Γ(V, W) (V.presheaf.stalk x) :=
        IsLocalization.flat _ (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl
      exact isRegular_map_of_flat (S := V.presheaf.stalk x) hreg
        (fun htop => (maximalIdeal.isMaximal (V.presheaf.stalk x)).ne_top
          (top_le_iff.1 (htop ▸ hble)))
    have hspan : ((I.ideal ⟨A, hA⟩).map (P.presheaf.germ A (v x) hyA).hom).map
        (v.stalkMap x).hom = Ideal.ofList b := by
      rw [← hbspan]
      exact (Scheme.IdealSheafData.map_germ_ideal_comap I v x ⟨A, hA⟩ W hxW hWA).symm
    obtain ⟨a, ha, haspan, halen⟩ := exists_isRegular_of_flat_local (v.stalkMap x).hom
      (Flat.stalkMap v x) _ hb hspan
    exact ⟨a, ha, haspan, halen.trans ((List.length_map _).trans hlen)⟩
  obtain ⟨a, ha, haspan, halen⟩ := key
  have hof : ∀ {R : Type u} [CommRing R] {n : ℕ} (f : Fin n → R),
      Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) := by
    intro R _ n f
    unfold Ideal.ofList
    congr 1
    ext r
    exact List.mem_ofFn
  have hgen : Ideal.span (Set.range a.get) = RingHom.ker (I.subschemeι.stalkMap z).hom := by
    rw [← hof a.get, List.ofFn_get, haspan, ker_stalkMap_of_isClosedImmersion,
      I.ker_subschemeι, I.stalkIdeal_eq_map_germ ⟨A, hA⟩ hyA]
  obtain ⟨U, hU, hzU, s, hs, hsspan⟩ := stalk_regular_sequence_spreads_out I.subschemeι z
    a.length a.get (by rwa [List.ofFn_get]) hgen
  refine ⟨⟨U, hU⟩, hzU, List.ofFn s, by rw [List.length_ofFn, halen], hs, ?_⟩
  rw [hof, hsspan, I.ker_subschemeι]

/-- Descend a sequence from a single flat lift, allowing the image point to be
specified by an equality, as in an étale neighbourhood. -/
theorem exists_isRegular_of_flat_stalk {V P : Scheme.{u}} [IsLocallyNoetherian P]
    [IsLocallyNoetherian V] (v : V ⟶ P) [Flat v] (x : V) (y : P) (hxy : v x = y)
    (J : ∀ p : P, Ideal (P.presheaf.stalk p)) (d : ℕ)
    (h : ∃ b : List (V.presheaf.stalk x), b.length = d ∧
      (J (v x)).map (v.stalkMap x).hom = Ideal.ofList b ∧ IsRegular (V.presheaf.stalk x) b) :
    ∃ a : List (P.presheaf.stalk y), a.length = d ∧ Ideal.ofList a = J y ∧
      IsRegular (P.presheaf.stalk y) a := by
  subst y
  obtain ⟨b, hb, he, hr⟩ := h
  obtain ⟨a, ha, hs, hl⟩ := exists_isRegular_of_flat_local (v.stalkMap x).hom
    (Flat.stalkMap v x) _ hr he
  exact ⟨a, hl.trans hb, hs, ha⟩

end HodgeAtoms
