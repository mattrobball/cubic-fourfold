module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.chamber_fan
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.chart_monoids
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.fan_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.subdivision_toric_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.torus_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.toric_proper
import TauCeti.Geometry.Toric.Algebraic.Fan.Over

/-!
# The quotient of a side of a chart is étale locally a toric morphism
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup TauCeti.Toric
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- An isomorphism of monoids gives an isomorphism of the spectra of their algebras. -/
private theorem isIso_specMap_mapDomain {A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    (e : A ≃+ B) : IsIso (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom ℂ e.toAddMonoidHom))) := by
  have h : IsIso (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ e.toAddMonoidHom)) :=
    inferInstanceAs (IsIso (AddMonoidAlgebra.mapDomainRingEquiv ℂ e).toCommRingCatIso.hom)
  infer_instance

/-- Pullback of a monomial along a change of monoids. -/
private theorem weightedSpecPullback_mapDomain_single {X : Scheme.{0}} {A B : Type}
    [AddCommMonoid A] [AddCommMonoid B] (f : A →+ B)
    (χ : X ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ B))) (a : A) :
    weightedSpecPullback (χ ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ f)))
      (AddMonoidAlgebra.single a 1) = weightedSpecPullback χ (AddMonoidAlgebra.single (f a) 1) := by
  rw [weightedSpecPullback_comp]
  refine congrArg (weightedSpecPullback χ) ?_
  exact (AddMonoidAlgebra.mapDomainRingHom_apply ℂ f _).trans AddMonoidAlgebra.mapDomain_single

/-- A cartesian square over the spectra of the algebras of two monoids stays cartesian when the
monoids are replaced by isomorphic ones. -/
private theorem isPullback_change_monoids {V QV : Scheme.{0}} {A A₀ B B₀ : Type} [AddCommMonoid A]
    [AddCommMonoid A₀] [AddCommMonoid B] [AddCommMonoid B₀] {π : V ⟶ QV} (j : B₀ →+ B)
    (j₀ : A₀ →+ A) (e : A ≃+ B) (e₀ : A₀ ≃+ B₀)
    (hc : j.comp e₀.toAddMonoidHom = e.toAddMonoidHom.comp j₀)
    {χ : V ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ B))}
    {κ₀ : QV ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ B₀))}
    (h : IsPullback χ π
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ j))) κ₀) :
    IsPullback
      (χ ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ e.toAddMonoidHom))) π
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ j₀)))
      (κ₀ ≫ Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom ℂ e₀.toAddMonoidHom))) := by
  have h1 := isIso_specMap_mapDomain e
  have h2 := isIso_specMap_mapDomain e₀
  refine h.paste_horiz (IsPullback.of_horiz_isIso ⟨?_⟩)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    ← AddMonoidAlgebra.mapDomainRingHom_comp, ← AddMonoidAlgebra.mapDomainRingHom_comp, hc]

/-- If a monoid of integral vectors has elements of positive and of negative weight, then all its
monomials are invertible at a point as soon as those of weight zero are. -/
private theorem forall_mem_basicOpen_iff {n : ℕ} {w : Fin n → ℤ} {S S₀ : AddSubmonoid (Fin n → ℤ)}
    (h₀ : S₀ ≤ S) (hS₀ : ∀ x ∈ S, x ∈ S₀ ↔ ∑ k, x k * w k = 0) {ε : ℤ}
    (hpos : ∃ x ∈ S, 0 < ε * ∑ k, x k * w k) (hneg : ∃ x ∈ S, ε * ∑ k, x k * w k < 0)
    {V : Scheme.{0}} (χ : V ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))) (v : V) :
    (∀ y : S₀, v ∈ V.basicOpen (weightedSpecPullback χ
      (AddMonoidAlgebra.single (AddSubmonoid.inclusion h₀ y) 1))) ↔
      ∀ x : S, v ∈ V.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1)) := by
  refine ⟨fun H x => ?_, fun H y => H _⟩
  let wt : (Fin n → ℤ) →+ ℤ :=
    { toFun := fun x => ∑ k, x k * w k
      map_zero' := Finset.sum_eq_zero fun k _ => zero_mul _
      map_add' := fun a b => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => add_mul _ _ _ }
  -- a multiple of `x` plus an element of the other sign has weight zero
  obtain ⟨u, hu⟩ : ∃ u : S, wt (x + u : S) = 0 := by
    have key : ∀ z : S, wt x * wt z < 0 → ∃ u : S, wt (x + u : S) = 0 := fun z hz => by
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (wt z).natAbs = d + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 fun h => by simp [h] at hz)
      refine ⟨d • x + (wt x).natAbs • z, ?_⟩
      have h1 : (x + (d • x + (wt x).natAbs • z) : S) =
          (wt z).natAbs • x + (wt x).natAbs • z := by
        rw [hd, succ_nsmul', add_assoc]
      have h2 : wt.comp S.subtype ((wt z).natAbs • x + (wt x).natAbs • z) =
          (wt z).natAbs • wt x + (wt x).natAbs • wt z := by
        rw [map_add, map_nsmul, map_nsmul]
        rfl
      rw [h1]
      refine h2.trans ?_
      rw [nsmul_eq_mul, nsmul_eq_mul, Int.natCast_natAbs, Int.natCast_natAbs]
      rcases mul_neg_iff.1 hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [abs_of_neg h3, abs_of_pos h2]
        ring
      · rw [abs_of_pos h3, abs_of_neg h2]
        ring
    obtain ⟨a, haS, ha⟩ := hpos
    obtain ⟨b, hbS, hb⟩ := hneg
    change 0 < ε * wt a at ha
    change ε * wt b < 0 at hb
    rcases lt_trichotomy (wt x) 0 with hx | hx | hx
    · rcases lt_trichotomy ε 0 with h | h | h
      · exact key ⟨b, hbS⟩ (mul_neg_of_neg_of_pos hx (pos_of_mul_neg_right hb h.le))
      · simp [h] at ha
      · exact key ⟨a, haS⟩ (mul_neg_of_neg_of_pos hx (pos_of_mul_pos_right ha h.le))
    · exact ⟨0, by rw [add_zero, hx]⟩
    · rcases lt_trichotomy ε 0 with h | h | h
      · exact key ⟨a, haS⟩ (mul_neg_of_pos_of_neg hx (neg_of_mul_pos_right ha h.le))
      · simp [h] at ha
      · exact key ⟨b, hbS⟩ (mul_neg_of_pos_of_neg hx (neg_of_mul_neg_right hb h.le))
  have h1 := H ⟨(x + u : S), (hS₀ _ (x + u).2).2 hu⟩
  have h2 : weightedSpecPullback χ (AddMonoidAlgebra.single (x + u) 1) =
      weightedSpecPullback χ (AddMonoidAlgebra.single x 1) *
        weightedSpecPullback χ (AddMonoidAlgebra.single u 1) := by
    rw [← weightedSpecPullback_mul]
    refine congrArg (weightedSpecPullback χ) ?_
    exact ((AddMonoidAlgebra.single_mul_single _ _ _ _).trans (by rw [one_mul])).symm
  have h3 : v ∈ V.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single (x + u) 1)) := h1
  rw [h2, Scheme.basicOpen_mul] at h3
  exact h3.1

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- The toric scheme of a cone, with the coordinates of its dual semigroup, over `ℂ`. -/
private theorem affineToricChartι_ofCone_comp_over {N E : Type} [AddCommGroup N] [AddCommGroup E]
    [Module ℝ E] {l : N →+ E} (hl : IsIntegralLattice l) {σ : PointedCone ℝ E}
    (hσ : IsToricCone l σ) :
    ((affineToricSchemeIsoAddMonoidAlgebraSpec hl σ).inv.left ≫
      (Fan.ofCone hl hσ).affineToricChartι ⟨σ, (Fan.mem_ofCone_cones hl hσ).2 (.refl σ)⟩) ≫
        ((Fan.ofCone hl hσ).algebraicRealization ↘ 𝐒) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ (dualSemigroup hl σ)))) := by
  rw [Category.assoc, comp_over]
  exact Over.w (affineToricSchemeIsoAddMonoidAlgebraSpec hl σ).inv

/-- Let the affine scheme `V` over `QV`, with an action of `𝔾ₘ`, be the base change along an étale
morphism `κ₀` of the spectrum of the algebra of a monoid `S` of integral vectors over that of its
submonoid `S₀` of weight zero, where the monomial of `x` has weight `∑ i, x i * w i`. Let `V'` be
the union of the loci in `V` where a monomial with weight of the sign of `ε` is invertible, and let
`P` be a good quotient of `V'`, separated over `QV`, such that these loci are preimages of affine
opens. Then `P` over `QV` is the base change along an étale morphism `κ` of a toric morphism of
toric varieties which is proper and an isomorphism over the torus `O`, and the points of `V` over `O` are
those where all monomials are invertible. The target is isomorphic to the spectrum of the algebra of
`S₀`, compatibly with `κ₀` and `κ`, and `O` is the locus where all monomials are invertible. -/
theorem exists_toric_square_of_chart {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ t : ℂˣ, (∀ k, t ^ w k = 1) → t = 1) {S S₀ : AddSubmonoid (Fin n → ℤ)}
    (L : Finset (Fin n → ℤ)) (hL : ∀ x, x ∈ S ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i)
    (hgen : ∀ x, ∃ a ∈ S, a + x ∈ S) (h₀ : S₀ ≤ S)
    (hS₀ : ∀ x ∈ S, x ∈ S₀ ↔ ∑ k, x k * w k = 0) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hpos : ∃ x ∈ S, 0 < ε * ∑ k, x k * w k) (hneg : ∃ x ∈ S, ε * ∑ k, x k * w k < 0)
    (V QV V' P : Over 𝐒) [IsAffine V.left] [IsAffine QV.left] [IsIntegral P.left]
    [ModObj 𝔾 V] [actV' : ModObj 𝔾 V'] (π : V ⟶ QV) (p : V' ⟶ P)
    (hp : actV'.smul ≫ p = snd 𝔾 V' ≫ p) (hgood : affineGoodQuotient 𝔾 V' P actV' p hp)
    (i : V' ⟶ V) [IsModHom 𝔾 i] [IsOpenImmersion i.left] (a : P ⟶ QV) [IsSeparated a.left]
    (hpa : p ≫ a = i ≫ π) (χ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
    (κ₀ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))) [Etale κ₀]
    (hκ₀ : κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S₀))) = QV.hom)
    (hsq : IsPullback χ π.left (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom ℂ (AddSubmonoid.inclusion h₀)))) κ₀)
    (hχ : ∀ x : S, IsWeightFunction ℂ V (∑ k, (x : Fin n → ℤ) k * w k)
      (weightedSpecPullback χ (AddMonoidAlgebra.single x 1)))
    (hi : i.left.opensRange = ⨆ s : {s : S // 0 < ε * ∑ k, (s : Fin n → ℤ) k * w k},
      V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single s.1 1)))
    (hD : ∀ s : S, 0 < ε * ∑ k, (s : Fin n → ℤ) k * w k → ∃ D : P.left.Opens, IsAffineOpen D ∧
      p.left ⁻¹ᵁ D =
        i.left ⁻¹ᵁ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single s 1))) :
    ∃ (Y₁ Y₂ : ToricVarietyOver 𝐒) (τ : Y₁.X ⟶ Y₂.X) (O : Y₂.X.left.Opens)
      (θ : P.left ⟶ Y₁.X.left) (κ : QV.left ⟶ Y₂.X.left),
      @IsToricMorphism Y₁.toComplex Y₂.toComplex τ ∧
      (O : Set Y₂.X.left) = Set.range Y₂.embedding.left ∧ IsIso (τ.left ∣_ O) ∧
      (∀ y, y ∈ Set.range Y₁.embedding.left ↔ τ.left y ∈ O) ∧
      IsProper τ.left ∧ IsPullback θ a.left τ.left κ ∧ Etale κ ∧ κ ≫ Y₂.X.hom = QV.hom ∧
      (∀ v, κ (π.left v) ∈ O ↔
        ∀ x : S, v ∈ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) ∧
      ∃ e : Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀)) ⟶ Y₂.X.left, IsIso e ∧ κ₀ ≫ e = κ ∧
        ∀ y, e y ∈ O ↔ ∀ x : S₀, y ∈ (Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))).basicOpen
          (weightedSpecPullback (𝟙 _) (AddMonoidAlgebra.single x 1)) := by
  have hε₀ : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  obtain ⟨r, E, J, hJ, h, v, hE, hne, hES⟩ := exists_signed_weight_coordinates w hw S L hL hε
  have hl := isIntegralLattice_intCast_compLeft (Fin r)
  obtain ⟨P', j₀, e, e₀, hP', hj₀, he, hc⟩ := exists_chart_monoid_equivs h₀ hS₀ hε₀ hl E h v hE hES
  have hwt : ∀ x : P', ∑ k, (e x : Fin n → ℤ) k * w k =
      ε * (x : ℤ × ((Fin r → ℤ) →+ ℤ)).1 := fun x => by
    rw [he, hE]
  have hwt' : ∀ x : P', ε * ∑ k, (e x : Fin n → ℤ) k * w k =
      (x : ℤ × ((Fin r → ℤ) →+ ℤ)).1 := fun x => by
    rw [hwt, ← mul_assoc, hεε, one_mul]
  have hgen' : ∀ x, ∃ a : ℤ × ((Fin r → ℤ) →+ ℤ), (∀ j, 0 ≤ a.1 * h j + a.2 (v j)) ∧
      ∀ j, 0 ≤ (a + x).1 * h j + (a + x).2 (v j) := fun x => by
    obtain ⟨b, hb, hbx⟩ := hgen (E x)
    refine ⟨E.symm b, (hES _).1 (by rwa [E.apply_symm_apply]), (hES _).1 ?_⟩
    rwa [map_add, E.apply_symm_apply]
  have hplus : ∃ a : ℤ × ((Fin r → ℤ) →+ ℤ), 0 < a.1 ∧ ∀ j, 0 ≤ a.1 * h j + a.2 (v j) := by
    obtain ⟨x, hx, hx'⟩ := hpos
    refine ⟨e.symm ⟨x, hx⟩, ?_, (hP' _).1 (e.symm ⟨x, hx⟩).2⟩
    rwa [← hwt', e.apply_symm_apply]
  have hminus : ∃ a : ℤ × ((Fin r → ℤ) →+ ℤ), a.1 < 0 ∧ ∀ j, 0 ≤ a.1 * h j + a.2 (v j) := by
    obtain ⟨x, hx, hx'⟩ := hneg
    refine ⟨e.symm ⟨x, hx⟩, ?_, (hP' _).1 (e.symm ⟨x, hx⟩).2⟩
    rwa [← hwt', e.apply_symm_apply]
  obtain ⟨hσ, Φ, hsub, hΦ⟩ := exists_chamberFan hl hgen' hplus hminus hne
  have hΦ₀ : Nonempty Φ.cones := by
    obtain ⟨s, hs⟩ := hplus
    exact ⟨⟨_, (hΦ _).2 ⟨s, hs.1, hs.2, rfl⟩⟩⟩
  have hΨ₀ : Nonempty (Fan.ofCone hl hσ).cones := ⟨⟨_, (Fan.mem_ofCone_cones hl hσ).2 (.refl _)⟩⟩
  have hsq' := isPullback_change_monoids _ j₀ e e₀ hc hsq
  have hmon : ∀ x : P', weightedSpecPullback (χ ≫ Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom ℂ e.toAddMonoidHom))) (AddMonoidAlgebra.single x 1) =
        weightedSpecPullback χ (AddMonoidAlgebra.single (e x) 1) :=
    weightedSpecPullback_mapDomain_single e.toAddMonoidHom χ
  obtain ⟨θ', hθ', -⟩ := exists_isPullback_chamberFan hl h v P' hP' hσ Φ hsub hΦ j₀ hj₀ ε hε₀
    V QV V' P π p hp hgood i a hpa _ _ hsq'
    (fun x => by
      rw [hmon, ← hwt]
      exact hχ (e x))
    (by
      rw [hi]
      refine ((e.toEquiv.subtypeEquiv fun s => ?_).iSup_congr fun s => ?_).symm
      · exact (iff_of_eq (congrArg (0 < ·) (hwt' s))).symm
      · exact congrArg V.left.basicOpen (hmon s.1).symm)
    (fun s hs => by
      rw [hmon]
      exact hD (e s) (by rwa [hwt']))
  obtain ⟨Y₁, Y₂, θ₁, θ₂, τ, O, hτ, hτθ, hO, hiso, hpre, hOθ⟩ :=
    exists_toricMorphism_of_isSubdivision hsub hΦ₀ hΨ₀
      ((addMonoidHomLequivInt ℤ).trans (((Pi.basisFun ℤ (Fin r)).constr ℤ).symm.trans
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).symm)).toAddEquiv
  let a₁ : Φ.algebraicRealization ⟶ Y₁.X.left := θ₁.inv.left
  let a₂ : (Fan.ofCone hl hσ).algebraicRealization ⟶ Y₂.X.left := θ₂.inv.left
  have ha₁ : IsIso a₁ := inferInstanceAs (IsIso θ₁.inv.left)
  have ha₂ : IsIso a₂ := inferInstanceAs (IsIso θ₂.inv.left)
  have h3 : a₁ ≫ τ.left = hsub.toFanHom.algebraicMap ≫ a₂ := by
    have h4 : θ₁.inv ≫ τ = hsub.toFanHom.algebraicMap.asOver 𝐒 ≫ θ₂.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hτθ, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact congrArg CommaMorphism.left h4
  have ha₂S : a₂ ≫ Y₂.X.hom = ((Fan.ofCone hl hσ).algebraicRealization ↘ 𝐒) := Over.w θ₂.inv
  have ha₂θ : ∀ x, θ₂.hom.left (a₂ x) = x := fun x => by
    exact congrArg (fun f : (Fan.ofCone hl hσ).algebraicRealization ⟶
      (Fan.ofCone hl hσ).algebraicRealization => f x) (congrArg Over.Hom.left θ₂.inv_hom_id)
  have hi₀ := isIso_specMap_mapDomain e₀
  have hprop : IsProper τ.left := by
    have h5 := isProper_toFanHom_algebraicMap hsub
    have h6 : τ.left = inv a₁ ≫ hsub.toFanHom.algebraicMap ≫ a₂ := by
      rw [← h3, IsIso.inv_hom_id_assoc]
    rw [h6]
    infer_instance
  refine ⟨Y₁, Y₂, τ, O, θ' ≫ a₁, _ ≫ a₂, hτ, hO, hiso, hpre, hprop,
    hθ'.paste_horiz (IsPullback.of_horiz_isIso ⟨h3⟩), inferInstance, ?_, fun x => ?_,
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ e₀.toAddMonoidHom)) ≫
      ((affineToricSchemeIsoAddMonoidAlgebraSpec hl _).inv.left ≫
        (Fan.ofCone hl hσ).affineToricChartι ⟨_, (Fan.mem_ofCone_cones hl hσ).2 (.refl _)⟩) ≫ a₂,
    inferInstance, by simp only [Category.assoc], fun y => ?_⟩
  · rw [Category.assoc, ha₂S, Category.assoc, affineToricChartι_ofCone_comp_over hl hσ,
      Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      AddMonoidAlgebra.mapDomainRingHom_comp_algebraMap]
    exact hκ₀
  · rw [hOθ, Scheme.Hom.comp_apply, ha₂θ]
    refine (mem_range_denseTorusι_ofCone_iff hl hσ hΨ₀ _ _).trans ?_
    refine Iff.trans ?_ (forall_mem_basicOpen_iff h₀ hS₀ hpos hneg χ x)
    refine e₀.toEquiv.forall_congr fun m => ?_
    have h5 : weightedSpecPullback χ
        (AddMonoidAlgebra.single (AddSubmonoid.inclusion h₀ (e₀ m)) 1) = π.left.appTop
          (weightedSpecPullback (κ₀ ≫ Spec.map (CommRingCat.ofHom
            (AddMonoidAlgebra.mapDomainRingHom ℂ e₀.toAddMonoidHom)))
              (AddMonoidAlgebra.single m 1)) := by
      rw [weightedSpecPullback_mapDomain_single e₀.toAddMonoidHom κ₀ m,
        ← weightedSpecPullback_precomp, ← hsq.w, weightedSpecPullback_mapDomain_single]
      rfl
    refine Iff.trans ?_ (iff_of_eq (congrArg (fun s => x ∈ V.left.basicOpen s) h5)).symm
    rw [← Scheme.preimage_basicOpen_top]
    rfl
  · rw [hOθ, ← Category.assoc, Scheme.Hom.comp_apply, ha₂θ]
    refine (mem_range_denseTorusι_ofCone_iff hl hσ hΨ₀ _ _).trans ?_
    refine e₀.toEquiv.forall_congr fun m => iff_of_eq (congrArg (y ∈ Scheme.basicOpen _ ·) ?_)
    exact (congrArg (weightedSpecPullback · _) (Category.id_comp _).symm).trans
      (weightedSpecPullback_mapDomain_single e₀.toAddMonoidHom (𝟙 _) m)

end HodgeAtoms
