module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import Hironaka.Resolution.Algebraic.Kol07.Thm36.RelativeDimensionConstancy
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.field_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.chart_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weighted_neighbourhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_chart

/-!
# Weighted étale coordinates near a closed point of a smooth variety

Near a closed point a smooth variety with an action of the multiplicative group and an affine good
quotient is the base change, along an étale morphism of the quotients, of an open subscheme of
affine space with an action by weights.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- A cartesian square over an open subset of the base restricts to a cartesian square over an open
immersion whose range is that subset. -/
private theorem isPullback_restrict_of_range_eq {V V₁ Q Q₁ Y QY : Scheme.{0}} {π : V ⟶ Q}
    {π₁ : V₁ ⟶ Q₁} {i : V ⟶ V₁} {j : Q ⟶ Q₁} [IsOpenImmersion j] (h : IsPullback i π π₁ j)
    {φ : V₁ ⟶ Y} {g : Q₁ ⟶ QY} {qY : Y ⟶ QY} (U : Q₁.Opens)
    (hU : Set.range j.base = (U : Set Q₁))
    (hP : IsPullback ((π₁ ⁻¹ᵁ U).ι ≫ φ) (π₁ ∣_ U) qY (U.ι ≫ g)) (hg : Etale (U.ι ≫ g)) :
    Etale (j ≫ g) ∧ IsPullback (i ≫ φ) π qY (j ≫ g) := by
  have hr : Set.range j.base ⊆ Set.range U.ι.base := by
    rw [hU, Scheme.Opens.range_ι]
  let e : Q ⟶ U.toScheme := IsOpenImmersion.lift U.ι j hr
  have he : e ≫ U.ι = j := IsOpenImmersion.lift_fac U.ι j hr
  have heo : IsOpenImmersion e := by
    have h1 : IsOpenImmersion (e ≫ U.ι) := he.symm ▸ inferInstance
    exact IsOpenImmersion.of_comp e U.ι
  have h1 : IsPullback (π₁ ⁻¹ᵁ U).ι (π₁ ∣_ U) π₁ U.ι := (isPullback_morphismRestrict π₁ U).flip
  have h2 : IsPullback i π π₁ (e ≫ U.ι) := he.symm ▸ h
  have h3 := (h2.of_right' h1).paste_horiz hP
  have h4 : h1.lift i (π ≫ e) (by rw [h2.w, Category.assoc]) ≫ (π₁ ⁻¹ᵁ U).ι ≫ φ = i ≫ φ := by
    rw [← Category.assoc, h1.lift_fst]
  have h5 : e ≫ U.ι ≫ g = j ≫ g := by rw [← Category.assoc, he]
  rw [← h5]
  exact ⟨inferInstance, h4 ▸ h3⟩

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- Let `W` be a smooth variety over `ℂ` with an action of `𝔾ₘ` and an affine good quotient `Q`,
and let `p` be a closed point. Over an affine open neighbourhood `QV` of the image of `p` in `Q` the
variety `W` is the base change, along an étale morphism `g₀` of the quotients, of the open subscheme
`Y₀` of affine space on which the coordinates indexed by a set `I` are invertible, with an action by
weights `w k`. Over the image of `p` there is a rational point `q` at which the coordinates outside
`I` vanish, and a point of `𝔾ₘ` which does not change the coordinates of `q` fixes `q`. -/
theorem exists_coordinate_chart (W Q : Over 𝐒) [IsIntegral W.left] [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom] [IsIntegral Q.left] [LocallyOfFiniteType Q.hom] [Smooth W.hom]
    [actW : ModObj 𝔾 W] (pi : W ⟶ Q) (hpi : actW.smul ≫ pi = snd 𝔾 W ≫ pi)
    (hgood : affineGoodQuotient 𝔾 W Q actW pi hpi) (p : W.left)
    (hp : IsClosed ({p} : Set W.left)) :
    ∃ (V QV : Over 𝐒) (_ : IsAffine V.left) (_ : IsIntegral V.left)
      (_ : LocallyOfFiniteType V.hom) (_ : IsAffine QV.left) (_ : IsIntegral QV.left)
      (_ : LocallyOfFiniteType QV.hom) (actV : ModObj 𝔾 V) (i : V ⟶ W) (j : QV ⟶ Q) (π : V ⟶ QV)
      (hπ : actV.smul ≫ π = snd 𝔾 V ≫ π) (q : 𝟙_ (Over 𝐒) ⟶ V) (n : ℕ)
      (z : Fin n → Γ(V.left, ⊤)) (w : Fin n → ℤ) (I : Set (Fin n)) (Y₀ QY₀ : Over 𝐒)
      (_ : IsAffine Y₀.left) (_ : IsAffine QY₀.left) (actY₀ : ModObj 𝔾 Y₀) (q₀ : Y₀ ⟶ QY₀)
      (_ : actY₀.smul ≫ q₀ = snd 𝔾 Y₀ ≫ q₀) (φ : V ⟶ Y₀) (g₀ : QV ⟶ QY₀)
      (zY : Fin n → Γ(Y₀.left, ⊤))
      (h : V.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))),
      affineGoodQuotient 𝔾 V QV actV π hπ ∧ IsModHom 𝔾 i ∧ IsOpenImmersion i.left ∧
      IsOpenImmersion j.left ∧ IsPullback i.left π.left pi.left j.left ∧ π ≫ j = i ≫ pi ∧
      (∀ s, j.left ((q ≫ π).left s) = pi.left p) ∧ (∀ k, IsWeightFunction ℂ V (w k) (z k)) ∧
      (∀ k, k ∉ I → q.left.appTop (z k) = 0) ∧
      (∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾,
        (∀ k, (q ≫ (TauCeti.translation V t).hom).left.appTop (z k) = q.left.appTop (z k)) →
          q ≫ (TauCeti.translation V t).hom = q) ∧
      Etale h ∧
      h ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = V.hom ∧
      (∀ k, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X k)) = z k) ∧ Etale g₀.left ∧
      IsPullback φ.left π.left q₀.left g₀.left ∧ (∀ k, φ.left.appTop (zY k) = z k) ∧
      (∀ k ∈ I, IsUnit (zY k)) ∧
      (∀ (V : Over 𝐒) [IsAffine V.left] (c : Fin n → Γ(V.left, ⊤)), (∀ k ∈ I, IsUnit (c k)) →
        ∃ f : V ⟶ Y₀, ∀ k, f.left.appTop (zY k) = c k) ∧
      (∀ (V : Over 𝐒) [IsAffine V.left] (f g : V ⟶ Y₀),
        (∀ k, f.left.appTop (zY k) = g.left.appTop (zY k)) → f = g) ∧
      ∀ k, IsWeightFunction ℂ Y₀ (w k) (zY k) := by
  have hS : Nonempty 𝐒 := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  -- A rational point over `p`, and an affine open neighbourhood of its image.
  obtain ⟨x, hx⟩ := exists_fieldPoint_of_mem_closedPoints ℂ W p (mem_closedPoints_iff.mpr hp)
  obtain ⟨v, -⟩ := exists_unit_to_fieldPoint (K := ℂ)
  have hxp : ∀ s, (v ≫ x).left s = p := fun s => by
    rw [← hx]
    exact congrArg x.left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  obtain ⟨O, hO, hpO, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := pi.left p) (U := ⊤) trivial
  obtain ⟨V₀, Q₀, a₁, a₂, a₃, b₁, b₂, b₃, act₀, i₀, j₀, π₀, hπ₀, p₀, hgood₀, hmod₀, oi₀, oj₀, -,
    hcomm₀, hpull₀, hp₀⟩ := exists_affine_restriction _ W Q pi hpi hgood O hO (v ≫ x) (by
      rintro _ ⟨s, rfl⟩
      exact (congrArg pi.left (hxp s)).symm ▸ hpO)
  -- Weighted étale coordinates near a point with closed orbit.
  obtain ⟨n, hn⟩ := Hironaka.Resolution.exists_smoothOfRelativeDimension_of_irreducibleSpace W.hom
  have hn₀ : SmoothOfRelativeDimension n V₀.hom := by
    have h1 : SmoothOfRelativeDimension (0 + n) (i₀.left ≫ W.hom) := inferInstance
    rwa [zero_add, Over.w i₀] at h1
  obtain ⟨V₁, Q₁, c₁, c₂, c₃, d₁, d₂, d₃, act₁, i₁, j₁, π₁, hπ₁, q₁, z, w, I, hgood₁, hmod₁, oi₁,
    oj₁, hcomm₁, hpull₁, hq, hz, hunit, hzero, hcase, hclosed, hstab, hetale⟩ :=
    exists_weighted_neighbourhood ℂ V₀ Q₀ π₀ hπ₀ hgood₀ n p₀
  obtain ⟨Y, e₁, sub, -, QY, e₂, -, -, actY, -, qY, hqY, -, φ₁, g₁, a, zY, jA, hqa, -, -, -, hget,
    hP, hφ, hzu, hlift, huniq, hzw, hjA, hjS, hjX⟩ := exists_affine_toric_chart V₁ Q₁ π₁ hπ₁ hgood₁
      q₁ n z w I hz hunit hcase hclosed hstab hetale
  -- Restrict to the principal open subset over which the square is cartesian.
  obtain ⟨V, QV, l₁, l₂, l₃, m₁, m₂, m₃, actV, i₂, j₂, π, hπ, q, hgoodV, hmod₂, oi₂, oj₂, hj₂,
    hcomm₂, hpull₂, hq₂⟩ := exists_affine_restriction _ V₁ Q₁ π₁ hπ₁ hgood₁ (Q₁.left.basicOpen a)
      ((isAffineOpen_top Q₁.left).basicOpen a) q₁ hqa
  obtain ⟨hg₀, hP₀⟩ := isPullback_restrict_of_range_eq hpull₂ (Q₁.left.basicOpen a) hj₂ hP hget
  have hφet : Etale (i₂.left ≫ φ₁.left) :=
    MorphismProperty.of_isPullback (P := @Etale) hP₀.flip hg₀
  have hmono : Mono i₂ := Over.mono_of_mono_left i₂
  have hval : ∀ b, q.left.appTop (i₂.left.appTop b) = q₁.left.appTop b := fun b => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, hq₂]
  have htr : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, q ≫ (TauCeti.translation V t).hom ≫ i₂ =
      q₁ ≫ (TauCeti.translation V₁ t).hom := fun t => by
    rw [TauCeti.translation_hom_comp, ← Category.assoc, hq₂]
  refine ⟨V, QV, l₁, l₂, l₃, m₁, m₂, m₃, actV, i₂ ≫ i₁ ≫ i₀, j₂ ≫ j₁ ≫ j₀, π, hπ, q, n,
    fun k => i₂.left.appTop (z k), w, I, Y.X, QY, e₁, e₂, actY, qY, hqY, i₂ ≫ φ₁, j₂ ≫ g₁, zY,
    (i₂.left ≫ φ₁.left) ≫ jA, hgoodV, inferInstance,
    inferInstanceAs (IsOpenImmersion (i₂.left ≫ i₁.left ≫ i₀.left)),
    inferInstanceAs (IsOpenImmersion (j₂.left ≫ j₁.left ≫ j₀.left)),
    hpull₂.paste_horiz (hpull₁.paste_horiz hpull₀), ?_, fun s => ?_, fun k => (hz k).pullback i₂,
    fun k hk => (hval _).trans (hzero k hk), fun t ht => ?_, inferInstance, ?_, fun k => ?_, hg₀, hP₀,
    fun k => ?_, hzu, hlift, huniq, hzw⟩
  · rw [← Category.assoc, hcomm₂, Category.assoc, ← Category.assoc π₁, hcomm₁, Category.assoc,
      Category.assoc, hcomm₀, Category.assoc]
  · have h1 : (q ≫ π) ≫ j₂ ≫ j₁ ≫ j₀ = (v ≫ x) ≫ pi := by
      calc (q ≫ π) ≫ j₂ ≫ j₁ ≫ j₀ = q ≫ (π ≫ j₂) ≫ j₁ ≫ j₀ := by simp only [Category.assoc]
        _ = (q ≫ i₂) ≫ π₁ ≫ j₁ ≫ j₀ := by rw [hcomm₂]; simp only [Category.assoc]
        _ = (q₁ ≫ π₁ ≫ j₁) ≫ j₀ := by rw [hq₂]; simp only [Category.assoc]
        _ = p₀ ≫ π₀ ≫ j₀ := by rw [hq, Category.assoc]
        _ = (v ≫ x) ≫ pi := by rw [hcomm₀, ← Category.assoc, hp₀]
    have h2 := congrArg (fun k : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Q => k.left s) h1
    exact h2.trans (congrArg pi.left (hxp s))
  · rw [← cancel_mono i₂, Category.assoc, htr, hq₂]
    refine hstab t fun k => ?_
    have h1 := ht k
    rw [hval, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left,
      Category.assoc, htr] at h1
    exact h1
  · rw [Category.assoc, hjS, Category.assoc, Over.w φ₁, Over.w i₂]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hjX, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, hφ]
  · rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hφ]

end HodgeAtoms
