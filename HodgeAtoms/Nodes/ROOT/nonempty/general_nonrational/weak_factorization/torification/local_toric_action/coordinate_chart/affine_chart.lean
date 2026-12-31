module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.induced_quotient_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.cartesian_over_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.closed_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.etale_coordinates

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- Restriction of an action along a homomorphism, on points. -/
private theorem scalarRestriction_smul_apply {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A B X : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f] [act : ModObj B X] {T : C}
    (g : T ⟶ A) (x : T ⟶ X) :
    (let := Mod.scalarRestriction f X; g • x) = (g ≫ f) • x := by
  change lift g x ≫ (f ▷ X ≫ γ[B, X]) = lift (g ≫ f) x ≫ γ[B, X]
  rw [← Category.assoc, lift_whiskerRight]

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

private theorem exists_read (C : Type) [CommRing C] (s : Γ(Spec (CommRingCat.of C), ⊤)) :
    ∃ c, s = (Scheme.ΓSpecIso (CommRingCat.of C)).inv c :=
  ⟨(Scheme.ΓSpecIso (CommRingCat.of C)).hom s,
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of C)).hom_inv_id s).symm⟩

private theorem isAffine_tensor_left (V : Over 𝐒) [IsAffine V.left] : IsAffine (𝔾 ⊗ V).left := by
  have hIsG : IsAffine (multiplicativeGroupScheme ℂ).X.left :=
    IsAffine.of_isIso (eqToHom (groupScheme_X_left ℂ multiplicativeCharacterGroup))
  exact inferInstanceAs (IsAffine (pullback (multiplicativeGroupScheme ℂ).X.hom V.hom))

/-- For an affine source, equivariance may be checked on points with values in `ℂ`-algebras. -/
private theorem isModHom_of_points (V X : Over 𝐒) [IsAffine V.left] [ModObj 𝔾 V] [ModObj 𝔾 X]
    (f : V ⟶ X)
    (H : ∀ (C : Type) [CommRing C] [Algebra ℂ C]
      (t : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ 𝔾) (v : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ V),
      (t • v) ≫ f = t • (v ≫ f)) : IsModHom 𝔾 f := by
  have := isAffine_tensor_left V
  obtain ⟨C, _, _, ⟨e⟩⟩ := exists_specOver_iso ℂ (𝔾 ⊗ V)
  refine ⟨?_⟩
  rw [← cancel_epi e.hom]
  have h := H C (e.hom ≫ fst 𝔾 V) (e.hom ≫ snd 𝔾 V)
  change (lift (e.hom ≫ fst 𝔾 V) (e.hom ≫ snd 𝔾 V) ≫ γ[𝔾, V]) ≫ f =
    lift (e.hom ≫ fst 𝔾 V) ((e.hom ≫ snd 𝔾 V) ≫ f) ≫ γ[𝔾, X] at h
  have h1 : lift (e.hom ≫ fst 𝔾 V) (e.hom ≫ snd 𝔾 V) = e.hom := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have h2 : lift (e.hom ≫ fst 𝔾 V) ((e.hom ≫ snd 𝔾 V) ≫ f) = e.hom ≫ 𝔾 ◁ f := by
    rw [← lift_whiskerLeft, h1]
  rw [h1, h2, Category.assoc, Category.assoc] at h
  exact h

/-- The toric chart of an affine scheme with a `𝔾ₘ`-action at a point with closed orbit, from étale
coordinates `z i` of pure weights `w i`. The coordinates indexed by `I` are invertible; either all
coordinates vanish at `q`, or one invertible coordinate has nonzero weight. The chart is an
equivariant morphism to a toric variety on which `𝔾ₘ` acts through the torus, which over a
neighbourhood `D(a)` of the image of `q` in the quotient is the base change of an étale morphism of
the quotients. The toric variety is the open subscheme of affine space on which the coordinates
indexed by `I` are invertible. -/
theorem exists_affine_toric_chart (V Q : Over 𝐒)
    [IsAffine V.left] [IsIntegral V.left] [LocallyOfFiniteType V.hom]
    [IsAffine Q.left] [IsIntegral Q.left] [LocallyOfFiniteType Q.hom]
    [actV : ModObj 𝔾 V] (π : V ⟶ Q) (hπ : actV.smul ≫ π = snd 𝔾 V ≫ π)
    (hgood : affineGoodQuotient 𝔾 V Q actV π hπ) (q : 𝟙_ (Over 𝐒) ⟶ V)
    (n : ℕ) (z : Fin n → Γ(V.left, ⊤)) (w : Fin n → ℤ) (I : Set (Fin n))
    (hz : ∀ i, IsWeightFunction ℂ V (w i) (z i)) (hunit : ∀ i ∈ I, IsUnit (z i))
    (hcase : (∀ i, q.left.appTop (z i) = 0) ∨ ∃ i₀ ∈ I, w i₀ ≠ 0)
    (hclosed : IsClosed (Set.range (TauCeti.orbitMap 𝔾 q).left.base))
    (hstab : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾,
      (∀ i, (q ≫ (TauCeti.translation V t).hom).left.appTop (z i) = q.left.appTop (z i)) →
        q ≫ (TauCeti.translation V t).hom = q)
    (hetale : ∃ (O : V.left.Opens) (h : V.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))),
      Set.range q.left.base ⊆ (O : Set V.left) ∧
      h ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = V.hom ∧
      (∀ i, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) = z i) ∧ Etale (O.ι ≫ h)) :
    ∃ (Y : ToricVarietyOver 𝐒) (_ : IsAffine Y.X.left)
      (sub : 𝔾 ⟶ (splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X) (_ : IsMonHom sub)
      (QY : Over 𝐒) (_ : IsAffine QY.left) (_ : IsIntegral QY.left)
      (_ : LocallyOfFiniteType QY.hom) (actY : ModObj 𝔾 Y.X)
      (_ : actY = (let := Y.action; Mod.scalarRestriction sub Y.X))
      (qY : Y.X ⟶ QY) (hqY : actY.smul ≫ qY = snd 𝔾 Y.X ≫ qY)
      (_ : affineGoodQuotient 𝔾 Y.X QY actY qY hqY) (φ : V ⟶ Y.X) (g : Q ⟶ QY)
      (a : Γ(Q.left, ⊤)) (zY : Fin n → Γ(Y.X.left, ⊤))
      (j : Y.X.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))),
      Set.range (q ≫ π).left.base ⊆ (Q.left.basicOpen a : Set Q.left) ∧ IsModHom 𝔾 φ ∧
      ((∀ t : ℂˣ, (∀ i, t ^ w i = 1) → t = 1) → Mono sub) ∧
      (∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾,
        (∀ (C : Type) [CommRing C] [Algebra ℂ C] i, multiplicativeGroupSchemePointsMulEquiv
          (R := ℂ) (A := C) (toUnit _ ≫ t) ^ w i = 1) →
        (TauCeti.translation V t).hom ≫ φ = φ) ∧
      Etale ((Q.left.basicOpen a).ι ≫ g.left) ∧
      IsPullback ((π.left ⁻¹ᵁ Q.left.basicOpen a).ι ≫ φ.left) (π.left ∣_ Q.left.basicOpen a)
        qY.left ((Q.left.basicOpen a).ι ≫ g.left) ∧
      (∀ i, φ.left.appTop (zY i) = z i) ∧ (∀ i ∈ I, IsUnit (zY i)) ∧
      (∀ (V : Over 𝐒) [IsAffine V.left] (c : Fin n → Γ(V.left, ⊤)), (∀ i ∈ I, IsUnit (c i)) →
        ∃ f : V ⟶ Y.X, ∀ i, f.left.appTop (zY i) = c i) ∧
      (∀ (V : Over 𝐒) [IsAffine V.left] (f g : V ⟶ Y.X),
        (∀ i, f.left.appTop (zY i) = g.left.appTop (zY i)) → f = g) ∧
      (∀ i, IsWeightFunction ℂ Y.X (w i) (zY i)) ∧ IsOpenImmersion j ∧
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = Y.X.hom ∧
      ∀ i, j.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) = zY i := by
  obtain ⟨Y, hYa, sub, hsub, zY, j, hzu, hlift, huniq, hj, hjS, hjX, hwt, hmono⟩ :=
    exists_weighted_toric_target n w I
  have hYint := Y.integral
  have hSpec : ∀ (C : Type) [CommRing C] [Algebra ℂ C],
      IsAffine (Scheme.asOver (Spec (CommRingCat.of C)) 𝐒).left :=
    fun C _ _ => inferInstanceAs (IsAffine (Spec (CommRingCat.of C)))
  have hYlft := Y.locallyOfFiniteType
  obtain ⟨actY, hactY⟩ : ∃ actY : ModObj 𝔾 Y.X,
      actY = (let := Y.action; Mod.scalarRestriction sub Y.X) := ⟨_, rfl⟩
  have hzw : ∀ i, IsWeightFunction ℂ Y.X (w i) (zY i) := by
    intro i
    refine isWeightFunction_iff.mpr fun C _ _ t v c hc => ?_
    have h1 := hwt C t v i c hc
    subst hactY
    let := Y.action
    rw [scalarRestriction_smul_apply sub t v]
    exact h1
  obtain ⟨φ, hφ⟩ := hlift V z hunit
  have hφmod : IsModHom 𝔾 φ := by
    refine isModHom_of_points V Y.X φ fun C _ _ t v => huniq _ _ _ fun i => ?_
    obtain ⟨c, hc⟩ := exists_read C (v.left.appTop (z i))
    rw [isWeightFunction_iff.mp (hzw i) C t (v ≫ φ) c (by
      rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hφ]
      exact hc), Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hφ]
    exact isWeightFunction_iff.mp (hz i) C t v c hc
  obtain ⟨QY, qY, hinvY, hQa, hQlft, hQint, hgoodY⟩ := exists_affineGoodQuotient_of_isAffine ℂ Y.X
  have hQint' := hQint hYint
  have hqY : actY.smul ≫ qY = snd 𝔾 Y.X ≫ qY := by
    apply Over.OverMorphism.ext
    exact hinvY
  have hf : actV.smul ≫ (φ ≫ qY) = snd 𝔾 V ≫ (φ ≫ qY) := by
    have h1 : actV.smul ≫ φ = 𝔾 ◁ φ ≫ actY.smul := hφmod.smul_hom
    rw [← Category.assoc, h1, Category.assoc, hqY, ← Category.assoc, whiskerLeft_snd,
      Category.assoc]
  obtain ⟨g, hg, -⟩ := lunaInducedQuotientMorphism ℂ 𝔾 V Q QY actV π hπ hgood (φ ≫ qY) hf
  have hEt : ∃ O : V.left.Opens, Set.range q.left.base ⊆ (O : Set V.left) ∧
      Etale (O.ι ≫ φ.left) := by
    obtain ⟨O, h, hqO, hh, hhz, h1⟩ := hetale
    have h2 : h = φ.left ≫ j := hom_affineSpace_ext ℂ
      (by rw [hh, Category.assoc, hjS, Over.w φ]) fun i => by
        rw [hhz, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hjX, hφ]
    rw [h2, ← Category.assoc] at h1
    exact ⟨O, hqO, Etale.of_comp (O.ι ≫ φ.left) j⟩
  -- The orbit of the image point is closed.
  have hclosedY : IsClosed (Set.range (TauCeti.orbitMap 𝔾 (q ≫ φ)).left.base) := by
    have hval : ∀ i, (q ≫ φ).left.appTop (zY i) = q.left.appTop (z i) := fun i => by
      rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hφ]
    rcases hcase with h | ⟨i₀, hi₀, hw₀⟩
    · refine isClosed_orbit_of_fixed ℂ Y.X (q ≫ φ) fun C _ _ t => huniq _ _ _ fun i => ?_
      have h1 : (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) 𝐒) ≫ q ≫ φ).left.appTop (zY i) =
          (Scheme.ΓSpecIso (CommRingCat.of C)).inv 0 := by
        rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hval, h, map_zero,
          map_zero]
        rfl
      rw [isWeightFunction_iff.mp (hzw i) C t _ 0 h1, mul_zero, h1]
    · obtain ⟨u, hu⟩ := hzu i₀ hi₀
      have hu₁ : IsWeightFunction ℂ Y.X (w i₀) (u : Γ(Y.X.left, ⊤)) := hu ▸ hzw i₀
      have hne : ∀ u : Γ(Y.X.left, ⊤)ˣ, (q ≫ φ).left.appTop (u : Γ(Y.X.left, ⊤)) ≠ 0 := by
        intro u h0
        have h1 : IsUnit ((q ≫ φ).left.appTop (u : Γ(Y.X.left, ⊤))) := u.isUnit.map _
        rw [h0] at h1
        have : Nontrivial Γ((𝟙_ (Over 𝐒)).left, ⊤) :=
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
        exact not_isUnit_zero h1
      obtain ⟨m, hm | hm⟩ := (w i₀).eq_nat_or_neg
      · exact isClosed_orbit_of_weight_pair ℂ Y.X (q ≫ φ) (m := m) (by lia) (hm ▸ hu₁)
          (hm ▸ hu₁.units_inv) (hne u) (hne u⁻¹)
      · exact isClosed_orbit_of_weight_pair ℂ Y.X (q ≫ φ) (m := m) (by lia)
          (by simpa only [hm, neg_neg] using hu₁.units_inv) (hm ▸ hu₁) (hne u⁻¹) (hne u)
  have hstab' : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, q ≫ (TauCeti.translation V t).hom ≫ φ = q ≫ φ →
      q ≫ (TauCeti.translation V t).hom = q := by
    intro t ht
    refine hstab t fun i => ?_
    have h1 := congrArg (fun f : 𝟙_ (Over 𝐒) ⟶ Y.X => f.left.appTop (zY i)) ht
    simp only [← Category.assoc] at h1
    rw [Over.comp_left _ φ, Over.comp_left _ φ, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, CommRingCat.comp_apply, hφ] at h1
    exact h1
  have s₁ : IsSeparated V.hom := inferInstance
  obtain ⟨a₁, ha₁, hcart⟩ := lunaCartesianNeighborhood ℂ V Y.X Q QY actV π hπ hgood actY qY hqY
    hgoodY φ hφmod q hEt hclosed hclosedY hstab' g hg
  obtain ⟨a₂, ha₂, het⟩ := lunaQuotientEtale ℂ V Y.X Q QY actV π hπ hgood actY qY hqY hgoodY φ
    hφmod q hEt hclosed hclosedY hstab' g hg
  have hmul : Q.left.basicOpen (a₁ * a₂) = Q.left.basicOpen a₁ ⊓ Q.left.basicOpen a₂ :=
    Scheme.basicOpen_mul _ _ _
  refine ⟨Y, hYa, sub, hsub, QY, hQa, hQint', hQlft, actY, hactY, qY, hqY, hgoodY, φ, g, a₁ * a₂,
    zY, j, ?_, hφmod, hmono, fun t ht => ?_, het _ (hmul ▸ inf_le_right), ?_, hφ, hzu, hlift, huniq,
    hzw, hj, hjS, hjX⟩
  · rw [hmul, TopologicalSpace.Opens.coe_inf]
    exact Set.subset_inter ha₁ ha₂
  · obtain ⟨C, _, _, ⟨e⟩⟩ := exists_specOver_iso ℂ V
    rw [← cancel_epi e.hom]
    refine huniq _ _ _ fun i => ?_
    obtain ⟨c, hc⟩ := exists_read C (e.hom.left.appTop (z i))
    rw [← Category.assoc, TauCeti.comp_translation_hom, Over.comp_left _ φ, Over.comp_left _ φ,
      Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, hφ, isWeightFunction_iff.mp (hz i) C (toUnit _ ≫ t) e.hom c hc,
      ht C i, Units.val_one, one_mul]
    exact hc.symm
  · have hP : IsPullback (pullback.fst qY g).left (pullback.snd qY g).left qY.left g.left :=
      (IsPullback.of_hasPullback qY g).map (Over.forget _)
    exact isPullback_of_isIso_restrict hP (pullback.lift φ π hg.symm).left
      (congrArg CommaMorphism.left (pullback.lift_fst φ π hg.symm))
      (congrArg CommaMorphism.left (pullback.lift_snd φ π hg.symm))
      (hcart _ (hmul ▸ inf_le_left))

end HodgeAtoms
