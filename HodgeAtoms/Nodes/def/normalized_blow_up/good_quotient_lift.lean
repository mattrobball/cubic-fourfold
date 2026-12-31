module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.local_on_target
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.of_integral_ratios
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.chart_ring
import HodgeAtoms.Nodes.«def».normalized_blow_up.complement_nonempty
import HodgeAtoms.Nodes.«def».normalized_blow_up.dominant
import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus_lift
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.lift_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_good_quotient
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
import StacksFrontier.AlgebraicGeometry.UnitsBoundaryValuations.FreeRank
import Hironaka.Scheme.BlowUp.AffineAlgebra
import Hironaka.Scheme.BlowUp.Composite

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- A morphism over the base lifting a dominant morphism to a birational morphism which is an
isomorphism over a nonempty open is dominant. -/
private theorem isDominant_of_comp_of_isIso_morphismRestrict {X' N Q : Scheme.{u}}
    [IsIntegral X'] [IsIntegral N] [IsIntegral Q] (l : X' ⟶ N) (r : N ⟶ Q) (g : X' ⟶ Q)
    [IsDominant g] (h : l ≫ r = g) (V : Q.Opens) (hV : (V : Set Q).Nonempty) [IsIso (r ∣_ V)]
    (hN : ((r ⁻¹ᵁ V : N.Opens) : Set N).Nonempty) : IsDominant l := by
  have hVd : Dense (V : Set Q) := V.isOpen.dense hV
  have : IsDominant (g ∣_ V) := (isDominant_morphismRestrict_iff g hVd).2 inferInstance
  have : IsDominant (r ⁻¹ᵁ V).ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact (r ⁻¹ᵁ V).isOpen.dense hN⟩
  have hle : Set.range ((g ⁻¹ᵁ V).ι ≫ l) ⊆ Set.range (r ⁻¹ᵁ V).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (l ≫ r) x.1 ∈ V
    rw [h]
    exact x.2
  let k := IsOpenImmersion.lift (r ⁻¹ᵁ V).ι ((g ⁻¹ᵁ V).ι ≫ l) hle
  have hk : k ≫ (r ⁻¹ᵁ V).ι = (g ⁻¹ᵁ V).ι ≫ l := IsOpenImmersion.lift_fac _ _ _
  have hk' : k ≫ (r ∣_ V) = g ∣_ V := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hk, h,
      morphismRestrict_ι]
  have hcomp : (g ⁻¹ᵁ V).ι ≫ l = (g ∣_ V) ≫ inv (r ∣_ V) ≫ (r ⁻¹ᵁ V).ι := by
    rw [← hk, ← hk', Category.assoc, IsIso.hom_inv_id_assoc]
  have : IsDominant ((g ⁻¹ᵁ V).ι ≫ l) := by
    rw [hcomp]
    infer_instance
  exact IsDominant.of_comp (g ⁻¹ᵁ V).ι l

/-- Pulling back a function along a restriction of a morphism. -/
private theorem resLE_appTop_topIso_inv {X Y : Scheme.{u}} (g : X ⟶ Y) (W : Y.Opens)
    (U : X.Opens) (e : U ≤ g ⁻¹ᵁ W) (a : Γ(Y, W)) :
    (g.resLE W U e).appTop (W.topIso.inv a) = U.topIso.inv (g.appLE W U e a) := by
  change (g.resLE W U e).app ⊤ (W.topIso.inv a) = _
  rw [Scheme.Hom.resLE_app_top]
  change U.topIso.inv (g.appLE W U e (W.topIso.hom (W.topIso.inv a))) = _
  rw [← CommRingCat.comp_apply W.topIso.inv, Iso.inv_hom_id, CommRingCat.id_apply]

/-- Let `f` be a normalized blow-up of `I` and `O` the locus over `U` where `m` generates the
pulled back ideal. If the pullbacks of generators `x` of `I(U)` are multiples of the pullback of
`m` by elements coming from `lam`, then the functions on `O` are integral over the functions
coming from `U` and from `lam`. -/
private theorem isIntegral_closure_of_ratios {X X' : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) (U : X.affineOpens)
    {m : Γ(X, U.1)} (hm : m ∈ I.ideal U) {O : X'.Opens} [Nonempty O]
    (hO : (O : Set X') = generatorLocus I f U m) (hle : O ≤ f ⁻¹ᵁ U.1)
    (G : Set Γ(X, U.1)) (hG : I.ideal U = Ideal.span G) {R : Type*} [CommRing R]
    (lam : R →+* Γ(X', O)) (hfm : f.appLE U.1 O hle m ≠ 0)
    (hratio : ∀ x ∈ G, ∃ t, f.appLE U.1 O hle x = lam t * f.appLE U.1 O hle m)
    (e : Γ(X', O)) :
    IsIntegral (Subring.closure (Set.range (f.appLE U.1 O hle) ∪ Set.range lam)) e := by
  let S : Subring Γ(X', O) :=
    Subring.closure (Set.range (f.appLE U.1 O hle) ∪ Set.range lam)
  obtain ⟨κa, hκ, hκalg⟩ := hf.exists_isIntegral_affineBlowUpAlgebra U hm hO hle
  have hgen : ∀ z, z ∈ Algebra.adjoin Γ(X, U.1)
      ((fun x => Localization.mk x ⟨m, Submonoid.mem_powers _⟩) '' G) →
      z ∈ affineBlowUpAlgebra (I.ideal U) m := by
    intro z hz
    rw [hG, affineBlowUpAlgebra_span_eq_adjoin]
    exact hz
  have hfrac : ∀ y (_ : y ∈ Algebra.adjoin Γ(X, U.1)
      ((fun x => Localization.mk x ⟨m, Submonoid.mem_powers _⟩) '' G))
      (hy' : y ∈ affineBlowUpAlgebra (I.ideal U) m), κa ⟨y, hy'⟩ ∈ S := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      intro hy'
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨t, ht⟩ := hratio x hx
      have h1 : κa ⟨_, hy'⟩ * f.appLE U.1 O hle m = f.appLE U.1 O hle x := by
        rw [← hκalg, ← hκalg, ← κa.map_mul]
        congr 1
        refine Subtype.ext ?_
        change Localization.mk x ⟨m, _⟩ * algebraMap _ _ m = algebraMap _ _ x
        rw [Localization.mk_eq_mk']
        exact IsLocalization.mk'_spec _ _ _
      have h2 : κa ⟨_, hy'⟩ = lam t := mul_right_cancel₀ hfm (h1.trans ht)
      rw [h2]
      exact Subring.subset_closure (Or.inr ⟨t, rfl⟩)
    | algebraMap a =>
      intro hy'
      have h1 : (⟨algebraMap _ _ a, hy'⟩ : affineBlowUpAlgebra (I.ideal U) m) =
          algebraMap _ _ a := rfl
      rw [h1, hκalg]
      exact Subring.subset_closure (Or.inl ⟨a, rfl⟩)
    | add y z hy hz ihy ihz =>
      intro hy'
      have h1 : (⟨y + z, hy'⟩ : affineBlowUpAlgebra (I.ideal U) m) =
          ⟨y, hgen y hy⟩ + ⟨z, hgen z hz⟩ := rfl
      rw [h1, κa.map_add]
      exact add_mem (ihy _) (ihz _)
    | mul y z hy hz ihy ihz =>
      intro hy'
      have h1 : (⟨y * z, hy'⟩ : affineBlowUpAlgebra (I.ideal U) m) =
          ⟨y, hgen y hy⟩ * ⟨z, hgen z hz⟩ := rfl
      rw [h1, κa.map_mul]
      exact mul_mem (ihy _) (ihz _)
  have key : ∀ (J : Ideal Γ(X, U.1)), J = Ideal.span G →
      ∀ z, z ∈ affineBlowUpAlgebra J m → z ∈ Algebra.adjoin Γ(X, U.1)
        ((fun x => Localization.mk x ⟨m, Submonoid.mem_powers _⟩) '' G) := by
    rintro _ rfl z hz
    rwa [affineBlowUpAlgebra_span_eq_adjoin] at hz
  have hrange : ∀ y, κa y ∈ S := fun y => hfrac y.1 (key _ hG y.1 y.2) y.2
  obtain ⟨P, hP, hP0⟩ := hκ e
  refine ⟨P.map (κa.codRestrict S hrange), hP.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hP0

/-- A morphism whose composite with an equivariant monomorphism is a composite of equivariant
morphisms is equivariant. -/
private theorem isModHom_of_comp_mono {C : Type*} [Category C] [MonoidalCategory C] {G : C}
    [MonObj G] {A B A' B' : C} [ModObj G A] [ModObj G B] [ModObj G A'] [ModObj G B']
    (f' : A ⟶ B) (i : B ⟶ B') [Mono i] [IsModHom G i] (κ : A ⟶ A') (f : A' ⟶ B')
    [IsModHom G κ] [IsModHom G f] (h : f' ≫ i = κ ≫ f) : IsModHom G f' := by
  refine ⟨?_⟩
  rw [← cancel_mono i]
  calc (γ[G, A] ≫ f') ≫ i = γ[G, A] ≫ κ ≫ f := by rw [Category.assoc, h]
    _ = (MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G κ) ≫ γ[G, A'] ≫ f := by
        rw [← Category.assoc, IsModHom.smul_hom, Category.assoc]
    _ = (MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G (κ ≫ f)) ≫ γ[G, B'] := by
        rw [IsModHom.smul_hom, MonoidalCategory.MonoidalLeftAction.actionHomRight_comp,
          Category.assoc]
    _ = ((MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G f') ≫ γ[G, B]) ≫ i := by
        rw [← h, MonoidalCategory.MonoidalLeftAction.actionHomRight_comp, Category.assoc,
          Category.assoc, IsModHom.smul_hom]

/-- Integrality over the subring generated by two sets is carried along a ring isomorphism. -/
private theorem isIntegral_closure_of_ringEquiv {B B' : Type*} [CommRing B] [CommRing B']
    (θ : B ≃+* B') {s t : Set B} {s' t' : Set B'} (hs : ∀ x ∈ s, θ x ∈ s')
    (ht : ∀ x ∈ t, θ x ∈ t') (h : ∀ e : B, IsIntegral (Subring.closure (s ∪ t)) e) (b : B') :
    IsIntegral (Subring.closure (s' ∪ t')) b := by
  let S : Subring B := Subring.closure (s ∪ t)
  let S' : Subring B' := Subring.closure (s' ∪ t')
  have hSS : S ≤ S'.comap θ.toRingHom := by
    refine Subring.closure_le.2 ?_
    rintro x (hx | hx)
    · exact Subring.subset_closure (Or.inl (hs x hx))
    · exact Subring.subset_closure (Or.inr (ht x hx))
  obtain ⟨P, hP, hP0⟩ := h (θ.symm b)
  let θS : S →+* S' := (θ.toRingHom.comp S.subtype).codRestrict S' fun x => hSS x.2
  refine ⟨P.map θS, hP.map _, ?_⟩
  have h1 := congrArg θ.toRingHom hP0
  have hb : θ.toRingHom (θ.symm b) = b := θ.apply_symm_apply b
  rw [map_zero, Polynomial.hom_eval₂, hb] at h1
  rw [Polynomial.eval₂_map]
  exact h1

/-- Over a chart `D` of the normalized blow-up of the base, the preimage of `D` upstairs is affine,
and its functions are integral over those coming from `p ⁻¹ᵁ T` and from `D`; inverting the
equation of the chart, they all come from `p ⁻¹ᵁ T`. -/
private theorem chart_ring_facts {X Q X' N : Scheme.{u}} [IsIntegral X] [IsIntegral Q]
    [IsIntegral X'] [IsIntegral N] [Stacks.AlgebraicGeometry.IsNormal X] (p : X ⟶ Q) [IsAffineHom p] (f : X' ⟶ X) (l : X' ⟶ N)
    [IsDominant l] (r : N ⟶ Q) (h : l ≫ r = f ≫ p) (hp : Function.Surjective p) [QuasiCompact f]
    [QuasiCompact r] (J : Q.IdealSheafData)
    (hf : IsNormalizedBlowUp (J.comap p) f) (hr : IsNormalizedBlowUp J r)
    (T : Q.affineOpens) (m : Γ(Q, T.1)) (hm : m ∈ J.ideal T) (D : N.Opens)
    (hDeq : (D : Set N) = generatorLocus J r T m) (hDne : (D : Set N).Nonempty) :
    IsAffineOpen (l ⁻¹ᵁ D) ∧
    ∃ (hDr : D ≤ r ⁻¹ᵁ T.1) (hle : l ⁻¹ᵁ D ≤ f ⁻¹ᵁ (p ⁻¹ᵁ T.1)),
      r.appLE T.1 D hDr m ≠ 0 ∧
      (∀ e : Γ(X', l ⁻¹ᵁ D), IsIntegral (Subring.closure
        (Set.range (f.appLE (p ⁻¹ᵁ T.1) (l ⁻¹ᵁ D) hle) ∪
          Set.range (l.appLE D (l ⁻¹ᵁ D) le_rfl))) e) ∧
      ∀ e : Γ(X', l ⁻¹ᵁ D), ∃ (k : ℕ) (a : Γ(X, p ⁻¹ᵁ T.1)),
        f.appLE (p ⁻¹ᵁ T.1) (l ⁻¹ᵁ D) hle (p.app T.1 m) ^ k * e =
          f.appLE (p ⁻¹ᵁ T.1) (l ⁻¹ᵁ D) hle a := by
  let pT : Q.affineOpens → X.affineOpens := fun T => ⟨p ⁻¹ᵁ T.1, T.2.preimage p⟩
  have hpm : p.app T.1 m ∈ (J.comap p).ideal (pT T) := by
    have h1 := Stacks.Divisors.ideal_comap_appLE J p T.1 T.2 (pT T).1 (pT T).2 le_rfl
    have h2 : p.appLE T.1 (pT T).1 le_rfl = p.app T.1 := Scheme.Hom.appLE_eq_app _
    rw [h2] at h1
    exact h1 ▸ Ideal.mem_map_of_mem _ hm
  have hD'eq : ((l ⁻¹ᵁ D : X'.Opens) : Set X') =
      generatorLocus (J.comap p) f (pT T) (p.app T.1 m) := by
    have h2 : p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl = p.app T.1 := Scheme.Hom.appLE_eq_app _
    rw [← h2, ← generatorLocus_lift_preimage p hp f hf r hr l h T m hm, ← hDeq]
    rfl
  have hD'aff : IsAffineOpen (l ⁻¹ᵁ D) := by
    obtain ⟨O, hO, hOeq⟩ := hf.exists_isAffineOpen_generatorLocus (pT T) hpm
    have h1 : l ⁻¹ᵁ D = O := TopologicalSpace.Opens.ext (hD'eq.trans hOeq.symm)
    rwa [h1]
  have hDr : D ≤ r ⁻¹ᵁ T.1 := fun y hy =>
    ((mem_generatorLocus_iff J r T m y).1 (hDeq ▸ hy)).1
  have hD'f : l ⁻¹ᵁ D ≤ f ⁻¹ᵁ (pT T).1 := fun y hy => by
    have h1 : (l ≫ r) y ∈ T.1 := hDr hy
    rwa [h] at h1
  have : Nonempty D := hDne.to_subtype
  have hne' : Nonempty (l ⁻¹ᵁ D : X'.Opens) := by
    obtain ⟨x, hx⟩ := l.denseRange.exists_mem_open D.isOpen hDne
    exact ⟨⟨x, hx⟩⟩
  -- the ring of functions
  let U := pT T
  let O := l ⁻¹ᵁ D
  have : Nonempty O := hne'
  have hO : (O : Set X') = generatorLocus (J.comap p) f U (p.app T.1 m) :=
    hD'eq
  have hrm : r.appLE T.1 D hDr m ≠ 0 :=
    hr.appLE_ne_zero T hm hDeq.le hDne hDr
  have hOl : O ≤ l ⁻¹ᵁ D := le_rfl
  have hcompat : ∀ x : Γ(Q, T.1),
      f.appLE U.1 O hD'f (p.app T.1 x) =
        l.appLE D O hOl (r.appLE T.1 D hDr x) := by
    intro x
    have h1 : p.app T.1 = p.appLE T.1 U.1 le_rfl := (Scheme.Hom.appLE_eq_app _).symm
    rw [h1, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    simp only [h]
  have hfm : f.appLE U.1 O hD'f (p.app T.1 m) ≠ 0 := by
    rw [hcompat]
    intro h
    exact hrm ((l.appLE_injective_of_isDominant D O hOl) (h.trans (map_zero _).symm))
  have hmapT : (J.comap p).ideal U =
      Ideal.span ((fun x => p.app T.1 x) '' (J.ideal T : Set Γ(Q, T.1))) := by
    have h1 := Stacks.Divisors.ideal_comap_appLE J p T.1 T.2 U.1 U.2 le_rfl
    have h2 : p.appLE T.1 U.1 le_rfl = p.app T.1 := Scheme.Hom.appLE_eq_app _
    rw [h2] at h1
    exact h1
  let S : Subring Γ(X', O) :=
    Subring.closure (Set.range (f.appLE U.1 O hD'f) ∪ Set.range (l.appLE D O hOl))
  have hintS : ∀ e : Γ(X', O), IsIntegral S e := by
    refine isIntegral_closure_of_ratios hf U hpm hO hD'f _ hmapT
      (l.appLE D O hOl).hom hfm ?_
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨O', -, hO'⟩ := hr.exists_isAffineOpen_generatorLocus T hn
    obtain ⟨t, ht, -⟩ := hr.exists_ratio T hm hn hDeq hO' hDr
    refine ⟨t, ?_⟩
    rw [hcompat, hcompat, ht, (l.appLE D O hOl).hom.map_mul]
  refine ⟨hD'aff, hDr, hD'f, hrm, hintS, fun e => ?_⟩
  exact hf.exists_pow_mul_eq_appLE U hpm hO hD'f e

/-- The lift to the normalized blow-up of the quotient is a good quotient over each affine chart
of the blow-up. -/
private theorem exists_chart_quotient (K : Type u) [Field K] [IsAlgClosed K]
    (X Q X' N : Over (Spec (CommRingCat.of K))) [IsIntegral X.left] [IsIntegral Q.left]
    [Stacks.AlgebraicGeometry.IsNormal X.left] [LocallyOfFiniteType X.hom]
    [IsIntegral X'.left] [IsIntegral N.left] [Stacks.AlgebraicGeometry.IsNormal N.left]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Q.hom]
    [ModObj (multiplicativeGroupScheme K).X X] [ModObj (multiplicativeGroupScheme K).X X']
    (p : X ⟶ Q) [IsAffineHom p.left]
    (hp : γ[(multiplicativeGroupScheme K).X, X] ≫ p = snd (multiplicativeGroupScheme K).X X ≫ p)
    (hgood : affineGoodQuotient (multiplicativeGroupScheme K).X X Q inferInstance p hp)
    (f : X' ⟶ X) [IsModHom (multiplicativeGroupScheme K).X f] (J : Q.left.IdealSheafData)
    (hf : IsNormalizedBlowUp (J.comap p.left) f.left) (r : N ⟶ Q)
    (hr : IsNormalizedBlowUp J r.left) (l : X' ⟶ N) [IsDominant l.left] (hlr : l ≫ r = f ≫ p)
    (hl : γ[(multiplicativeGroupScheme K).X, X'] ≫ l = snd (multiplicativeGroupScheme K).X X' ≫ l)
    (T : Q.left.affineOpens) (m : Γ(Q.left, T.1)) (hm : m ∈ J.ideal T)
    (D : N.left.Opens) (hD : IsAffineOpen D) (hDeq : (D : Set N.left) = generatorLocus J r.left T m)
    (hDne : (D : Set N.left).Nonempty) :
    ∃ (P M : Over (Spec (CommRingCat.of K))) (act : ModObj (multiplicativeGroupScheme K).X P)
      (q : P ⟶ M) (hq : act.smul ≫ q = snd (multiplicativeGroupScheme K).X P ≫ q)
      (κ : P ⟶ X') (j : M ⟶ N),
      affineGoodQuotient (multiplicativeGroupScheme K).X P M act q hq ∧
      (letI := act; IsModHom (multiplicativeGroupScheme K).X κ) ∧
      IsOpenImmersion j.left ∧ Set.range j.left = D ∧ IsPullback q.left κ.left j.left l.left := by
  have hlr' : l.left ≫ r.left = f.left ≫ p.left := congrArg Over.Hom.left hlr
  let pT : Q.left.affineOpens → X.left.affineOpens := fun T =>
    ⟨p.left ⁻¹ᵁ T.1, T.2.preimage p.left⟩
  have hsurj : Surjective p.left := hgood.2.1
  have : IsProper f.left := hf.isProper (K := K) X.hom
  have : IsProper r.left := hr.isProper (K := K) Q.hom
  obtain ⟨hD'aff, hDr, hD'f, hrm, hintS, hpow⟩ :=
    chart_ring_facts p.left f.left l.left r.left hlr' hsurj.surj J hf hr T m hm D hDeq hDne
  have : Nonempty D := hDne.to_subtype
  have : Nonempty (l.left ⁻¹ᵁ D : X'.left.Opens) := by
    obtain ⟨x, hx⟩ := l.left.denseRange.exists_mem_open D.isOpen hDne
    exact ⟨⟨x, hx⟩⟩
  -- restrict the two quotients
  obtain ⟨actV, iX, iT, p', hp', e1, e2, hmodX, hcomm, e3, -⟩ :=
    modObjRestrict_openPreimage (multiplicativeGroupScheme K).X X Q inferInstance p hp T.1
  have hgoodV := affineGoodQuotient_restrict_preimage (multiplicativeGroupScheme K).X X Q
    inferInstance p hp hgood T.1 T.2 actV iX e1 iT e2 p' hp' hmodX hcomm e3
  obtain ⟨actV', κ, j, q, hq, κ1, j1, hmodκ, hcomm', q1, -⟩ :=
    modObjRestrict_openPreimage (multiplicativeGroupScheme K).X X' N inferInstance l hl D
  let := actV
  let := actV'
  have : IsModHom (multiplicativeGroupScheme K).X iX := hmodX
  have : IsModHom (multiplicativeGroupScheme K).X κ := hmodκ
  have hf'w : f.left.resLE (pT T).1 (l.left ⁻¹ᵁ D) hD'f ≫ (pT T).1.ι ≫ X.hom =
      (l.left ⁻¹ᵁ D).ι ≫ X'.hom := by
    rw [Scheme.Hom.resLE_comp_ι_assoc, Over.w f]
  let f' : Over.mk ((l.left ⁻¹ᵁ D).ι ≫ X'.hom) ⟶ Over.mk ((pT T).1.ι ≫ X.hom) :=
    Over.homMk (f.left.resLE (pT T).1 (l.left ⁻¹ᵁ D) hD'f) hf'w
  have hr'w : r.left.resLE T.1 D hDr ≫ T.1.ι ≫ Q.hom = D.ι ≫ N.hom := by
    rw [Scheme.Hom.resLE_comp_ι_assoc, Over.w r]
  let r' : Over.mk (D.ι ≫ N.hom) ⟶ Over.mk (T.1.ι ≫ Q.hom) :=
    Over.homMk (r.left.resLE T.1 D hDr) hr'w
  have hf'i : f' ≫ iX = κ ≫ f := by
    ext : 1
    simp only [Over.comp_left, e1, κ1]
    exact Scheme.Hom.resLE_comp_ι _ _
  have : Mono iX.left := by
    rw [e1]
    infer_instance
  have : Mono iX := Over.mono_of_mono_left iX
  have : IsModHom (multiplicativeGroupScheme K).X f' :=
    isModHom_of_comp_mono f' iX κ f hf'i
  have : IsAffine (Over.mk ((pT T).1.ι ≫ X.hom)).left := (pT T).2
  have : IsAffine (Over.mk (T.1.ι ≫ Q.hom)).left := T.2
  have : IsAffine (Over.mk ((l.left ⁻¹ᵁ D).ι ≫ X'.hom)).left := hD'aff
  have : IsAffine (Over.mk (D.ι ≫ N.hom)).left := hD
  have : LocallyOfFiniteType (Over.mk ((l.left ⁻¹ᵁ D).ι ≫ X'.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType ((l.left ⁻¹ᵁ D).ι ≫ X'.hom))
  have : Nonempty (Over.mk ((l.left ⁻¹ᵁ D).ι ≫ X'.hom)).left :=
    inferInstanceAs (Nonempty (l.left ⁻¹ᵁ D : X'.left.Opens))
  have : Nonempty (Over.mk (D.ι ≫ N.hom)).left := inferInstanceAs (Nonempty D)
  have : IsIntegral (Over.mk ((l.left ⁻¹ᵁ D).ι ≫ X'.hom)).left :=
    isIntegral_of_isOpenImmersion (l.left ⁻¹ᵁ D).ι
  have : IsIntegral (Over.mk (D.ι ≫ N.hom)).left := isIntegral_of_isOpenImmersion D.ι
  have : IsDominant q.left := by
    rw [q1]
    exact (isDominant_morphismRestrict_iff l.left (D.isOpen.dense hDne)).2 inferInstance
  have hqr : q ≫ r' = f' ≫ p' := by
    have : Mono iT.left := by
      rw [e2]
      infer_instance
    have : Mono iT := Over.mono_of_mono_left iT
    rw [← cancel_mono iT]
    ext : 1
    simp only [Over.comp_left, e2, e3, q1]
    change (l.left ∣_ D ≫ r.left.resLE T.1 D hDr) ≫ T.1.ι =
      (f.left.resLE (pT T).1 (l.left ⁻¹ᵁ D) hD'f ≫ p.left ∣_ T.1) ≫ T.1.ι
    rw [Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι_assoc,
      morphismRestrict_ι, Scheme.Hom.resLE_comp_ι_assoc, hlr']
  have hDn : IsIntegrallyClosed Γ((Over.mk (D.ι ≫ N.hom)).left, ⊤) := by
    have := Stacks.AlgebraicGeometry.UnitsBoundaryValuations.isIntegrallyClosed_sections_affineOpens
      N.left ⟨D, hD⟩
    exact IsIntegrallyClosed.of_equiv D.topIso.symm.commRingCatIsoToRingEquiv
  -- transport to the open subschemes
  let U := pT T
  let O := l.left ⁻¹ᵁ D
  let θ : Γ(X'.left, O) ≃+* Γ((Over.mk (O.ι ≫ X'.hom)).left, ⊤) :=
    O.topIso.symm.commRingCatIsoToRingEquiv
  have hfa : ∀ a : Γ(X.left, U.1),
      f'.left.appTop (U.1.topIso.inv a) = θ (f.left.appLE U.1 O hD'f a) := fun a =>
    resLE_appTop_topIso_inv f.left U.1 O hD'f a
  have hqd : ∀ d : Γ(N.left, D),
      q.left.appTop (D.topIso.inv d) = θ (l.left.appLE D O le_rfl d) := by
    intro d
    have h1 : q.left = l.left.resLE D O le_rfl :=
      q1.trans (Scheme.Hom.resLE_eq_morphismRestrict _).symm
    rw [h1]
    exact resLE_appTop_topIso_inv l.left D O le_rfl d
  have hpm' : p'.left.appTop (T.1.topIso.inv m) = U.1.topIso.inv (p.left.app T.1 m) := by
    have h1 : p'.left = p.left.resLE T.1 U.1 le_rfl :=
      e3.trans (Scheme.Hom.resLE_eq_morphismRestrict _).symm
    have h2 : p.left.appLE T.1 U.1 le_rfl = p.left.app T.1 := Scheme.Hom.appLE_eq_app _
    rw [h1, ← h2]
    exact resLE_appTop_topIso_inv p.left T.1 U.1 le_rfl m
  have hrm' : r'.left.appTop (T.1.topIso.inv m) ≠ 0 := by
    have h1 : r'.left.appTop (T.1.topIso.inv m) = D.topIso.inv (r.left.appLE T.1 D hDr m) :=
      resLE_appTop_topIso_inv r.left T.1 D hDr m
    rw [h1]
    intro h
    apply hrm
    have h2 := congrArg D.topIso.hom h
    rwa [map_zero, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply] at h2
  have hgood' : affineGoodQuotient (multiplicativeGroupScheme K).X
      (Over.mk (O.ι ≫ X'.hom)) (Over.mk (D.ι ≫ N.hom)) actV' q hq := by
    refine affineGoodQuotient_of_integral_ratios K (Over.mk (U.1.ι ≫ X.hom))
      (Over.mk (T.1.ι ≫ Q.hom)) (Over.mk (O.ι ≫ X'.hom)) (Over.mk (D.ι ≫ N.hom)) p' hp' hgoodV
      f' q hq r' hqr hDn (T.1.topIso.inv m) hrm' ?_ ?_
    · refine isIntegral_closure_of_ringEquiv θ ?_ ?_ hintS
      · rintro _ ⟨a, rfl⟩
        exact ⟨_, hfa a⟩
      · rintro _ ⟨d, rfl⟩
        exact ⟨_, hqd d⟩
    · intro b
      obtain ⟨k, a, ha⟩ := hpow (θ.symm b)
      refine ⟨k, U.1.topIso.inv a, ?_⟩
      have h1 := congrArg θ ha
      rw [map_mul, map_pow, θ.apply_symm_apply] at h1
      rw [hpm', hfa, hfa]
      exact h1
  refine ⟨_, _, actV', q, hq, κ, j, hgood', hmodκ, ?_, ?_, ?_⟩
  · rw [j1]
    infer_instance
  · rw [j1]
    exact Scheme.Opens.range_ι D
  · rw [q1, κ1, j1]
    exact isPullback_morphismRestrict l.left D

/-- The lift to the normalized blow-up of the quotient is an affine good quotient. -/
@[blueprint "def.normalized_blow_up.good_quotient_lift"]
theorem affineGoodQuotient_of_normalizedBlowUp_lift (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X Q X' N : Over (Spec (CommRingCat.of K))) [IsIntegral X.left] [IsIntegral Q.left]
    [Stacks.AlgebraicGeometry.IsNormal X.left] [Stacks.AlgebraicGeometry.IsNormal Q.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Q.hom]
    [ModObj (multiplicativeGroupScheme K).X X] [ModObj (multiplicativeGroupScheme K).X X']
    (p : X ⟶ Q)
    (hp : γ[(multiplicativeGroupScheme K).X, X] ≫ p = snd (multiplicativeGroupScheme K).X X ≫ p)
    (hgood : affineGoodQuotient (multiplicativeGroupScheme K).X X Q inferInstance p hp)
    (f : X' ⟶ X) [IsModHom (multiplicativeGroupScheme K).X f] (J : Q.left.IdealSheafData)
    (hf : IsNormalizedBlowUp (J.comap p.left) f.left) (r : N ⟶ Q)
    (hr : IsNormalizedBlowUp J r.left) (l : X' ⟶ N) (hlr : l ≫ r = f ≫ p) :
    ∃ hinv : γ[(multiplicativeGroupScheme K).X, X'] ≫ l = snd (multiplicativeGroupScheme K).X X' ≫ l,
      affineGoodQuotient (multiplicativeGroupScheme K).X X' N inferInstance l hinv := by
  have : IsAffineHom p.left := hgood.1
  have : Surjective p.left := hgood.2.1
  obtain ⟨hX', -, -⟩ := (isNormalizedBlowUp_iff _ _).mp hf
  obtain ⟨hN, hNn, -⟩ := (isNormalizedBlowUp_iff _ _).mp hr
  have : Stacks.AlgebraicGeometry.IsNormal N.left := ⟨fun _ => inferInstance, hNn⟩
  have : IsProper f.left := hf.isProper (K := K) X.hom
  have : LocallyOfFiniteType X'.hom := by
    rw [← Over.w f]
    infer_instance
  have hinv := IsNormalizedBlowUp.lift_invariant K X Q X' N p hp hgood f J hf r hr l hlr
  have hlr' : l.left ≫ r.left = f.left ≫ p.left := congrArg Over.Hom.left hlr
  have : IsDominant f.left := hf.isDominant
  have : IsDominant l.left := by
    obtain ⟨n, hn⟩ := hr.exists_notMem_support
    have hV : (J.support.compl : Set Q.left).Nonempty := ⟨r.left n, hn⟩
    have := hr.isIso_morphismRestrict hV
    exact isDominant_of_comp_of_isIso_morphismRestrict l.left r.left (f.left ≫ p.left) hlr'
      J.support.compl hV ⟨n, hn⟩
  refine ⟨hinv, ?_⟩
  let I := Σ T : Q.left.affineOpens, {w : Γ(Q.left, T.1) × N.left.Opens //
    w.1 ∈ J.ideal T ∧ IsAffineOpen w.2 ∧ (w.2 : Set N.left) = generatorLocus J r.left T w.1 ∧
      (w.2 : Set N.left).Nonempty}
  have hchart := fun i : I => exists_chart_quotient K X Q X' N p hp hgood f J hf r hr l hlr hinv
    i.1 i.2.1.1 i.2.2.1 i.2.1.2 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
  choose P M act q hq κ j hg hmod hj hrange hpb using hchart
  refine affineGoodQuotient_of_openCover (multiplicativeGroupScheme K).X l hinv P M act q hq hg κ
    hmod j (fun z => ?_) hpb
  obtain ⟨T, hT, hz, -⟩ := exists_isAffineOpen_mem_and_subset (x := r.left z) (U := ⊤) trivial
  obtain ⟨m, hm, hzm⟩ := hr.exists_mem_generatorLocus ⟨T, hT⟩ (Ideal.span_eq _) z hz
  obtain ⟨D, hD, hDeq⟩ := hr.exists_isAffineOpen_generatorLocus ⟨T, hT⟩ hm
  have hzD : z ∈ (D : Set N.left) := hDeq.symm ▸ hzm
  let i : I := ⟨⟨T, hT⟩, ⟨(m, D), hm, hD, hDeq, ⟨z, hzD⟩⟩⟩
  have h1 : z ∈ Set.range (j i).left := by
    rw [hrange i]
    exact hzD
  exact ⟨i, h1⟩

end HodgeAtoms
