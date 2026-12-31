module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.affine_invariant_map
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.glued_good_quotient
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.sectionwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.invariant_functions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.weight_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.semi_invariant_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.translation

/-!
# The good quotient of a relatively affine action

If the action of the rank-one torus on a variety over an algebraically closed field is relatively
affine, then the variety has an affine good quotient of finite type. The quotient is not claimed to
be separated here.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

/-- A morphism of affine schemes that is bijective on global functions is an isomorphism. -/
theorem isIso_of_bijective_appTop {X Y : Scheme} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (hf : Function.Bijective f.appTop) : IsIso f := by
  have h1 : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hf
  have h2 : f = X.isoSpec.hom ≫ Spec.map f.appTop ≫ Y.isoSpec.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact Scheme.toSpecΓ_naturality f
  rw [h2]
  infer_instance

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

variable {B : Scheme} (b : B ⟶ Spec (CommRingCat.of K))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
  (Q : Over (Spec (CommRingCat.of K))) (q : Over.mk b ⟶ Q)

/-- The pullback of functions along the restriction of a morphism to an open. -/
theorem morphismRestrict_appTop_topIso_inv {X Y : Scheme} (f : X ⟶ Y) (T : Y.Opens)
    (r : Γ(Y, T)) :
    (f ∣_ T).appTop (T.topIso.inv r) = (f ⁻¹ᵁ T).topIso.inv (f.app T r) := by
  have h1 : T.topIso.hom ≫ f.app T = (f ∣_ T).appTop ≫ (f ⁻¹ᵁ T).topIso.hom := by
    rw [Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom, morphismRestrict_appTop]
    refine (Scheme.Hom.naturality f _).trans
      ((congrArg (f.app (T.ι ''ᵁ ⊤) ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact (congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _)
  apply (f ⁻¹ᵁ T).topIso.commRingCatIsoToRingEquiv.injective
  have h2 := ConcreteCategory.congr_hom h1 (T.topIso.inv r)
  have h3 : T.topIso.hom (T.topIso.inv r) = r :=
    ConcreteCategory.congr_hom T.topIso.inv_hom_id r
  have h4 : (f ⁻¹ᵁ T).topIso.hom ((f ⁻¹ᵁ T).topIso.inv (f.app T r)) = f.app T r :=
    ConcreteCategory.congr_hom (f ⁻¹ᵁ T).topIso.inv_hom_id _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h3] at h2
  exact h2.symm.trans h4.symm

variable [IsAlgClosed K] [LocallyOfFiniteType b]

/-- The restriction of an invariant morphism to the preimage of an open is invariant for the
restricted action. -/
theorem restrict_invariant (hinv : γ[𝐆, Over.mk b] ≫ q = snd 𝐆 (Over.mk b) ≫ q) (T : Q.left.Opens)
    (hst : let := action b
      ∀ (u : Kˣ) (y : closedPoints B), y.val ∈ q.left ⁻¹ᵁ T → (u • y).val ∈ q.left ⁻¹ᵁ T)
    (qT : Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b) ⟶ Over.mk (T.ι ≫ Q.hom)) (hqT : qT.left = q.left ∣_ T) :
    let := openAction b (q.left ⁻¹ᵁ T) hst
    let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b))
    act.smul ≫ qT = snd 𝔾 (Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b)) ≫ qT := by
  intro actO act
  let iO : Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b) ⟶ Over.mk b := Over.homMk (q.left ⁻¹ᵁ T).ι rfl
  let iT : Over.mk (T.ι ≫ Q.hom) ⟶ Q := Over.homMk T.ι rfl
  have hiT : Mono iT.left := inferInstanceAs (Mono T.ι)
  have hiT' : Mono iT := Over.mono_of_mono_left iT
  have hcomp : qT ≫ iT = iO ≫ q := by
    apply Over.OverMorphism.ext
    change qT.left ≫ T.ι = (q.left ⁻¹ᵁ T).ι ≫ q.left
    rw [hqT, morphismRestrict_ι]
  have heq : actO.smul ≫ iO = (𝐆 ◁ iO) ≫ γ[𝐆, Over.mk b] :=
    openActionMap_fac b (q.left ⁻¹ᵁ T) hst
  have h1 : actO.smul ≫ qT = snd 𝐆 _ ≫ qT := by
    rw [← cancel_mono iT, Category.assoc, Category.assoc, hcomp, ← Category.assoc, heq,
      Category.assoc, hinv, whiskerLeft_snd_assoc]
  change ((gmHom).hom.hom ▷ _ ≫ actO.smul) ≫ qT = _
  rw [Category.assoc, h1, whiskerRight_snd_assoc]

variable [IsReduced B]

/-- Suppose that the functions on the opens of the target of an invariant morphism are the invariant
functions on their preimages. Then every function of weight zero on the affine preimage of an open
is the pullback of a function. -/
theorem exists_app_eq_of_weight_zero (hinv : γ[𝐆, Over.mk b] ≫ q = snd 𝐆 (Over.mk b) ≫ q)
    (hsec : ∀ (O : Q.left.Opens), Function.Injective (q.left.app O) ∧
      ∀ (s : Γ(B, q.left ⁻¹ᵁ O)), SectionsAgree (γ[𝐆, Over.mk b]).left (snd 𝐆 (Over.mk b)).left s →
        ∃ t : Γ(Q.left, O), (q.left.app O) t = s)
    (T : Q.left.Opens) (hO : IsAffineOpen (q.left ⁻¹ᵁ T))
    (hst : let := action b
      ∀ (u : Kˣ) (y : closedPoints B), y.val ∈ q.left ⁻¹ᵁ T → (u • y).val ∈ q.left ⁻¹ᵁ T)
    {a : Γ((q.left ⁻¹ᵁ T).toScheme, ⊤)}
    (ha : let := openAction b (q.left ⁻¹ᵁ T) hst
      let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b))
      IsWeightFunction K (Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b)) 0 a) :
    ∃ r : Γ(Q.left, T), q.left.app T r = (q.left ⁻¹ᵁ T).topIso.hom a := by
  have hle : ∀ u : Kˣ, q.left ⁻¹ᵁ T ≤ (translation b u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ T := by
    intro u z hz
    change q.left ((translation b u).hom.left z) ∈ T
    have h1 : q.left ((translation b u).hom.left z) = q.left z :=
      congrArg (fun g : B ⟶ Q.left => g z)
        (congrArg Over.Hom.left (translation_comp_of_invariant b q hinv u))
    rw [h1]
    exact hz
  refine (hsec T).2 _ (sectionsAgree_of_translation b _ hle fun u => ?_)
  rw [translation_appLE_of_isWeightFunction b hO hst ha u (hle u), zpow_zero, Units.val_one,
    map_one, map_one, map_one, one_mul]

/-- Suppose that the functions on the opens of the target `Q` of an affine invariant morphism are
the invariant functions on their preimages. Then every affine open `T` of `Q` is contained in the
image and is locally of finite type over the base field. -/
theorem relative_quotient_chart [IsAffineHom q.left]
    (hinv : γ[𝐆, Over.mk b] ≫ q = snd 𝐆 (Over.mk b) ≫ q)
    (hsec : ∀ (O : Q.left.Opens), Function.Injective (q.left.app O) ∧
      ∀ (s : Γ(B, q.left ⁻¹ᵁ O)), SectionsAgree (γ[𝐆, Over.mk b]).left (snd 𝐆 (Over.mk b)).left s →
        ∃ t : Γ(Q.left, O), (q.left.app O) t = s)
    (T : Q.left.Opens) (hT : IsAffineOpen T) :
    (∀ y ∈ T, ∃ x, q.left x = y) ∧ LocallyOfFiniteType (T.ι ≫ Q.hom) := by
  have hst := stable_preimage_of_invariant b Q q hinv T
  have hO : IsAffineOpen (q.left ⁻¹ᵁ T) := hT.preimage q.left
  let actO := openAction b (q.left ⁻¹ᵁ T) hst
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b))
  have i₁ : IsAffine (Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b)).left := hO
  have i₂ : LocallyOfFiniteType (Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b)).hom :=
    inferInstanceAs (LocallyOfFiniteType ((q.left ⁻¹ᵁ T).ι ≫ b))
  have i₃ : IsAffine (Over.mk (T.ι ≫ Q.hom)).left := hT
  obtain ⟨N, n, hn, hNaff, hNft, -, hgood⟩ :=
    exists_affineGoodQuotient_of_isAffine K (Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b))
  let qT : Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b) ⟶ Over.mk (T.ι ≫ Q.hom) :=
    Over.homMk (q.left ∣_ T) (by
      change (q.left ∣_ T) ≫ T.ι ≫ Q.hom = (q.left ⁻¹ᵁ T).ι ≫ b
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
      exact congrArg ((q.left ⁻¹ᵁ T).ι ≫ ·) (Over.w q))
  have hn' : act.smul ≫ n = snd 𝔾 _ ≫ n := Over.OverMorphism.ext hn
  obtain ⟨t, ht⟩ := exists_factor_of_isAffine 𝔾 _ N (Over.mk (T.ι ≫ Q.hom)) act n hn' hgood qT
    (restrict_invariant b Q q hinv T hst qT rfl)
  have ht' : n.left ≫ t = q.left ∣_ T := ht
  have hninj : Function.Injective n.left.appTop :=
    (affineGoodQuotient_sectionwise 𝔾 _ N n hn hgood ⊤).1
  have hpull : ∀ r : Γ(Q.left, T), n.left.appTop (t.appTop (T.topIso.inv r)) =
      (q.left ⁻¹ᵁ T).topIso.inv (q.left.app T r) := by
    intro r
    rw [← morphismRestrict_appTop_topIso_inv, ← ht', Scheme.Hom.comp_appTop]
    rfl
  have hbij : Function.Bijective t.appTop := by
    constructor
    · intro r₁ r₂ hr
      have h1 : ∀ r : Γ(T.toScheme, ⊤), T.topIso.inv (T.topIso.hom r) = r := fun r =>
        ConcreteCategory.congr_hom T.topIso.hom_inv_id r
      have h2 := (hpull (T.topIso.hom r₁)).symm.trans
        ((congrArg n.left.appTop (((congrArg t.appTop (h1 r₁)).trans hr).trans
          (congrArg t.appTop (h1 r₂)).symm)).trans (hpull (T.topIso.hom r₂)))
      exact T.topIso.commRingCatIsoToRingEquiv.injective ((hsec T).1
        ((q.left ⁻¹ᵁ T).topIso.symm.commRingCatIsoToRingEquiv.injective h2))
    · intro c
      let : Algebra Γ(N.left, ⊤) Γ((Over.mk ((q.left ⁻¹ᵁ T).ι ≫ b)).left, ⊤) :=
        n.left.appTop.hom.toAlgebra
      obtain ⟨𝒜, _, h𝒜0, h𝒜⟩ := exists_weight_grading K _ N n hn hgood fun r => rfl
      obtain ⟨r, hr⟩ := exists_app_eq_of_weight_zero b Q q hinv hsec T hO hst
        ((h𝒜 0 _).mp ((h𝒜0 _).mpr ⟨c, rfl⟩))
      refine ⟨T.topIso.inv r, hninj ?_⟩
      rw [hpull, hr]
      exact ConcreteCategory.congr_hom (q.left ⁻¹ᵁ T).topIso.hom_inv_id _
  have htiso : IsIso t := isIso_of_bijective_appTop t hbij
  have hns : Surjective n.left := hgood.2.1
  constructor
  · intro y hy
    obtain ⟨x, hx⟩ := (n.left ≫ t).surjective ⟨y, hy⟩
    refine ⟨x.1, ?_⟩
    have h1 : T.ι ((q.left ∣_ T) x) = q.left ((q.left ⁻¹ᵁ T).ι x) := by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rw [ht'] at hx
    rw [hx] at h1
    exact h1.symm
  · have hepi : Epi n.left := epi_left_of_goodQuotient _ _ _ act n hn' hgood
    have h1 : t ≫ T.ι ≫ Q.hom = N.hom := by
      rw [← cancel_epi n.left, ← Category.assoc, ht']
      exact (Over.w qT).trans (Over.w n).symm
    have h2 : T.ι ≫ Q.hom = inv t ≫ N.hom := by rw [← h1, IsIso.inv_hom_id_assoc]
    rw [h2]
    infer_instance

/-- A relatively affine action of the rank-one torus on a variety over an algebraically closed field
has an affine good quotient which is integral and of finite type. -/
theorem exists_goodQuotient_of_relativelyAffine {B : Scheme} (b : B ⟶ Spec (CommRingCat.of K))
    [IsIntegral B] [LocallyOfFiniteType b] [QuasiCompact b]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
    (hRA : relativelyAffine (G := 𝐆) b) :
    ∃ (Q : Over (Spec (CommRingCat.of K))) (q : Over.mk b ⟶ Q)
      (_ : γ[𝐆, Over.mk b] ≫ q = snd 𝐆 (Over.mk b) ≫ q)
      (hq : (Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)).smul ≫ q =
        snd 𝔾 (Over.mk b) ≫ q),
      IsIntegral Q.left ∧ LocallyOfFiniteType Q.hom ∧ QuasiCompact Q.hom ∧
      affineGoodQuotient 𝔾 (Over.mk b) Q
        (Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)) q hq ∧
      ∀ (O : Q.left.Opens), Function.Injective (q.left.app O) ∧
        ∀ (s : Γ(B, q.left ⁻¹ᵁ O)),
          SectionsAgree (γ[𝐆, Over.mk b]).left (snd 𝐆 (Over.mk b)).left s →
          ∃ t : Γ(Q.left, O), (q.left.app O) t = s := by
  obtain ⟨Q₀, q₀, q, hinv, haff, hiso⟩ := (relativelyAffine_iff b).mp hRA
  let Q : Over (Spec (CommRingCat.of K)) := Over.mk q₀
  have hsec₀ := invariantFunctions_sectionwise 𝐆 (Over.mk b) Q q (congrArg Over.Hom.left hinv) hiso
  have hsec : ∀ (O : Q.left.Opens), Function.Injective (q.left.app O) ∧
      ∀ (s : Γ(B, q.left ⁻¹ᵁ O)), SectionsAgree (γ[𝐆, Over.mk b]).left (snd 𝐆 (Over.mk b)).left s →
        ∃ t : Γ(Q.left, O), (q.left.app O) t = s := fun O =>
    ⟨(hsec₀ O).1, fun s hs => (hsec₀ O).2 s (by
      rw [Scheme.Hom.app_eq_appLE]
      exact (sectionsAgree_iff _ _ s).1 hs _ _ _)⟩
  have hsurj : Function.Surjective q.left := fun y => by
    obtain ⟨T, hT, hy, -⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ (⊤ : Q.left.Opens) from trivial)
    exact (relative_quotient_chart b Q q hinv hsec T hT).1 y hy
  have hloc : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
  have hft : LocallyOfFiniteType Q.hom :=
    (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFiniteType)
      (fun T : Q.left.affineOpens => T.1) (iSup_affineOpens_eq_top Q.left)).mpr fun T =>
      (relative_quotient_chart b Q q hinv hsec T.1 T.2).2
  have hqc : QuasiCompact Q.hom := by
    rw [quasiCompact_iff_compactSpace]
    have hB : CompactSpace (Over.mk b).left := (quasiCompact_iff_compactSpace b).mp inferInstance
    exact ⟨hsurj.range_eq ▸ isCompact_range q.left.continuous⟩
  obtain ⟨hq, hgood⟩ := affineGoodQuotient_gm_of_sections q hinv haff hsurj hsec
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
  have hint : IsIntegral (Over.mk b).left := ‹IsIntegral B›
  exact ⟨Q, q, hinv, hq, isIntegral_of_affineGoodQuotient 𝔾 (Over.mk b) Q q hq hgood, hft, hqc,
    hgood, hsec⟩

end HodgeAtoms
