module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u v

variable {X S : Scheme.{u}} {X' : Scheme.{u + 1}}

/-- `g'` is the lift of `g` on sections. -/
private def LiftCompat (g : X ⟶ S) (L : SchemeLiftDescription X X')
    (g' : X' ⟶ Spec (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)))) : Prop :=
  ∀ (U : X.Opens) (a : Γ(S, ⊤)),
    X'.presheaf.map (homOfLE (le_top : L.up U ≤ ⊤)).op
      (g'.appTop ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)))).inv (ULift.up a))) =
    L.sec U (g.appLE ⊤ U le_top a)

/-- The lift of a basic open is the basic open of the lifted section. -/
private theorem liftBasicOpen (L : SchemeLiftDescription X X') (U : X.Opens) (s : Γ(X, U)) :
    L.up (X.basicOpen s) = X'.basicOpen (L.sec U s) := by
  apply le_antisymm
  · have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le s)).op s) :=
      X.toRingedSpace.isUnit_res_basicOpen s
    have hu' := hu.map (L.sec (X.basicOpen s))
    rw [L.sec_res] at hu'
    have h := X'.basicOpen_of_isUnit hu'
    rw [Scheme.basicOpen_res] at h
    exact h.ge.trans inf_le_right
  · obtain ⟨W, hW⟩ : ∃ W : X.Opens, L.up W = X'.basicOpen (L.sec U s) := by
      refine ⟨⟨L.pt '' (X'.basicOpen (L.sec U s) : Set X'),
        L.pt.isOpenMap _ (X'.basicOpen (L.sec U s)).isOpen⟩, ?_⟩
      ext y
      refine (L.mem_up _ y).trans ⟨?_, fun hy => ⟨y, hy, rfl⟩⟩
      rintro ⟨z, hz, h⟩
      exact L.pt.injective h ▸ hz
    have hWU : W ≤ U := fun x hx => by
      have h1 : L.pt.symm x ∈ L.up W := (L.mem_up _ _).2 (by rwa [L.pt.apply_symm_apply])
      rw [hW] at h1
      have h2 := (L.mem_up _ _).1 (X'.basicOpen_le _ h1)
      rwa [L.pt.apply_symm_apply] at h2
    rw [← hW]
    apply L.up_mono
    have hu : IsUnit (X'.presheaf.map (homOfLE (L.up_mono hWU)).op (L.sec U s)) := by
      have h0 : IsUnit (X'.presheaf.map (homOfLE (X'.basicOpen_le (L.sec U s))).op (L.sec U s)) :=
        X'.toRingedSpace.isUnit_res_basicOpen (L.sec U s)
      have h1 := h0.map (X'.presheaf.map (homOfLE hW.le).op).hom
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp] at h1
      exact h1
    rw [← L.sec_res] at hu
    have hu2 : IsUnit (X.presheaf.map (homOfLE hWU).op s) := by
      have h := hu.map (L.sec W).symm
      rwa [RingEquiv.symm_apply_apply] at h
    have h := X.basicOpen_of_isUnit hu2
    rw [Scheme.basicOpen_res] at h
    exact h.ge.trans inf_le_right

/-- The lift of `g` to a morphism from the lifted scheme to the lifted affine base. -/
private theorem liftMorphism (g : X ⟶ S) (L : SchemeLiftDescription X X') :
    ∃ g' : X' ⟶ Spec (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤))), LiftCompat g L g' := by
  have htop : (⊤ : X'.Opens) ≤ L.up ⊤ := fun x _ => (L.mem_up _ _).2 trivial
  let φ : CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)) ⟶ Γ(X', ⊤) :=
    CommRingCat.ofHom ((X'.presheaf.map (homOfLE htop).op).hom.comp
      ((L.sec ⊤).toRingHom.comp ((g.appLE ⊤ ⊤ le_top).hom.comp ULift.ringEquiv.toRingHom)))
  refine ⟨X'.toSpecΓ ≫ Spec.map φ, fun U a => ?_⟩
  have happ : (X'.toSpecΓ ≫ Spec.map φ).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)))).inv (ULift.up a)) =
      φ (ULift.up a) := by
    have h : (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)))).inv ≫
        (X'.toSpecΓ ≫ Spec.map φ).appTop = φ := by
      rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Iso.inv_comp_eq,
        Scheme.ΓSpecIso_naturality]
    exact ConcreteCategory.congr_hom h (ULift.up a)
  rw [happ]
  have h1 : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (g.appLE ⊤ ⊤ le_top a) =
      g.appLE ⊤ U le_top a :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_map g _ (homOfLE (le_top : U ≤ ⊤)).op) a
  rw [← h1, L.sec_res]
  change X'.presheaf.map (homOfLE (le_top : L.up U ≤ ⊤)).op
      (X'.presheaf.map (homOfLE htop).op (L.sec ⊤ (g.appLE ⊤ ⊤ le_top a))) = _
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

/-- On an affine open the lifted morphism is the spectrum of the lifted ring map. -/
private theorem liftFromSpec (g : X ⟶ S) (L : SchemeLiftDescription X X')
    (g' : X' ⟶ Spec (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)))) (hg' : LiftCompat g L g')
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ β : CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)) ⟶ Γ(X', L.up U),
      (L.affine U hU).fromSpec ≫ g' = Spec.map β ∧
      ∀ a : Γ(S, ⊤), β (ULift.up a) = L.sec U (g.appLE ⊤ U le_top a) := by
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)))).inv ≫
    g'.appLE ⊤ (L.up U) le_top, ?_, fun a => hg' U a⟩
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact (IsAffineOpen.SpecMap_appLE_fromSpec g' (isAffineOpen_top _) (L.affine U hU) le_top).symm

/-- A morphism from an affine scheme into an affine open is the spectrum of its ring map. -/
private theorem specMap_appLE_fromSpec_eq {Y : Scheme.{v}} {F : CommRingCat.{v}} (m : Spec F ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ m ⁻¹ᵁ U) :
    Spec.map (m.appLE U ⊤ h ≫ (Scheme.ΓSpecIso F).hom) ≫ hU.fromSpec = m := by
  rw [Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec m hU (isAffineOpen_top _), IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
    Category.id_comp]

/-- A point given by a field lies in a basic open exactly when the section does not vanish
in the field. -/
private theorem fieldPoint_mem_basicOpen {Y : Scheme.{v}} {F : Type v} [Field F] {U : Y.Opens}
    (hU : IsAffineOpen U) (c : Γ(Y, U) ⟶ CommRingCat.of F) (z : Spec (CommRingCat.of F))
    (s : Γ(Y, U)) :
    (Spec.map c ≫ hU.fromSpec) z ∈ Y.basicOpen s ↔ c s ≠ 0 := by
  have h : (Spec.map c) z ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen s ↔ c s ≠ 0 := by
    rw [hU.fromSpec_preimage_basicOpen]
    change c s ∉ z.asIdeal ↔ c s ≠ 0
    have hz : z.asIdeal = ⊥ := by
      rcases Ideal.eq_bot_or_top z.asIdeal with h | h
      · exact h
      · exact absurd h z.isPrime.ne_top
    rw [hz, Ideal.mem_bot]
  exact h

/-- The lift of a proper morphism to an affine scheme satisfies the existence part of the
valuative criterion. -/
private theorem liftExistence (g : X ⟶ S) [IsAffine S] [IsProper g]
    (L : SchemeLiftDescription X X')
    (g' : X' ⟶ Spec (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)))) (hg' : LiftCompat g L g') :
    ValuativeCriterion.Existence g' := by
  intro sq
  let z₁ : Spec (CommRingCat.of sq.K) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum sq.K)
  have hfield : ∀ {Y : Scheme.{u + 1}} (m : Spec (CommRingCat.of sq.K) ⟶ Y) (V : Y.Opens),
      m z₁ ∈ V → ⊤ ≤ m ⁻¹ᵁ V := by
    intro Y m V h w _
    have hw : w = z₁ := by
      haveI : Subsingleton (PrimeSpectrum sq.K) := inferInstance
      exact Subsingleton.elim (α := PrimeSpectrum sq.K) _ _
    rw [hw]
    exact h
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
    (show L.pt (sq.i₁ z₁) ∈ (⊤ : X.Opens) from trivial)
  have h1 : ⊤ ≤ sq.i₁ ⁻¹ᵁ L.up U := hfield sq.i₁ _ ((L.mem_up _ _).2 hxU)
  let ρ₁ : Γ(X', L.up U) ⟶ CommRingCat.of sq.K :=
    sq.i₁.appLE (L.up U) ⊤ h1 ≫ (Scheme.ΓSpecIso (CommRingCat.of sq.K)).hom
  have hi₁ : Spec.map ρ₁ ≫ (L.affine U hU).fromSpec = sq.i₁ :=
    specMap_appLE_fromSpec_eq sq.i₁ (L.affine U hU) h1
  let ρ : Γ(X, U) →+* sq.K := ρ₁.hom.comp (L.sec U).toRingHom
  haveI : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  let Q := Γ(X, U) ⧸ RingHom.ker ρ
  let K₀ := FractionRing Q
  have hinj : Function.Injective (RingHom.kerLift ρ) := RingHom.kerLift_injective ρ
  let j : K₀ →+* sq.K := IsFractionRing.lift hinj
  let c : Γ(X, U) →+* K₀ := (algebraMap Q K₀).comp (Ideal.Quotient.mk _)
  have hjc : ∀ s, j (c s) = ρ s := fun s => by
    change IsFractionRing.lift hinj (algebraMap Q K₀ (Ideal.Quotient.mk _ s)) = ρ s
    rw [IsFractionRing.lift_algebraMap]
    rfl
  let A : ValuationSubring sq.K :=
    { toSubring := (algebraMap sq.R sq.K).range
      mem_or_inv_mem' := fun z => ValuationRing.isInteger_or_isInteger sq.R z }
  let V₀ : ValuationSubring K₀ := A.comap j
  have hR : Function.Injective (algebraMap sq.R sq.K) := IsFractionRing.injective sq.R sq.K
  let eR : sq.R ≃+* (algebraMap sq.R sq.K).range :=
    RingEquiv.ofBijective (algebraMap sq.R sq.K).rangeRestrict
      ⟨fun a b h => hR (congrArg Subtype.val h),
        (algebraMap sq.R sq.K).rangeRestrict_surjective⟩
  let ι₀ : V₀ →+* sq.R := eR.symm.toRingHom.comp
    (RingHom.codRestrict (j.comp V₀.subtype) (algebraMap sq.R sq.K).range (fun z => z.2))
  have hι₀ : ∀ z : V₀, algebraMap sq.R sq.K (ι₀ z) = j z.1 := fun z =>
    congrArg Subtype.val (eR.apply_symm_apply
      (RingHom.codRestrict (j.comp V₀.subtype) (algebraMap sq.R sq.K).range (fun z => z.2) z))
  obtain ⟨r₂, hr₂⟩ : ∃ r₂ : CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)) ⟶ CommRingCat.of sq.R,
      Spec.map r₂ = sq.i₂ := ⟨Spec.preimage sq.i₂, Spec.map_preimage _⟩
  obtain ⟨β, hβ, hβa⟩ := liftFromSpec g L g' hg' U hU
  have hsq : β ≫ ρ₁ = r₂ ≫ CommRingCat.ofHom (algebraMap sq.R sq.K) := by
    apply Spec.map_injective
    rw [Spec.map_comp β ρ₁, Spec.map_comp r₂, hr₂, ← hβ, ← Category.assoc, hi₁]
    exact sq.commSq.w
  have hbase : ∀ a : Γ(S, ⊤),
      j (c (g.appLE ⊤ U le_top a)) = algebraMap sq.R sq.K (r₂ (ULift.up a)) := by
    intro a
    have h := ConcreteCategory.congr_hom hsq (ULift.up a)
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, hβa] at h
    rw [hjc]
    exact h
  let σ : Γ(S, ⊤) →+* V₀ := RingHom.codRestrict (c.comp (g.appLE ⊤ U le_top).hom) V₀.toSubring
    (fun a => ⟨r₂ (ULift.up a), (hbase a).symm⟩)
  let m : Spec (CommRingCat.of K₀) ⟶ X := Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec
  let n : Spec (CommRingCat.of V₀) ⟶ S := Spec.map (CommRingCat.ofHom σ) ≫ S.isoSpec.inv
  have hmn : m ≫ g = Spec.map (CommRingCat.ofHom (algebraMap V₀ K₀)) ≫ n := by
    dsimp only [m, n]
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top S) hU le_top,
      IsAffineOpen.fromSpec_top, ← Category.assoc, ← Spec.map_comp, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  have hex : ValuativeCriterion.Existence g := by
    have h : UniversallyClosed g := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  obtain ⟨⟨ℓ, hℓl, -⟩⟩ := (hex { R := V₀, K := K₀, i₁ := m, i₂ := n, commSq := ⟨hmn⟩ }).exists_lift
  change Spec.map (CommRingCat.ofHom (algebraMap V₀ K₀)) ≫ ℓ = m at hℓl
  change Spec (CommRingCat.of V₀) ⟶ X at ℓ
  obtain ⟨U', hU', hy', -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
    (show ℓ (IsLocalRing.closedPoint V₀) ∈ (⊤ : X.Opens) from trivial)
  have hℓ : ⊤ ≤ ℓ ⁻¹ᵁ U' := ((IsLocalRing.closedPoint_mem_iff (ℓ ⁻¹ᵁ U')).1 hy').ge
  let τ : Γ(X, U') ⟶ CommRingCat.of V₀ :=
    ℓ.appLE U' ⊤ hℓ ≫ (Scheme.ΓSpecIso (CommRingCat.of V₀)).hom
  have hτ : Spec.map τ ≫ hU'.fromSpec = ℓ := specMap_appLE_fromSpec_eq ℓ hU' hℓ
  have hm' : Spec.map (τ ≫ CommRingCat.ofHom (algebraMap V₀ K₀)) ≫ hU'.fromSpec = m := by
    rw [Spec.map_comp, Category.assoc, hτ, hℓl]
  let z₀ : Spec (CommRingCat.of K₀) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K₀)
  have hyU : m z₀ ∈ U := hU.range_fromSpec.le ⟨_, rfl⟩
  have hyU' : m z₀ ∈ U' := by
    rw [← hm']
    exact hU'.range_fromSpec.le ⟨_, rfl⟩
  obtain ⟨W, hW, hyW, hWUU'⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
    (show m z₀ ∈ U ⊓ U' from ⟨hyU, hyU'⟩)
  have hWU : W ≤ U := hWUU'.trans inf_le_left
  have hWU' : W ≤ U' := hWUU'.trans inf_le_right
  have hmW : ⊤ ≤ m ⁻¹ᵁ W := fun w _ => by
    have hw : w = z₀ := by
      haveI : Subsingleton (PrimeSpectrum K₀) := inferInstance
      exact Subsingleton.elim (α := PrimeSpectrum K₀) _ _
    rw [hw]
    exact hyW
  let cW : Γ(X, W) ⟶ CommRingCat.of K₀ :=
    m.appLE W ⊤ hmW ≫ (Scheme.ΓSpecIso (CommRingCat.of K₀)).hom
  have hcW : Spec.map cW ≫ hW.fromSpec = m := specMap_appLE_fromSpec_eq m hW hmW
  have hres : ∀ (V : X.Opens) (hV : IsAffineOpen V) (h : W ≤ V) (t : Γ(X, V) ⟶ CommRingCat.of K₀),
      Spec.map t ≫ hV.fromSpec = m → t = X.presheaf.map (homOfLE h).op ≫ cW := by
    intro V hV h t ht
    apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, ht, Spec.map_comp, Category.assoc,
      IsAffineOpen.map_fromSpec hV hW, hcW]
  have hc : CommRingCat.ofHom c = X.presheaf.map (homOfLE hWU).op ≫ cW := hres U hU hWU _ rfl
  have hτc : τ ≫ CommRingCat.ofHom (algebraMap V₀ K₀) = X.presheaf.map (homOfLE hWU').op ≫ cW :=
    hres U' hU' hWU' _ hm'
  have hc_apply : ∀ s, c s = cW (X.presheaf.map (homOfLE hWU).op s) := fun s =>
    ConcreteCategory.congr_hom hc s
  have hτ_apply : ∀ s, (τ s).1 = cW (X.presheaf.map (homOfLE hWU').op s) := fun s =>
    ConcreteCategory.congr_hom hτc s
  have hxy : L.pt (sq.i₁ z₁) = m z₀ := by
    have key : ∀ s : Γ(X, U), L.pt (sq.i₁ z₁) ∈ X.basicOpen s ↔ m z₀ ∈ X.basicOpen s := by
      intro s
      have e1 : L.pt (sq.i₁ z₁) ∈ X.basicOpen s ↔ ρ s ≠ 0 := by
        rw [← L.mem_up, liftBasicOpen L U s, ← hi₁]
        exact fieldPoint_mem_basicOpen (L.affine U hU) ρ₁ z₁ (L.sec U s)
      have e2 : m z₀ ∈ X.basicOpen s ↔ c s ≠ 0 :=
        fieldPoint_mem_basicOpen hU (CommRingCat.ofHom c) z₀ s
      rw [e1, e2, ← hjc, ne_eq, ne_eq, map_eq_zero]
    obtain ⟨p, hp⟩ := hU.range_fromSpec.ge hxU
    obtain ⟨q, hq⟩ := hU.range_fromSpec.ge hyU
    have hpq : p = q := by
      apply PrimeSpectrum.ext
      ext s
      have h := key s
      rw [← hp, ← hq] at h
      change p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen s ↔ q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen s at h
      rw [hU.fromSpec_preimage_basicOpen] at h
      exact not_iff_not.1 h
    rw [← hp, ← hq, hpq]
  let w : Γ(X', L.up W) ⟶ CommRingCat.of sq.K :=
    CommRingCat.ofHom (j.comp (cW.hom.comp (L.sec W).symm.toRingHom))
  have hglue : ∀ (V : X.Opens) (hV : IsAffineOpen V) (h : W ≤ V)
      (t : Γ(X', L.up V) ⟶ CommRingCat.of sq.K),
      (∀ s, t (L.sec V s) = j (cW (X.presheaf.map (homOfLE h).op s))) →
      Spec.map t ≫ (L.affine V hV).fromSpec = Spec.map w ≫ (L.affine W hW).fromSpec := by
    intro V hV h t ht
    have htw : t = X'.presheaf.map (homOfLE (L.up_mono h)).op ≫ w := by
      ext y
      obtain ⟨s, rfl⟩ := (L.sec V).surjective y
      rw [ht]
      change _ = j (cW ((L.sec W).symm
        (X'.presheaf.map (homOfLE (L.up_mono h)).op (L.sec V s))))
      rw [← L.sec_res, RingEquiv.symm_apply_apply]
    rw [htw, Spec.map_comp, Category.assoc,
      IsAffineOpen.map_fromSpec (L.affine V hV) (L.affine W hW)]
  let θ : Γ(X', L.up U') ⟶ CommRingCat.of sq.R :=
    CommRingCat.ofHom (ι₀.comp (τ.hom.comp (L.sec U').symm.toRingHom))
  have hθ : ∀ s, θ (L.sec U' s) = ι₀ (τ s) := fun s => by
    change ι₀ (τ ((L.sec U').symm (L.sec U' s))) = _
    rw [RingEquiv.symm_apply_apply]
  have hleft : Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫
      (Spec.map θ ≫ (L.affine U' hU').fromSpec) = sq.i₁ := by
    rw [← Category.assoc, ← Spec.map_comp, ← hi₁]
    refine (hglue U' hU' hWU' _ (fun s => ?_)).trans (hglue U hU hWU ρ₁ (fun s => ?_)).symm
    · rw [CategoryTheory.comp_apply, hθ]
      change algebraMap sq.R sq.K (ι₀ (τ s)) = _
      rw [hι₀, hτ_apply]
    · change ρ s = _
      rw [← hjc, hc_apply]
  have hright : (Spec.map θ ≫ (L.affine U' hU').fromSpec) ≫ g' = sq.i₂ := by
    obtain ⟨β', hβ', hβa'⟩ := liftFromSpec g L g' hg' U' hU'
    rw [Category.assoc, hβ', ← Spec.map_comp, ← hr₂]
    congr 1
    ext ⟨a⟩
    apply hR
    rw [CategoryTheory.comp_apply, hβa', hθ, hι₀, hτ_apply, ← hbase, hc_apply]
    congr 2
    exact ConcreteCategory.congr_hom
      ((Scheme.Hom.appLE_map g _ (homOfLE hWU').op).trans
        (Scheme.Hom.appLE_map g _ (homOfLE hWU).op).symm) a
  exact CommSq.HasLift.mk' { l := Spec.map θ ≫ (L.affine U' hU').fromSpec
                             fac_left := hleft
                             fac_right := hright }

/-- The lift of a morphism locally of finite type to an affine scheme is locally of finite
type. -/
private theorem liftLocallyOfFiniteType (g : X ⟶ S) [IsAffine S] [LocallyOfFiniteType g]
    (L : SchemeLiftDescription X X')
    (g' : X' ⟶ Spec (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)))) (hg' : LiftCompat g L g') :
    LocallyOfFiniteType g' := by
  haveI := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun U : X.affineOpens => L.up U.1) ?_ (fun U => ?_)
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨V, hV, hxV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
      (show L.pt x ∈ (⊤ : X.Opens) from trivial)
    exact Opens.mem_iSup.2 ⟨⟨V, hV⟩, (L.mem_up V x).2 hxV⟩
  · obtain ⟨β, hβ, hβa⟩ := liftFromSpec g L g' hg' U.1 U.2
    have hft : (g.appLE ⊤ U.1 le_top).hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) g inferInstance
        ⟨⊤, isAffineOpen_top S⟩ U le_top
    have hβft : β.hom.FiniteType := by
      have e : β.hom = (L.sec U.1).toRingHom.comp
          ((g.appLE ⊤ U.1 le_top).hom.comp ULift.ringEquiv.toRingHom) := by
        ext ⟨a⟩
        exact hβa a
      rw [e]
      exact (RingHom.FiniteType.of_surjective _ (L.sec U.1).surjective).comp
        (hft.comp (RingHom.FiniteType.of_surjective _ ULift.ringEquiv.surjective))
    have : LocallyOfFiniteType (Spec.map β) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 hβft
    have e : (L.up U.1).ι ≫ g' = (L.affine U.1 U.2).isoSpec.hom ≫ Spec.map β := by
      rw [← hβ, ← IsAffineOpen.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]
    rw [e]
    infer_instance

/-- The fibres of the lifted morphism have the same dimension bound. -/
private theorem liftFibreDim (g : X ⟶ S) [IsAffine S] (L : SchemeLiftDescription X X')
    (g' : X' ⟶ Spec (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)))) (hg' : LiftCompat g L g') {d : ℕ}
    (hfib : ∀ s : S, topologicalKrullDim (g.fiber s) ≤ (d : WithBot ℕ∞)) :
    ∀ p, topologicalKrullDim (g'.fiber p) ≤ (d : WithBot ℕ∞) := by
  intro p
  let B := CommRingCat.of (ULift.{u + 1} Γ(S, ⊤))
  have hbasic : ∀ (x' : X') (a : Γ(S, ⊤)),
      g' x' ∈ PrimeSpectrum.basicOpen (ULift.up.{u + 1} a) ↔ g (L.pt x') ∈ S.basicOpen a := by
    intro x' a
    have e1 : g' x' ∈ PrimeSpectrum.basicOpen (ULift.up.{u + 1} a) ↔
        x' ∈ X'.basicOpen (g'.appTop ((Scheme.ΓSpecIso B).inv (ULift.up a))) := by
      have e := Scheme.preimage_basicOpen g' (U := ⊤) ((Scheme.ΓSpecIso B).inv (ULift.up a))
      rw [basicOpen_eq_of_affine] at e
      exact iff_of_eq (congrArg (fun V : X'.Opens => x' ∈ V) e)
    have e2 : g (L.pt x') ∈ S.basicOpen a ↔
        L.pt x' ∈ X.basicOpen (g.appLE ⊤ ⊤ le_top a) := by
      change L.pt x' ∈ g ⁻¹ᵁ S.basicOpen a ↔ _
      rw [Scheme.preimage_basicOpen]
      have : g.appLE ⊤ ⊤ le_top = g.app ⊤ := (Scheme.Hom.app_eq_appLE g).symm
      rw [this]
      rfl
    have htop : x' ∈ L.up ⊤ := (L.mem_up _ _).2 trivial
    rw [e1, e2, ← L.mem_up, liftBasicOpen L ⊤, ← hg' ⊤ a, Scheme.basicOpen_res]
    exact ⟨fun h => ⟨htop, h⟩, fun h => h.2⟩
  let e0 : PrimeSpectrum (ULift.{u + 1} Γ(S, ⊤)) := p
  let q : PrimeSpectrum Γ(S, ⊤) := PrimeSpectrum.comap ULift.ringEquiv.symm.toRingHom e0
  let s : S := S.isoSpec.inv q
  have hsbasic : ∀ a : Γ(S, ⊤), s ∈ S.basicOpen a ↔
      p ∈ PrimeSpectrum.basicOpen (ULift.up.{u + 1} a) := by
    intro a
    have h : S.toSpecΓ s = q := by
      change (S.isoSpec.inv ≫ S.isoSpec.hom) q = q
      rw [Iso.inv_hom_id]
      rfl
    rw [← Scheme.toSpecΓ_preimage_basicOpen]
    change S.toSpecΓ s ∈ PrimeSpectrum.basicOpen a ↔ _
    rw [h]
    rfl
  have hpt : ∀ x' : X', g' x' = p ↔ g (L.pt x') = s := by
    intro x'
    constructor
    · intro h
      have : S.toSpecΓ (g (L.pt x')) = S.toSpecΓ s := by
        apply PrimeSpectrum.ext
        ext a
        have h2 : g (L.pt x') ∈ S.basicOpen a ↔ s ∈ S.basicOpen a := by
          rw [← hbasic, hsbasic, h]
        rw [← Scheme.toSpecΓ_preimage_basicOpen] at h2
        exact not_iff_not.1 h2
      have hinj : Function.Injective S.toSpecΓ := by
        rw [← Scheme.isoSpec_hom]
        exact (Scheme.homeoOfIso S.isoSpec).injective
      exact hinj this
    · intro h
      change (g' x' : PrimeSpectrum (ULift.{u + 1} Γ(S, ⊤))) = e0
      apply PrimeSpectrum.ext
      ext ⟨a⟩
      have h2 : g' x' ∈ PrimeSpectrum.basicOpen (ULift.up.{u + 1} a) ↔
          p ∈ PrimeSpectrum.basicOpen (ULift.up.{u + 1} a) := by
        rw [hbasic, h, hsbasic]
      exact not_iff_not.1 h2
  have hset : ⇑g' ⁻¹' {p} = L.pt ⁻¹' (⇑g ⁻¹' {s}) := by
    ext x'
    exact hpt x'
  rw [IsHomeomorph.topologicalKrullDim_eq _ (g'.fiberHomeo p).isHomeomorph,
    IsHomeomorph.topologicalKrullDim_eq _ (L.pt.sets hset).isHomeomorph,
    ← IsHomeomorph.topologicalKrullDim_eq _ (g.fiberHomeo s).isHomeomorph]
  exact hfib s

/-- Sections of the lifted scheme on two lifted opens generate the sections on the
intersection when the original sections do. -/
private theorem liftSectionTensor (L : SchemeLiftDescription X X') (U V : X.Opens)
    (hinf : L.up U ⊓ L.up V = L.up (U ⊓ V))
    (h0 : Function.Surjective (Stacks.AlgebraicGeometry.sectionTensorMap X U V)) :
    Function.Surjective (Stacks.AlgebraicGeometry.sectionTensorMap X' (L.up U) (L.up V)) := by
  have hle : L.up U ⊓ L.up V ≤ L.up (U ⊓ V) := hinf.le
  have hge : L.up (U ⊓ V) ≤ L.up U ⊓ L.up V := hinf.ge
  have key : ∀ t : TensorProduct ℤ Γ(X, U) Γ(X, V),
      ∃ t' : TensorProduct ℤ Γ(X', L.up U) Γ(X', L.up V),
        Stacks.AlgebraicGeometry.sectionTensorMap X' (L.up U) (L.up V) t' =
          X'.presheaf.map (homOfLE hle).op
            (L.sec (U ⊓ V) (Stacks.AlgebraicGeometry.sectionTensorMap X U V t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      refine ⟨(L.sec U a) ⊗ₜ[ℤ] (L.sec V b), ?_⟩
      have h1 : Stacks.AlgebraicGeometry.sectionTensorMap X U V (a ⊗ₜ[ℤ] b) =
          X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a *
            X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b := rfl
      have h2 : Stacks.AlgebraicGeometry.sectionTensorMap X' (L.up U) (L.up V)
            ((L.sec U a) ⊗ₜ[ℤ] (L.sec V b)) =
          X'.presheaf.map (homOfLE (inf_le_left : L.up U ⊓ L.up V ≤ L.up U)).op (L.sec U a) *
            X'.presheaf.map (homOfLE (inf_le_right : L.up U ⊓ L.up V ≤ L.up V)).op (L.sec V b) :=
        rfl
      rw [h1, h2, map_mul, map_mul, L.sec_res, L.sec_res, ← CategoryTheory.comp_apply,
        ← CategoryTheory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
      rfl
    | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by simp only [map_add, hx', hy']⟩
  intro z
  obtain ⟨t, ht⟩ := h0 ((L.sec (U ⊓ V)).symm (X'.presheaf.map (homOfLE hge).op z))
  obtain ⟨t', ht'⟩ := key t
  refine ⟨t', ?_⟩
  rw [ht', ht, RingEquiv.apply_symm_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp]
  have : (homOfLE hge).op ≫ (homOfLE hle).op = 𝟙 _ := Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id]
  rfl

/-- The lift of a separated morphism to an affine scheme is separated. -/
private theorem liftIsSeparated (g : X ⟶ S) [IsAffine S] [IsSeparated g]
    (L : SchemeLiftDescription X X')
    (g' : X' ⟶ Spec (CommRingCat.of (ULift.{u + 1} Γ(S, ⊤)))) : IsSeparated g' := by
  refine Stacks.AlgebraicGeometry.isSeparated_of_affine_intersections g' fun x₁ x₂ _ => ?_
  obtain ⟨U, hU, h₁, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
    (show L.pt x₁ ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, h₂, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
    (show L.pt x₂ ∈ (⊤ : X.Opens) from trivial)
  have hinf : L.up U ⊓ L.up V = L.up (U ⊓ V) := by
    ext x
    exact (and_congr (L.mem_up U x) (L.mem_up V x)).trans (L.mem_up (U ⊓ V) x).symm
  refine ⟨L.up U, L.up V, ⊤, (L.mem_up U x₁).2 h₁, (L.mem_up V x₂).2 h₂, L.affine U hU,
    L.affine V hV, isAffineOpen_top _, le_top, le_top, ?_, ?_⟩
  · rw [hinf]
    exact L.affine _ (Stacks.AlgebraicGeometry.isAffineOpen_inf_of_isSeparated g hU hV)
  · exact liftSectionTensor L U V hinf
      (Stacks.AlgebraicGeometry.sectionTensorMap_surjective_of_isSeparated g U V hU hV ⊤
        (isAffineOpen_top S) le_top le_top)

/-- A proper morphism to an affine scheme, with fibres of dimension at most `d`, lifts to a
proper morphism from the universe lift of its source to an affine scheme one universe up, with
the same fibre dimension bound. -/
theorem exists_isProper_schemeULift {X S : Scheme.{u}} [IsAffine S] (g : X ⟶ S) [IsProper g]
    {d : ℕ} (hfib : ∀ s : S, topologicalKrullDim (g.fiber s) ≤ (d : WithBot ℕ∞)) :
    ∃ (B : CommRingCat.{u + 1}) (g' : schemeULift X ⟶ Spec B), IsProper g' ∧
      ∀ s : Spec B, topologicalKrullDim (g'.fiber s) ≤ (d : WithBot ℕ∞) := by
  obtain ⟨L⟩ := nonempty_schemeULift_liftDescription X
  obtain ⟨g', hg'⟩ := liftMorphism g L
  haveI : CompactSpace X := (quasiCompact_iff_compactSpace g).1 inferInstance
  haveI : CompactSpace (schemeULift X) := L.pt.symm.compactSpace
  haveI : QuasiCompact g' := (quasiCompact_iff_compactSpace g').2 inferInstance
  haveI : IsSeparated g' := liftIsSeparated g L g'
  haveI : LocallyOfFiniteType g' := liftLocallyOfFiniteType g L g' hg'
  haveI : UniversallyClosed g' :=
    UniversallyClosed.of_valuativeCriterion g' (liftExistence g L g' hg')
  exact ⟨_, g', { }, liftFibreDim g L g' hg' hfib⟩

end HodgeAtoms.Stack
