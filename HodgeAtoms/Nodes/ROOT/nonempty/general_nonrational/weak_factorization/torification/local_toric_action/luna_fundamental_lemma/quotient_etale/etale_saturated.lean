module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.quotient_reynolds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.field_points

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

set_option hygiene false in
local notation "𝔾" => (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X

set_option hygiene false in
local notation "𝐒" => Spec (CommRingCat.of K)

/-- At a point with closed `𝔾ₘ`-orbit, a neighbourhood on which an equivariant morphism is étale
can be taken to be the inverse image of a principal open of the good quotient. -/
theorem exists_basicOpen_etale_of_closed_orbit (K : Type u) [Field K] [_root_.IsAlgClosed K]
    [_root_.CharZero K] (V X Q : Over 𝐒) [IsAffine V.left] [LocallyOfFiniteType V.hom]
    [IsAffine Q.left] (actV : ModObj 𝔾 V) (actX : ModObj 𝔾 X)
    (qV : V ⟶ Q) (hqV : actV.smul ≫ qV = snd 𝔾 V ≫ qV)
    (hgoodV : affineGoodQuotient 𝔾 V Q actV qV hqV)
    (eta : V ⟶ X) (hEtaEquivariant : IsModHom 𝔾 eta)
    (p : 𝟙_ (Over 𝐒) ⟶ V)
    (hEtaleAt : ∃ O : V.left.Opens, Set.range p.left.base ⊆ (O : Set V.left) ∧
      Etale (O.ι ≫ eta.left))
    (hOrbit : IsClosed (Set.range (TauCeti.orbitMap 𝔾 p).left.base)) :
    ∃ a : Γ(Q.left, ⊤),
      Set.range (p ≫ qV).left.base ⊆ (Q.left.basicOpen a : Set Q.left) ∧
      Etale ((qV.left ⁻¹ᵁ Q.left.basicOpen a).ι ≫ eta.left) := by
  obtain ⟨O, hpO, hO⟩ := hEtaleAt
  let U : V.left.Opens := ⨆ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, (TauCeti.translation V t).hom.left ⁻¹ᵁ O
  -- the equivariant morphism is étale on all translates of `O`
  have hUet : Etale (U.ι ≫ eta.left) := by
    have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
    refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Etale.{u})
      (fun t : 𝟙_ (Over 𝐒) ⟶ 𝔾 => U.ι ⁻¹ᵁ ((TauCeti.translation V t).hom.left ⁻¹ᵁ O)) ?_).mpr
      fun t => ?_
    · rw [← Scheme.Hom.preimage_iSup]
      exact Scheme.Opens.ι_preimage_self U
    · let τ := (TauCeti.translation V t).hom.left
      let τX := TauCeti.translation X t
      have : IsIso τ := inferInstanceAs
        (IsIso ((Over.forget 𝐒).map (TauCeti.translation V t).hom))
      have hcomm : τ ≫ eta.left = eta.left ≫ τX.hom.left := by
        have h := congrArg CommaMorphism.left (TauCeti.translation_hom_comp t eta)
        exact h
      have hinv : τX.hom.left ≫ τX.inv.left = 𝟙 X.left :=
        congrArg CommaMorphism.left τX.hom_inv_id
      have h1 : Etale ((τ ⁻¹ᵁ O).ι ≫ eta.left) := by
        have h2 : (τ ⁻¹ᵁ O).ι ≫ eta.left = (τ ∣_ O) ≫ (O.ι ≫ eta.left) ≫ τX.inv.left := by
          rw [Category.assoc, morphismRestrict_ι_assoc, reassoc_of% hcomm, hinv, Category.comp_id]
        have : IsIso τX.inv.left := inferInstanceAs
          (IsIso ((Over.forget 𝐒).map τX.inv))
        rw [h2]
        infer_instance
      rw [← morphismRestrict_ι_assoc]
      infer_instance
  -- reading functions at `K`-points
  let T : Over 𝐒 := (Spec (CommRingCat.of K)).asOver 𝐒
  let pt0 : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have hread : ∀ (x : T ⟶ V) (f : Γ(V.left, ⊤)),
      x.left.appTop f = 0 ↔ x.left pt0 ∉ V.left.basicOpen f :=
    fieldPoint_appTop_eq_zero_iff K
  have hKpoint : ∀ (W : Over 𝐒) [LocallyOfFiniteType W.hom] (w : W.left),
      w ∈ closedPoints W.left → ∃ x : T ⟶ W, x.left pt0 = w :=
    fun W _ => exists_fieldPoint_of_mem_closedPoints K W
  -- translates by `K`-points
  obtain ⟨w, hwu⟩ := exists_unit_to_fieldPoint K
  have hstable : ∀ (g : T ⟶ 𝔾) (x : T ⟶ V), (g • x).left pt0 ∈ U → x.left pt0 ∈ U := by
    intro g x h
    obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    let g0 : 𝟙_ (Over 𝐒) ⟶ 𝔾 := w ≫ g
    have hg : toUnit T ≫ g0 = g := by
      rw [← Category.assoc, hwu, Category.id_comp]
    have hcomp : (g • x) ≫ (TauCeti.translation V t).hom =
        x ≫ (TauCeti.translation V (t * g0)).hom := by
      rw [TauCeti.comp_translation_hom, TauCeti.comp_translation_hom, MonObj.comp_mul, hg,
        mul_smul]
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨t * g0, ?_⟩
    have h1 := congrArg (fun f : T ⟶ V => f.left pt0) hcomp
    change (TauCeti.translation V (t * g0)).hom.left (x.left pt0) ∈ O
    change (TauCeti.translation V t).hom.left ((g • x).left pt0) =
      (TauCeti.translation V (t * g0)).hom.left (x.left pt0) at h1
    rw [← h1]
    exact ht
  -- the base point
  let xp : T ⟶ V := toUnit T ≫ p
  have hxpO : xp.left pt0 ∈ O := hpO ⟨(toUnit T).left pt0, rfl⟩
  have hxpU : xp.left pt0 ∈ U := by
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨1, ?_⟩
    have h1 : (TauCeti.translation V (1 : 𝟙_ (Over 𝐒) ⟶ 𝔾)).hom = 𝟙 V := by
      have h2 := TauCeti.comp_translation_hom (G := 𝔾) (𝟙 V) (1 : 𝟙_ (Over 𝐒) ⟶ 𝔾)
      rwa [Category.id_comp, MonObj.comp_one, one_smul] at h2
    change (TauCeti.translation V (1 : 𝟙_ (Over 𝐒) ⟶ 𝔾)).hom.left (xp.left pt0) ∈ O
    rw [h1]
    exact hxpO
  have horbit : ∀ g : T ⟶ 𝔾, (g • xp).left pt0 = (TauCeti.orbitMap 𝔾 p).left (g.left pt0) := by
    intro g
    have h : g ≫ TauCeti.orbitMap 𝔾 p = g • xp := by
      exact TauCeti.comp_orbitMap (𝔾) g p
    rw [← h]
    rfl
  -- the group scheme is of finite type
  have hGft : LocallyOfFiniteType (𝔾).hom := locallyOfFiniteType_multiplicativeGroupScheme K
  have : JacobsonSpace (𝔾).left := LocallyOfFiniteType.jacobsonSpace (𝔾).hom
  have : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace V.hom
  -- the complement of `U` does not meet the orbit
  have hdisj : (U : Set V.left)ᶜ ∩ Set.range (TauCeti.orbitMap 𝔾 p).left.base = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro v ⟨hvU, c, rfl⟩
    obtain ⟨c', hc', hcl⟩ := nonempty_inter_closedPoints
      (Z := (TauCeti.orbitMap 𝔾 p).left.base ⁻¹' (U : Set V.left)ᶜ) ⟨c, hvU⟩
      ((U.isOpen.isClosed_compl.preimage (TauCeti.orbitMap 𝔾 p).left.continuous).isLocallyClosed)
    obtain ⟨g, hg⟩ := hKpoint (𝔾) c' hcl
    apply hc'
    have h1 : (g • xp).left pt0 ∈ U → False := by
      rw [horbit, hg]
      exact hc'
    exact (h1 (hstable g⁻¹ (g • xp) (by rw [inv_smul_smul]; exact hxpU))).elim
  -- separate by invariant functions
  obtain ⟨R, hR1, -, hRzero⟩ := exists_reynolds_of_affineGoodQuotient K
    multiplicativeCharacterGroup
    (exists_injective_character_multiplicativeCharacterGroup K) V Q qV (congrArg CommaMorphism.left hqV) hgoodV
  let I : Set V.left → Ideal Γ(V.left, ⊤) := fun Y =>
    PrimeSpectrum.vanishingIdeal (V.left.isoSpec.hom '' Y)
  have hmemI : ∀ (Y : Set V.left) (f : Γ(V.left, ⊤)), f ∈ I Y →
      ∀ y ∈ Y, y ∉ V.left.basicOpen f := by
    intro Y f hf y hy hmem
    rw [← Scheme.toSpecΓ_preimage_basicOpen] at hmem
    exact hmem ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hf _ ⟨y, hy, rfl⟩)
  have hzero : ∀ Y : Set V.left, IsClosed Y →
      ∀ q ∈ PrimeSpectrum.zeroLocus (I Y : Set Γ(V.left, ⊤)), ∃ y ∈ Y, V.left.isoSpec.hom y = q := by
    intro Y hY q hq
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hq
    exact closure_minimal (Set.Subset.refl _)
      (V.left.isoSpec.hom.homeomorph.isClosedMap _ hY) hq
  have htop : I (U : Set V.left)ᶜ ⊔ I (Set.range (TauCeti.orbitMap 𝔾 p).left.base) = ⊤ := by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_sup,
      Set.eq_empty_iff_forall_notMem]
    rintro q ⟨h1, h2⟩
    obtain ⟨y1, hy1, e1⟩ := hzero _ U.isOpen.isClosed_compl q h1
    obtain ⟨y2, hy2, e2⟩ := hzero _ hOrbit q h2
    have : y1 = y2 := V.left.isoSpec.hom.homeomorph.injective (e1.trans e2.symm)
    subst this
    exact Set.eq_empty_iff_forall_notMem.mp hdisj y1 ⟨hy1, hy2⟩
  obtain ⟨z, hz, o, ho, hzo⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : Γ(V.left, ⊤))))
  refine ⟨R z, ?_, ?_⟩
  · have ho0 : xp.left.appTop (qV.left.appTop (R o)) = 0 := by
      refine hRzero xp o fun g => (hread _ _).mpr (hmemI _ _ ho _ ?_)
      rw [horbit]
      exact ⟨_, rfl⟩
    have h1 : xp.left.appTop (qV.left.appTop (R z)) = 1 := by
      have h2 : R z + R o = 1 := by rw [← map_add, hzo, hR1]
      have h3 := congrArg (fun f => xp.left.appTop (qV.left.appTop f)) h2
      simpa only [map_add, ho0, add_zero, map_one] using h3
    have h4 : xp.left pt0 ∈ V.left.basicOpen (qV.left.appTop (R z)) := by
      by_contra h5
      have : Nontrivial Γ(T.left, ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
      exact one_ne_zero (h1.symm.trans ((hread _ _).mpr h5))
    rw [← Scheme.preimage_basicOpen_top] at h4
    rintro _ ⟨y, rfl⟩
    have hy : y = (toUnit T).left pt0 := by
      have : Subsingleton (𝟙_ (Over 𝐒)).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
      exact Subsingleton.elim _ _
    rw [hy]
    exact h4
  · have hle : qV.left ⁻¹ᵁ Q.left.basicOpen (R z) ≤ U := by
      intro v hv
      by_contra hvU
      obtain ⟨v0, ⟨hv0U, hv0⟩, hcl⟩ := nonempty_inter_closedPoints
        (Z := (U : Set V.left)ᶜ ∩ (qV.left ⁻¹ᵁ Q.left.basicOpen (R z) : Set V.left))
        ⟨v, hvU, hv⟩ (U.isOpen.isClosed_compl.isLocallyClosed.inter
          (TopologicalSpace.Opens.isOpen _).isLocallyClosed)
      obtain ⟨x, hx⟩ := hKpoint V v0 hcl
      have h0 : x.left.appTop (qV.left.appTop (R z)) = 0 := by
        refine hRzero x z fun g => (hread _ _).mpr (hmemI _ _ hz _ fun h => ?_)
        apply hv0U
        rw [← hx]
        exact hstable g x h
      have h1 := (hread x _).mp h0
      rw [Scheme.preimage_basicOpen_top] at hv0
      exact h1 (hx.symm ▸ hv0)
    have h : (qV.left ⁻¹ᵁ Q.left.basicOpen (R z)).ι ≫ eta.left =
        V.left.homOfLE hle ≫ (U.ι ≫ eta.left) := by
      rw [Scheme.homOfLE_ι_assoc]
    rw [h]
    infer_instance

end HodgeAtoms
