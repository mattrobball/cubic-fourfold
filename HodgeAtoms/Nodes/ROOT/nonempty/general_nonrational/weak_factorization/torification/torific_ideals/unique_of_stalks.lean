module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.locally_toric_action
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Hironaka.Scheme.Modules.IdealSheaf
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
import Hironaka.Scheme.BlowUp.Descent
import StacksFrontier.Topology.Jacobson.Subspace
import StacksFrontier.AlgebraicGeometry.OneDimensionalLocal.QuasiCompactOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.RingTheory.Spectrum.Prime.Topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.flat_rees_base_change.ideal_power_pullback_flat.affine_sections.local_membership_is_quasicoherent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- On a Jacobson scheme, ideal sheaf data are determined by their stalk ideals at
closed points: equality at all closed points implies equality. -/
private theorem eq_of_tauCetiStalkIdeal_eq_closedPoints {X : Scheme} [JacobsonSpace X]
    {I J : X.IdealSheafData}
    (h : ∀ p : closedPoints X, (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal I) p.val = (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) p.val) :
    I = J := by
  have cancel : ∀ {R S : Type u_1} [CommRing R] [CommRing S] (e : R ≃+* S) {A B : Ideal R},
      Ideal.map (e : R →+* S) A = Ideal.map (e : R →+* S) B → A = B := by
    intro R S _ _ e A B hh
    have hh' := congrArg (Ideal.map (e.symm : S →+* R)) hh
    simpa only [Ideal.map_of_equiv] using hh'
  have hUeq : ∀ U : X.affineOpens, I.ideal U = J.ideal U := by
    intro U
    apply Ideal.eq_of_localization_maximal
    intro P hP
    have hPprime : P.IsPrime := hP.isPrime
    let specP : PrimeSpectrum ↑(X.presheaf.obj (Opposite.op U.val)) := ⟨P, hPprime⟩
    obtain ⟨yU, hyU⟩ := Stacks.AlgebraicGeometry.exists_primeIdealOf_eq U.property specP
    have hclosedSpec :
        IsClosed ({specP} : Set (PrimeSpectrum ↑(X.presheaf.obj (Opposite.op U.val)))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal specP).mpr hP
    have hcont : Continuous U.property.primeIdealOf := U.property.isoSpec.hom.continuous
    have hpre : ({yU} : Set ↥U.val) = U.property.primeIdealOf ⁻¹' {specP} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · intro hz
        rw [hz]
        exact hyU
      · intro hz
        apply Subtype.ext
        have hzval := congrArg U.property.fromSpec hz
        have hyval := congrArg U.property.fromSpec hyU
        rw [U.property.fromSpec_primeIdealOf] at hzval hyval
        rw [hzval, hyval]
    have hclosedU : IsClosed ({yU} : Set ↥U.val) := by
      rw [hpre]
      exact hclosedSpec.preimage hcont
    have hyUclosed : yU ∈ closedPoints ↥U.val := hclosedU
    have hyXclosed : yU.val ∈ closedPoints ↥X :=
      (Stacks.jacobson_of_isOpen U.val.isOpen).2 hyUclosed
    have hstalk := h ⟨yU.val, hyXclosed⟩
    have hI := I.stalkIdeal_eq_map_localization U yU.val yU.property
    have hJ := J.stalkIdeal_eq_map_localization U yU.val yU.property
    rw [hI, hJ] at hstalk
    dsimp only at hstalk
    have hpp : (U.property.primeIdealOf ⟨yU.val, yU.property⟩).asIdeal = P := by
      have hyy : U.property.primeIdealOf ⟨yU.val, yU.property⟩ = specP := hyU
      rw [hyy]
    cases hpp
    letI := X.presheaf.algebra_section_stalk ⟨yU.val, yU.property⟩
    letI := U.property.isLocalization_stalk ⟨yU.val, yU.property⟩
    exact cancel (IsLocalization.algEquiv
      (U.property.primeIdealOf ⟨yU.val, yU.property⟩).asIdeal.primeCompl
      (Localization.AtPrime (U.property.primeIdealOf ⟨yU.val, yU.property⟩).asIdeal)
      (X.presheaf.stalk yU.val)).toRingEquiv hstalk
  apply Scheme.IdealSheafData.ext_stalkIdeal
  intro x
  obtain ⟨W, hWaff, hxW, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  let U : X.affineOpens := ⟨W, hWaff⟩
  rw [I.stalkIdeal_eq_map U x hxW, J.stalkIdeal_eq_map U x hxW, hUeq U]

universe u

/-- The locus where two coherent ideal sheaves have equal stalk ideals is open: on an
affine neighbourhood the ideals are finitely generated, so equality after localization
at a point spreads to a basic open neighbourhood defined by clearing denominators. -/
private theorem isOpen_setOf_tauCetiStalkIdeal_eq {X : Scheme.{u}} {J₁ J₂ : X.IdealSheafData}
    (h₁ : SheafOfModules.IsCoherent J₁.toModules)
    (h₂ : SheafOfModules.IsCoherent J₂.toModules) :
    IsOpen {x : X | (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₁) x = (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₂) x} := by
  have cancel : ∀ {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {A B : Ideal R},
      Ideal.map (e : R →+* S) A = Ideal.map (e : R →+* S) B → A = B := by
    intro R S _ _ e A B hh
    have hh' := congrArg (Ideal.map (e.symm : S →+* R)) hh
    simpa only [Ideal.map_of_equiv] using hh'
  have hfg : ∀ (J : X.IdealSheafData), SheafOfModules.IsCoherent J.toModules →
      ∀ U : X.affineOpens, (J.ideal U).FG := by
    intro J hJ U
    letI := hJ
    haveI : J.toModules.IsQuasicoherent := by
      have hsub : J.toSubmodule = J.submodule.toSubmodule := by
        apply PresheafOfModules.Submodule.ext
        intro W
        rw [Scheme.IdealSheafData.submodule_obj]
        ext s
        constructor
        · intro hs
          exact J.mem_sections_of_forall_affineOpens fun V i => hs V i.le
        · intro hs V hV
          exact J.map_mem_ideal hs V (homOfLE hV)
      have hFK : J.toModules = J.submodule.toSheafOfModules := by
        cases h1 : J.toModules with
        | mk v1 hv1 =>
          cases h2 : J.submodule.toSheafOfModules with
          | mk v2 hv2 =>
            congr 1
            exact (congrArg SheafOfModules.val h1).symm.trans
              ((congrArg PresheafOfModules.Submodule.toPresheafOfModules hsub).trans
                (congrArg SheafOfModules.val h2))
      have hK : ∀ (W : X.Opens) (s : Γ(X, W)),
          s ∈ J.submodule.toSubmodule.obj (Opposite.op W) ↔
          ∀ (V : X.affineOpens) (h : V.val ≤ W),
            X.presheaf.map (homOfLE h).op s ∈ J.ideal V ^ 1 := by
        intro W s
        rw [Scheme.IdealSheafData.submodule_obj]
        simp only [pow_one]
        constructor
        · intro hs V hV
          exact J.map_mem_ideal hs V (homOfLE hV)
        · intro hs
          exact J.mem_sections_of_forall_affineOpens fun V i => hs V i.le
      exact (HodgeAtoms.affine_sections_local_membership_is_quasicoherent J 1
        J.submodule J.toModules hFK hK).1
    have hfin : Module.Finite Γ(X, U.val) Γ(J.toModules, U.val) :=
      (Scheme.Modules.isFiniteType_iff_finite_sections J.toModules).mp
        (SheafOfModules.IsCoherent.isFiniteType J.toModules) U.val U.property
    rw [Module.Finite.equiv_iff (J.toModulesSectionsEquiv U)] at hfin
    exact Module.Finite.iff_fg.mp hfin
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U0, hU0, hxU0, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  let U : X.affineOpens := ⟨U0, hU0⟩
  have hxU : x ∈ U.val := hxU0
  obtain ⟨p, hpdef⟩ : ∃ p : Ideal Γ(X, U.val),
      p = (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal := ⟨_, rfl⟩
  haveI : p.IsPrime := by
    rw [hpdef]
    exact (U.property.primeIdealOf ⟨x, hxU⟩).isPrime
  have hloc : (J₁.ideal U).map (algebraMap Γ(X, U.val) (Localization.AtPrime p)) =
      (J₂.ideal U).map (algebraMap Γ(X, U.val) (Localization.AtPrime p)) := by
    have hI := J₁.stalkIdeal_eq_map_localization U x hxU
    have hJ := J₂.stalkIdeal_eq_map_localization U x hxU
    have hx' : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₁) x = (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₂) x := hx
    rw [hI, hJ] at hx'
    cases hpdef
    letI := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    letI := U.property.isLocalization_stalk ⟨x, hxU⟩
    exact cancel (IsLocalization.algEquiv
      (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (Localization.AtPrime (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal)
      (X.presheaf.stalk x)).toRingEquiv hx'
  obtain ⟨s₁, hs₁⟩ := hfg J₁ h₁ U
  obtain ⟨s₂, hs₂⟩ := hfg J₂ h₂ U
  have hex : ∀ (I J : Ideal Γ(X, U.val)) (s : Finset Γ(X, U.val)),
      I.map (algebraMap Γ(X, U.val) (Localization.AtPrime p)) =
        J.map (algebraMap Γ(X, U.val) (Localization.AtPrime p)) →
      Ideal.span ↑s = I → ∀ a : Γ(X, U.val), ∃ t : Γ(X, U.val),
        t ∉ p ∧ (a ∈ s → t * a ∈ J) := by
    intro I J s hIJ hs a
    by_cases ha : a ∈ s
    · have haI : a ∈ I := hs ▸ Ideal.subset_span (Finset.mem_coe.mpr ha)
      have hmem : algebraMap Γ(X, U.val) (Localization.AtPrime p) a ∈
          J.map (algebraMap Γ(X, U.val) (Localization.AtPrime p)) := by
        rw [← hIJ]
        exact Ideal.mem_map_of_mem _ haI
      rw [IsLocalization.mem_map_algebraMap_iff p.primeCompl
        (Localization.AtPrime p)] at hmem
      obtain ⟨x', heq⟩ := hmem
      obtain ⟨⟨f, hf⟩, ⟨t, ht⟩⟩ := x'
      have heq' : algebraMap Γ(X, U.val) (Localization.AtPrime p) (a * t) =
          algebraMap Γ(X, U.val) (Localization.AtPrime p) f := by
        rw [map_mul]
        exact heq
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl
        (Localization.AtPrime p)).mp heq'
      refine ⟨↑c * t, Ideal.mem_primeCompl_iff.mp (mul_mem c.property ht), fun _ => ?_⟩
      have hcc : (↑c * t) * a = ↑c * f := by
        calc (↑c * t) * a = ↑c * (a * t) := by ring
          _ = ↑c * f := hc
      rw [hcc]
      exact Ideal.mul_mem_left _ _ hf
    · exact ⟨1, fun h1 => (inferInstance : p.IsPrime).ne_top
        (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one), fun h => absurd h ha⟩
  choose t₁ ht₁ using hex (J₁.ideal U) (J₂.ideal U) s₁ hloc hs₁
  choose t₂ ht₂ using hex (J₂.ideal U) (J₁.ideal U) s₂ hloc.symm hs₂
  set s : Γ(X, U.val) := (∏ a ∈ s₁, t₁ a) * (∏ b ∈ s₂, t₂ b) with hsdef
  have hs_p : s ∉ p := by
    rw [← Ideal.mem_primeCompl_iff, hsdef]
    exact mul_mem (prod_mem fun a ha => Ideal.mem_primeCompl_iff.mpr (ht₁ a).1)
      (prod_mem fun b hb => Ideal.mem_primeCompl_iff.mpr (ht₂ b).1)
  have hgen : ∀ (q : Ideal Γ(X, U.val)) [q.IsPrime], s ∉ q →
      (J₁.ideal U).map (algebraMap Γ(X, U.val) (Localization.AtPrime q)) =
        (J₂.ideal U).map (algebraMap Γ(X, U.val) (Localization.AtPrime q)) := by
    intro q _ hsq
    have hnotmem : ∀ {t : Γ(X, U.val)}, t ∣ s → t ∉ q := by
      intro t td htp
      obtain ⟨k, hk⟩ := td
      have hmem : s ∈ q := by
        rw [hk]
        exact Ideal.mul_mem_right _ _ htp
      exact hsq hmem
    have key : ∀ (I J : Ideal Γ(X, U.val)) (u : Finset Γ(X, U.val))
        (t : Γ(X, U.val) → Γ(X, U.val)),
        Ideal.span ↑u = I → (∀ a ∈ u, t a ∉ q ∧ t a * a ∈ J) →
        I.map (algebraMap Γ(X, U.val) (Localization.AtPrime q)) ≤
          J.map (algebraMap Γ(X, U.val) (Localization.AtPrime q)) := by
      intro I J u t hu ht
      rw [← hu, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨htq, htmem⟩ := ht a (Finset.mem_coe.mp ha)
      obtain ⟨w, hw⟩ := IsLocalization.map_units (Localization.AtPrime q)
        ⟨t a, Ideal.mem_primeCompl_iff.mpr htq⟩
      have h1 : algebraMap Γ(X, U.val) (Localization.AtPrime q) (t a * a) ∈
          J.map (algebraMap Γ(X, U.val) (Localization.AtPrime q)) :=
        Ideal.mem_map_of_mem _ htmem
      have h2 : algebraMap Γ(X, U.val) (Localization.AtPrime q) a =
          ↑w⁻¹ * algebraMap Γ(X, U.val) (Localization.AtPrime q) (t a * a) := by
        rw [map_mul, ← hw, ← mul_assoc, Units.inv_mul, one_mul]
      rw [h2]
      exact Ideal.mul_mem_left _ _ h1
    apply le_antisymm
    · exact key (J₁.ideal U) (J₂.ideal U) s₁ t₁ hs₁ fun a ha =>
        ⟨hnotmem ((Finset.dvd_prod_of_mem t₁ ha).trans (dvd_mul_right _ _)), (ht₁ a).2 ha⟩
    · exact key (J₂.ideal U) (J₁.ideal U) s₂ t₂ hs₂ fun b hb =>
        ⟨hnotmem ((Finset.dvd_prod_of_mem t₂ hb).trans (dvd_mul_left _ _)), (ht₂ b).2 hb⟩
  have hcont : Continuous U.property.primeIdealOf := U.property.isoSpec.hom.continuous
  refine ⟨Subtype.val '' (U.property.primeIdealOf ⁻¹'
    ↑(PrimeSpectrum.basicOpen s)), ?_, ?_, ?_⟩
  · rintro _ ⟨⟨y, hyU⟩, hyD, rfl⟩
    show (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₁) y = (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₂) y
    haveI : (U.property.primeIdealOf ⟨y, hyU⟩).asIdeal.IsPrime :=
      (U.property.primeIdealOf ⟨y, hyU⟩).isPrime
    have hyD' : s ∉ (U.property.primeIdealOf ⟨y, hyU⟩).asIdeal := hyD
    have hlocy := hgen (U.property.primeIdealOf ⟨y, hyU⟩).asIdeal hyD'
    have hI := J₁.stalkIdeal_eq_map_localization U y hyU
    have hJ := J₂.stalkIdeal_eq_map_localization U y hyU
    dsimp only at hI hJ
    rw [hI, hJ, hlocy]
  · exact (IsOpen.isOpenEmbedding_subtypeVal U.val.isOpen).isOpenMap _
      (PrimeSpectrum.isOpen_basicOpen.preimage hcont)
  · have hs_p' : s ∉ (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal := by
      rw [← hpdef]
      exact hs_p
    exact ⟨⟨x, hxU⟩, hs_p', rfl⟩

/-- An equivariant ideal sheaf is unchanged by comap along any translation, and its
stalk ideal at a point is the image of its stalk ideal at the translated point under
the translation's stalk map. -/
private theorem tauCetiStalkIdeal_translation {K : Type} [Field K] [IsAlgClosed K]
    {B : Scheme} (b : B ⟶ Spec (CommRingCat.of K))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
    {J : B.IdealSheafData}
    (hJ : J.comap (γ[Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)), Over.mk b]).left =
      J.comap (snd (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)).left)
    (g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶
      Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)))
    (x : B) :
    (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) x =
        ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) ((TauCeti.translation (Over.mk b) g).hom.left x)).map
          (((TauCeti.translation (Over.mk b) g).hom.left).stalkMap x).hom := by
  have hcomap : ∀ g' : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶
        Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)),
      J.comap (TauCeti.translation (Over.mk b) g').hom.left = J := by
    intro g'
    let incl : Over.mk b ⟶
        Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)) ⊗ Over.mk b :=
      lift (toUnit _ ≫ g') (𝟙 _)
    have hγ : incl ≫ γ[Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)), Over.mk b] =
        (TauCeti.translation (Over.mk b) g').hom := by
      have h := TauCeti.comp_translation_hom (𝟙 (Over.mk b)) g'
      simp only [Category.id_comp] at h
      rw [h, Hom.smul_def]
    have hsnd : incl ≫ snd (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)))
        (Over.mk b) = 𝟙 (Over.mk b) := lift_snd _ _
    calc J.comap (TauCeti.translation (Over.mk b) g').hom.left
        = J.comap (incl ≫ γ[Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)),
            Over.mk b]).left := by rw [hγ]
      _ = (J.comap (γ[Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)),
            Over.mk b]).left).comap incl.left := by
          rw [Over.comp_left, Scheme.IdealSheafData.comap_comp]
      _ = (J.comap (snd (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)))
            (Over.mk b)).left).comap incl.left := by rw [hJ]
      _ = J.comap (incl ≫ snd (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)))
            (Over.mk b)).left := by
          rw [Over.comp_left, Scheme.IdealSheafData.comap_comp]
      _ = J := by rw [hsnd, Over.id_left, Scheme.IdealSheafData.comap_id]
  have key : ∀ (g' : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶
        Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (y : B),
      (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y =
        ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) ((TauCeti.translation (Over.mk b) g').hom.left y)).map
          (((TauCeti.translation (Over.mk b) g').hom.left).stalkMap y).hom := by
    intro g' y
    have h := congrArg (fun I : B.IdealSheafData => (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal I) y) (hcomap g')
    rw [Scheme.IdealSheafData.stalkIdeal_comap] at h
    exact h.symm
  exact key g x

section
variable {K : Type} [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)

/-- A coherent `G_m`-equivariant ideal sheaf on a quasi-elementary piece `B` is determined
by its stalks at closed points outside the union `F*` of nonclosed orbits: a nonclosed orbit
has a single limiting fixed point there, so coherence and equivariance fix the ideal along it. -/
@[blueprint "torific_ideal_unique_of_stalks"]
theorem torificIdealUniqueOfStalks
    {B : Scheme} (b : B ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    (_hQE :
      let (_, _, _, _, _, _, _, _, _, _, precedes) :=
        (OrbitLimits.construction b normal).val
      letI := ClosedPointAction.action b
      ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints B)),
        ¬ precedes F₁ F₂) (c : ℤ) :
    let Fstar : Set B :=
      ⋃ (q : closedPoints B)
        (_ : ¬ IsClosed (Set.range (ClosedPointAction.orbit b q).left)),
        Set.range (ClosedPointAction.orbit b q).left
    ∀ (J₁ J₂ : B.IdealSheafData),
      (SheafOfModules.IsCoherent J₁.toModules ∧
        J₁.comap (γ[𝐆, Over.mk b]).left = J₁.comap (snd 𝐆 (Over.mk b)).left ∧
        ∀ p : closedPoints B, p.val ∉ Fstar →
          (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₁) p.val = torificStalkCharacterIdeal b p c) →
      (SheafOfModules.IsCoherent J₂.toModules ∧
        J₂.comap (γ[𝐆, Over.mk b]).left = J₂.comap (snd 𝐆 (Over.mk b)).left ∧
        ∀ p : closedPoints B, p.val ∉ Fstar →
          (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₂) p.val = torificStalkCharacterIdeal b p c) →
      J₁ = J₂ := by
  intro Fstar J₁ J₂ h₁ h₂
  haveI : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace b
  haveI : CompactSpace B := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := b) Set.univ isOpen_univ isCompact_univ⟩
  haveI : LocallyOfFiniteType (Over.mk b).hom := ‹LocallyOfFiniteType b›
  haveI : CompactSpace (Over.mk b).left := ‹CompactSpace B›
  haveI : LocallyOfFiniteType 𝐆.hom :=
    TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
  set A : Set B := {x : B | (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₁) x = (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₂) x} with hA
  have hAopen : IsOpen A := isOpen_setOf_tauCetiStalkIdeal_eq h₁.1 h₂.1
  have hinv : ∀ g : 𝟙_ (Over 𝐒) ⟶ 𝐆,
      Set.MapsTo (TauCeti.translation (Over.mk b) g).hom.left Aᶜ Aᶜ := by
    intro g z hz
    rw [Set.mem_compl_iff] at hz ⊢
    intro hzA
    apply hz
    show (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₁) z = (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₂) z
    have hzA' : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₁) ((TauCeti.translation (Over.mk b) g).hom.left z) =
        (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₂) ((TauCeti.translation (Over.mk b) g).hom.left z) := hzA
    rw [tauCetiStalkIdeal_translation b h₁.2.1 g z,
      tauCetiStalkIdeal_translation b h₂.2.1 g z, hzA']
  suffices hall : ∀ p : closedPoints B,
      (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₁) p.val = (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₂) p.val by
    exact eq_of_tauCetiStalkIdeal_eq_closedPoints hall
  by_contra hcon
  push_neg at hcon
  obtain ⟨p, hp⟩ := hcon
  obtain ⟨y, hyclosed, hysub⟩ :=
    TauCeti.SchemeAction.exists_isClosed_orbit_subset_of_isClosed 𝐆 (X := Over.mk b)
      (Z := Aᶜ) hAopen.isClosed_compl ⟨p.val, hp⟩ hinv
  set q : closedPoints B := ClosedPointAction.closedPointEquiv b y with hqdef
  have hqval : q.val = y.left (IsLocalRing.closedPoint K) :=
    ClosedPointAction.closedPointEquiv_val b y
  have hqmem : q.val ∈ TauCeti.SchemeAction.orbit 𝐆 y :=
    hqval ▸ TauCeti.SchemeAction.left_apply_mem_orbit 𝐆 y _
  have hqA : q.val ∈ Aᶜ := hysub hqmem
  have hqne : ¬ ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₁) q.val = (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J₂) q.val) := hqA
  have hqF : q.val ∉ Fstar := by
    intro hmem
    have hmem2 : q.val ∈ ⋃ (q' : closedPoints B)
        (_ : ¬ IsClosed (Set.range (ClosedPointAction.orbit b q').left)),
        Set.range (ClosedPointAction.orbit b q').left := hmem
    obtain ⟨q', hmem3⟩ := Set.mem_iUnion.mp hmem2
    obtain ⟨hq', hmem4⟩ := Set.mem_iUnion.mp hmem3
    rw [ClosedPointAction.orbit_def] at hmem4
    obtain ⟨t, ht⟩ := hmem4
    have hfib_ne : ((TauCeti.orbitMap 𝐆
        ((ClosedPointAction.closedPointEquiv b).symm q')).left ⁻¹' {q.val}).Nonempty :=
      ⟨t, ht⟩
    have hfib_closed : IsClosed ((TauCeti.orbitMap 𝐆
        ((ClosedPointAction.closedPointEquiv b).symm q')).left ⁻¹' {q.val}) :=
      (mem_closedPoints_iff.mp q.property).preimage (by continuity)
    haveI : JacobsonSpace 𝐆.left := LocallyOfFiniteType.jacobsonSpace 𝐆.hom
    obtain ⟨t', ht'fib, ht'closed⟩ :=
      nonempty_inter_closedPoints hfib_ne hfib_closed.isLocallyClosed
    have ht'fib_eq : (TauCeti.orbitMap 𝐆
        ((ClosedPointAction.closedPointEquiv b).symm q')).left t' = q.val := ht'fib
    obtain ⟨g, hg⟩ := TauCeti.SchemeAction.exists_orbitMap_left_apply_eq_smul_left_apply
      𝐆 ((ClosedPointAction.closedPointEquiv b).symm q')
      (mem_closedPoints_iff.mp ht'closed) (IsLocalRing.closedPoint K)
    have hexg : g • (ClosedPointAction.closedPointEquiv b).symm q' = y := by
      have hgg : ClosedPointAction.closedPointEquiv b
          (g • (ClosedPointAction.closedPointEquiv b).symm q') = q :=
        Subtype.ext (by rw [ClosedPointAction.closedPointEquiv_val, ← hg, ht'fib_eq])
      have hsymm : (ClosedPointAction.closedPointEquiv b).symm q = y := by
        rw [hqdef, Equiv.symm_apply_apply]
      have hgg2 : g • (ClosedPointAction.closedPointEquiv b).symm q' =
          (ClosedPointAction.closedPointEquiv b).symm q := by
        rw [← hgg, Equiv.symm_apply_apply]
      rwa [hsymm] at hgg2
    have horbit_eq : TauCeti.SchemeAction.orbit 𝐆 y =
        TauCeti.SchemeAction.orbit 𝐆 ((ClosedPointAction.closedPointEquiv b).symm q') := by
      rw [← hexg]
      exact TauCeti.SchemeAction.orbit_smul 𝐆 g _
    have hclosed : IsClosed (Set.range (ClosedPointAction.orbit b q').left) := by
      rw [ClosedPointAction.orbit_def, ← TauCeti.SchemeAction.orbit_def, ← horbit_eq]
      exact hyclosed
    exact hq' hclosed
  exact hqne ((h₁.2.2 q hqF).trans (h₂.2.2 q hqF).symm)

end

end HodgeAtoms
