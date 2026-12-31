module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.coordinate_inclusion.api
import StacksFrontier.AlgebraicGeometry.RelativeProjChain.EventualBijective

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjShared Stacks.AlgebraicGeometry.ProjTwistChain
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped DirectSum

namespace HodgeAtoms

/-- Morphisms out of `Proj` which agree on a family of basic opens covering `Proj` are equal. -/
theorem proj_hom_ext_of_iSup_basicOpen {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {Z : Scheme} (g h : Proj 𝒜 ⟶ Z)
    {ι : Type*} (m : ι → ℕ) (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 (m i)) (hm : ∀ i, 0 < m i)
    (hcov : ∀ x : Proj 𝒜, ∃ i, x ∈ Proj.basicOpen 𝒜 (f i))
    (H : ∀ i, Proj.awayι 𝒜 (f i) (hf i) (hm i) ≫ g = Proj.awayι 𝒜 (f i) (hf i) (hm i) ≫ h) :
    g = h := by
  have hU : TopologicalSpace.IsOpenCover (fun i => Proj.basicOpen 𝒜 (f i)) := by
    refine TopologicalSpace.IsOpenCover.mk (top_le_iff.1 fun x _ => ?_)
    exact TopologicalSpace.Opens.mem_iSup.2 (hcov x)
  refine ((Proj 𝒜).openCoverOfIsOpenCover _ hU).hom_ext g h fun i => ?_
  change (Proj.basicOpen 𝒜 (f i)).ι ≫ g = (Proj.basicOpen 𝒜 (f i)).ι ≫ h
  rw [← cancel_epi (Proj.basicOpenIsoSpec 𝒜 (f i) (hf i) (hm i)).inv]
  simpa only [← Category.assoc, Proj.basicOpenIsoSpec_inv_ι] using H i

/-- A graded ring homomorphism which is bijective in all large degrees induces an isomorphism of
projective spectra, given on the basic opens by the maps of degree-zero localizations. -/
theorem exists_projIso_of_eventually_bijective {A B : Type} {σ τ : Type*} [CommRing A]
    [CommRing B] [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ] (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : ∀ᶠ d : ℕ in Filter.atTop, Function.Bijective (GradedRingHom.gradedAddHom ψ d)) :
    ∃ α : Proj ℬ ≅ Proj 𝒜, ∀ (d : ℕ) (hd : 0 < d) (s : A) (hs : s ∈ 𝒜 d),
      Proj.awayι ℬ (ψ s) (ψ.map_mem hs) hd ≫ α.hom =
        Spec.map (CommRingCat.ofHom (Away.map ψ s)) ≫ Proj.awayι 𝒜 s hs hd := by
  have htop : mapDomain 𝒜 ℬ ψ = ⊤ :=
    Stacks.AlgebraicGeometry.RelativeProjChain.mapDomain_eq_top_of_eventually_bijective 𝒜 ℬ ψ hψ
  have := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_mapHom_of_eventually_bijective 𝒜 ℬ ψ hψ
  let j : (mapDomain 𝒜 ℬ ψ).toScheme ≅ Proj ℬ :=
    (Proj ℬ).isoOfEq htop ≪≫ (Proj ℬ).topIso
  have hj : j.hom = (mapDomain 𝒜 ℬ ψ).ι := by simp [j]
  refine ⟨j.symm ≪≫ asIso (mapHom 𝒜 ℬ ψ), fun d hd s hs => ?_⟩
  have h1 : Proj.awayι ℬ (ψ s) (ψ.map_mem hs) hd ≫ j.inv =
      (Proj.basicOpenIsoSpec ℬ (ψ s) (ψ.map_mem hs) hd).inv ≫
        (Proj ℬ).homOfLE (basicOpen_le_mapDomain 𝒜 ℬ ψ hd hs) := by
    rw [Iso.comp_inv_eq, hj, Category.assoc, Scheme.homOfLE_ι, Proj.basicOpenIsoSpec_inv_ι]
  change Proj.awayι ℬ (ψ s) (ψ.map_mem hs) hd ≫ j.inv ≫ mapHom 𝒜 ℬ ψ = _
  rw [reassoc_of% h1, homOfLE_mapHom 𝒜 ℬ ψ hd hs]
  change (Proj.basicOpenIsoSpec ℬ (ψ s) (ψ.map_mem hs) hd).inv ≫
    (Proj.basicOpenIsoSpec ℬ (ψ s) (ψ.map_mem hs) hd).hom ≫
      Spec.map (CommRingCat.ofHom (Away.map ψ s)) ≫ Proj.awayι 𝒜 s hs hd = _
  rw [Iso.inv_hom_id_assoc]

/-- Two isomorphisms of projective spectra given on the basic opens by graded ring maps commute
with the maps of projective spectra induced by a commutative square of graded rings. -/
theorem proj_map_comp_eq_of_awayι {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A']
    [CommRing B'] {σ τ σ' τ' : Type} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B]
    [AddSubgroupClass τ B] [SetLike σ' A'] [AddSubgroupClass σ' A'] [SetLike τ' B']
    [AddSubgroupClass τ' B'] (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (𝒜' : ℕ → σ') (ℬ' : ℕ → τ')
    [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒜'] [GradedRing ℬ']
    (ψ : 𝒜 →+*ᵍ ℬ) (ψ' : 𝒜' →+*ᵍ ℬ') (ρ : 𝒜 →+*ᵍ 𝒜') (θ : ℬ →+*ᵍ ℬ')
    (hρ : HomogeneousIdeal.irrelevant 𝒜' ≤ (HomogeneousIdeal.irrelevant 𝒜).map ρ)
    (hθ : HomogeneousIdeal.irrelevant ℬ' ≤ (HomogeneousIdeal.irrelevant ℬ).map θ)
    (hsq : ∀ z, ψ' (ρ z) = θ (ψ z)) (α : Proj ℬ ⟶ Proj 𝒜) (α' : Proj ℬ' ⟶ Proj 𝒜')
    (hα : ∀ (d : ℕ) (hd : 0 < d) (s : A) (hs : s ∈ 𝒜 d),
      Proj.awayι ℬ (ψ s) (ψ.map_mem hs) hd ≫ α =
        Spec.map (CommRingCat.ofHom (Away.map ψ s)) ≫ Proj.awayι 𝒜 s hs hd)
    (hα' : ∀ (d : ℕ) (hd : 0 < d) (s : A') (hs : s ∈ 𝒜' d),
      Proj.awayι ℬ' (ψ' s) (ψ'.map_mem hs) hd ≫ α' =
        Spec.map (CommRingCat.ofHom (Away.map ψ' s)) ≫ Proj.awayι 𝒜' s hs hd)
    (hcov : ∀ x : Proj ℬ, ∃ (d : ℕ) (s : 𝒜 d), 0 < d ∧ x ∈ Proj.basicOpen ℬ (ψ s.1)) :
    Proj.map θ hθ ≫ α = α' ≫ Proj.map ρ hρ := by
  have hle {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (s : R) (t : S) (hst : g s = t) :
      Submonoid.powers s ≤ (Submonoid.powers t).comap g := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by simp [hst]⟩
  have hα'' (d : ℕ) (hd : 0 < d) (s : A') (hs : s ∈ 𝒜' d) (t : B') (ht : t ∈ ℬ' d)
      (hst : ψ' s = t) (h : Submonoid.powers s ≤ (Submonoid.powers t).comap ψ') :
      Proj.awayι ℬ' t ht hd ≫ α' =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map ψ' h)) ≫
          Proj.awayι 𝒜' s hs hd := by
    subst hst
    exact hα' d hd s hs
  refine proj_hom_ext_of_iSup_basicOpen ℬ' _ _
    (ι := Σ d : ℕ, {s : 𝒜 d // 0 < d}) (fun p => p.1) (fun p => θ (ψ p.2.1.1))
    (fun p => θ.map_mem (ψ.map_mem p.2.1.2)) (fun p => p.2.2) (fun x => ?_) (fun p => ?_)
  · obtain ⟨d, s, hd, hx⟩ := hcov (Proj.map θ hθ x)
    refine ⟨⟨d, s, hd⟩, ?_⟩
    exact (Proj.map_preimage_basicOpen θ hθ (ψ s.1)).le hx
  · obtain ⟨d, s, hd⟩ := p
    have hmapθ : Proj.awayι ℬ' (θ (ψ s.1)) (θ.map_mem (ψ.map_mem s.2)) hd ≫ Proj.map θ hθ =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map θ (hle θ.toRingHom _ _ rfl))) ≫
          Proj.awayι ℬ (ψ s.1) (ψ.map_mem s.2) hd :=
      Proj.awayι_comp_map θ hθ hd (ψ s.1) (ψ.map_mem s.2)
    have hmapρ : Proj.awayι 𝒜' (ρ s.1) (ρ.map_mem s.2) hd ≫ Proj.map ρ hρ =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map ρ (hle ρ.toRingHom _ _ rfl))) ≫
          Proj.awayι 𝒜 s.1 s.2 hd :=
      Proj.awayι_comp_map ρ hρ hd s.1 s.2
    rw [reassoc_of% hmapθ, hα d hd s.1 s.2,
      reassoc_of% (hα'' d hd (ρ s.1) (ρ.map_mem s.2) (θ (ψ s.1)) (θ.map_mem (ψ.map_mem s.2))
        (hsq s.1) (hle ψ'.toRingHom _ _ (hsq s.1))),
      hmapρ, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    refine congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ _) (RingHom.ext fun z => ?_)
    obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
    exact congrArg HomogeneousLocalization.mk (HomogeneousLocalization.NumDenSameDeg.ext _ rfl
      (hsq _).symm (hsq _).symm)

/-- An isomorphism of projective spectra given on the basic opens by a map of graded algebras is a
morphism over the coefficient ring. -/
theorem proj_comp_toSpecCoeff_of_awayι {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (ψ : 𝒜 →+*ᵍ ℬ)
    (hR : ∀ c : R, ψ (algebraMap R A c) = algebraMap R B c) (α : Proj ℬ ⟶ Proj 𝒜)
    (hα : ∀ (d : ℕ) (hd : 0 < d) (s : A) (hs : s ∈ 𝒜 d),
      Proj.awayι ℬ (ψ s) (ψ.map_mem hs) hd ≫ α =
        Spec.map (CommRingCat.ofHom (Away.map ψ s)) ≫ Proj.awayι 𝒜 s hs hd)
    (hcov : ∀ x : Proj ℬ, ∃ (d : ℕ) (s : 𝒜 d), 0 < d ∧ x ∈ Proj.basicOpen ℬ (ψ s.1)) :
    α ≫ Proj.toSpecCoeff 𝒜 = Proj.toSpecCoeff ℬ := by
  refine proj_hom_ext_of_iSup_basicOpen ℬ _ _
    (ι := Σ d : ℕ, {s : 𝒜 d // 0 < d}) (fun p => p.1) (fun p => ψ p.2.1.1)
    (fun p => ψ.map_mem p.2.1.2) (fun p => p.2.2) (fun x => ?_) (fun p => ?_)
  · obtain ⟨d, s, hd, hx⟩ := hcov x
    exact ⟨⟨d, s, hd⟩, hx⟩
  · obtain ⟨d, s, hd⟩ := p
    rw [reassoc_of% (hα d hd s.1 s.2), Proj.awayι_toSpecCoeff, Proj.awayι_toSpecCoeff,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg (fun k => Spec.map (CommRingCat.ofHom k)) (RingHom.ext fun c => ?_)
    exact congrArg HomogeneousLocalization.mk (HomogeneousLocalization.NumDenSameDeg.ext _ rfl
      (hR c) (map_one ψ))

/-- When a graded ring map is bijective in all large degrees, the images of the positive-degree
homogeneous elements define a cover of the projective spectrum of the target. -/
theorem exists_mem_basicOpen_map_of_eventually_bijective {A B : Type} {σ τ : Type*} [CommRing A]
    [CommRing B] [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ] (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : ∀ᶠ d : ℕ in Filter.atTop, Function.Bijective (GradedRingHom.gradedAddHom ψ d))
    (x : Proj ℬ) : ∃ (d : ℕ) (s : 𝒜 d), 0 < d ∧ x ∈ Proj.basicOpen ℬ (ψ s.1) := by
  obtain ⟨d, t, hd, ht, hx⟩ := exists_homogeneous_pos_notMem ℬ x
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hψ
  have hpow : t ^ (N + 1) ∈ ℬ ((N + 1) • d) := SetLike.pow_mem_graded _ ht
  have hbig : N ≤ (N + 1) • d := by
    rw [smul_eq_mul]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hd)
  obtain ⟨s, hs⟩ := (hN _ hbig).2 ⟨_, hpow⟩
  have hs' : ψ s.1 = t ^ (N + 1) := congrArg Subtype.val hs
  refine ⟨(N + 1) • d, s, ?_, ?_⟩
  · rw [smul_eq_mul]
    exact Nat.mul_pos (Nat.succ_pos _) hd
  · rw [hs', Proj.basicOpen_pow _ _ _ (Nat.succ_pos _)]
    exact (Proj.mem_basicOpen _ _ _).2 hx

/-- A morphism of graded quasi-coherent algebras which is an isomorphism in all large degrees
induces an isomorphism of relative `Proj` schemes, given on every basic open of positive degree by
the map of degree-zero localizations. -/
theorem exists_relativeProjComparison {Y : Scheme.{0}} (D E : QuasiCoherentGradedAlgebra Y)
    (φ : D.obj ⟶ E.obj) (h : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ d : ℕ, n₀ ≤ d → IsIso (φ.hom.hom d)) :
    ∃ e : Over.mk E.obj.relativeProjToBase ≅ Over.mk D.obj.relativeProjToBase,
      IsCoordinateProjComparison D E φ e := by
  obtain ⟨n₀, hn₀, hiso⟩ := h
  let ψ (W : Y.AffineZariskiSite) := CommMon.gradedSectionsGradedHom φ W.toOpens
  have hψof (W : Y.AffineZariskiSite) (d : ℕ) (a : Γ(D.obj.X d, W.toOpens)) :
      ψ W (DirectSum.of (fun n => Γ(D.obj.X n, W.toOpens)) d a) =
        DirectSum.of (fun n => Γ(E.obj.X n, W.toOpens)) d ((φ.hom.hom d).app W.toOpens a) :=
    (CommMon.gradedSectionsGradedHom_apply φ W.toOpens _).trans
      (CommMon.gradedSectionsMap_of φ W.toOpens d a)
  have hcomp (W : Y.AffineZariskiSite) (d : ℕ) (hd : n₀ ≤ d) :
      Function.Bijective ((φ.hom.hom d).app W.toOpens) := by
    have := hiso d hd
    have : IsIso ((φ.hom.hom d).app W.toOpens) :=
      inferInstanceAs (IsIso ((Scheme.Modules.toPresheaf Y ⋙
        (evaluation _ _).obj (op W.toOpens)).map (φ.hom.hom d)))
    exact (ConcreteCategory.isIso_iff_bijective _).1 this
  have hbij (W : Y.AffineZariskiSite) : ∀ᶠ d : ℕ in Filter.atTop,
      Function.Bijective (GradedRingHom.gradedAddHom (ψ W) d) := by
    refine Filter.eventually_atTop.2 ⟨n₀, fun d hd => ⟨fun a b hab => ?_, fun b => ?_⟩⟩
    · obtain ⟨a', ha'⟩ := DirectSum.mem_summand.mp a.2
      obtain ⟨b', hb'⟩ := DirectSum.mem_summand.mp b.2
      have h1 : ψ W a.1 = ψ W b.1 := congrArg Subtype.val hab
      rw [← ha', ← hb', hψof, hψof] at h1
      apply Subtype.ext
      rw [← ha', ← hb', (hcomp W d hd).1 (DirectSum.of_injective d h1)]
    · obtain ⟨b', hb'⟩ := DirectSum.mem_summand.mp b.2
      obtain ⟨a', ha'⟩ := (hcomp W d hd).2 b'
      refine ⟨⟨DirectSum.of _ d a', D.obj.of_mem_gradedSectionsGrading d a'⟩, Subtype.ext ?_⟩
      exact (hψof W d a').trans ((congrArg _ ha').trans hb')
  choose α hα using fun W : Y.AffineZariskiSite => exists_projIso_of_eventually_bijective
    (D.obj.gradedSectionsGrading W.toOpens) (E.obj.gradedSectionsGrading W.toOpens) (ψ W) (hbij W)
  have hcov (W : Y.AffineZariskiSite) :=
    exists_mem_basicOpen_map_of_eventually_bijective (D.obj.gradedSectionsGrading W.toOpens)
      (E.obj.gradedSectionsGrading W.toOpens) (ψ W) (hbij W)
  have nat {W' W : Y.AffineZariskiSite} (i : W' ⟶ W) :
      E.obj.relativeProjGluingData.functor.map i ≫ (α W).hom =
        (α W').hom ≫ D.obj.relativeProjGluingData.functor.map i := by
    rw [CommMon.relativeProjGluingData_functor_map, CommMon.relativeProjGluingData_functor_map]
    let ρE : E.obj.gradedSectionsGrading W.toOpens →+*ᵍ E.obj.gradedSectionsGrading W'.toOpens :=
      E.obj.restrictGradedSectionsGradedHom ((Scheme.AffineZariskiSite.toOpensFunctor Y).map i)
    let ρD : D.obj.gradedSectionsGrading W.toOpens →+*ᵍ D.obj.gradedSectionsGrading W'.toOpens :=
      D.obj.restrictGradedSectionsGradedHom ((Scheme.AffineZariskiSite.toOpensFunctor Y).map i)
    have hsq (z) : ψ W' (ρD z) = ρE (ψ W z) := congrArg (fun k => k z)
      (CommMon.gradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom φ
        ((Scheme.AffineZariskiSite.toOpensFunctor Y).map i))
    exact proj_map_comp_eq_of_awayι (D.obj.gradedSectionsGrading W.toOpens)
      (E.obj.gradedSectionsGrading W.toOpens) (D.obj.gradedSectionsGrading W'.toOpens)
      (E.obj.gradedSectionsGrading W'.toOpens) (ψ W) (ψ W') ρD ρE
      (D.obj.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
      (E.obj.irrelevant_le_map_restrictGradedSections_toOpensFunctor i) hsq (α W).hom (α W').hom
      (hα W) (hα W') (hcov W)
  let τ : E.obj.relativeProjGluingData.functor ≅ D.obj.relativeProjGluingData.functor :=
    NatIso.ofComponents (fun W => α W) (fun i => nat i)
  let e₀ : E.obj.relativeProj ≅ D.obj.relativeProj := HasColimit.isoOfNatIso τ
  have hι (W : Y.AffineZariskiSite) :
      colimit.ι E.obj.relativeProjGluingData.functor W ≫ e₀.hom =
        (α W).hom ≫ colimit.ι D.obj.relativeProjGluingData.functor W :=
    HasColimit.ι_isoOfNatIso_hom τ W
  have hbase (W : Y.AffineZariskiSite) :
      (α W).hom ≫ Proj.toSpecCoeff (D.obj.gradedSectionsGrading W.toOpens) =
        Proj.toSpecCoeff (E.obj.gradedSectionsGrading W.toOpens) := by
    refine proj_comp_toSpecCoeff_of_awayι (D.obj.gradedSectionsGrading W.toOpens)
      (E.obj.gradedSectionsGrading W.toOpens) (ψ W) (fun c => ?_) (α W).hom (hα W) (hcov W)
    exact (CommMon.gradedSectionsGradedHom_apply φ W.toOpens _).trans
      ((CommMon.gradedSectionsMap φ W.toOpens).commutes c)
  have hover : e₀.hom ≫ D.obj.relativeProjToBase = E.obj.relativeProjToBase := by
    refine colimit.hom_ext fun W => ?_
    have hD : colimit.ι D.obj.relativeProjGluingData.functor W ≫ D.obj.relativeProjToBase =
        D.obj.relativeProjGluingData.natTrans.app W ≫ W.toOpens.ι :=
      D.obj.relativeProjGluingData.ι_toBase W
    have hE : colimit.ι E.obj.relativeProjGluingData.functor W ≫ E.obj.relativeProjToBase =
        E.obj.relativeProjGluingData.natTrans.app W ≫ W.toOpens.ι :=
      E.obj.relativeProjGluingData.ι_toBase W
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.obj.relativeProjToBase)
      (hι W)).trans ((Category.assoc _ _ _).trans ((congrArg ((α W).hom ≫ ·) hD).trans ?_)))
    refine Eq.trans ?_ hE.symm
    rw [CommMon.relativeProjGluingData_natTrans_app, CommMon.relativeProjGluingData_natTrans_app]
    exact (congrArg ((α W).hom ≫ ·) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hbase W)).trans
        (Category.assoc _ _ _).symm))
  refine ⟨Over.isoMk e₀ hover, (isCoordinateProjComparison_iff D E φ _).2 fun W d hd s => ?_⟩
  change Proj.awayι _ (ψ W s.1) _ hd ≫ colimit.ι E.obj.relativeProjGluingData.functor W ≫
      e₀.hom = _
  refine (congrArg (Proj.awayι _ (ψ W s.1) _ hd ≫ ·) (hι W)).trans ?_
  exact (reassoc_of% (hα W d hd s.1 s.2)) _

end HodgeAtoms
