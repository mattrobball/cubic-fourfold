module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.degree_n_localization
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.chart_map_is_tildeChild3
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.degree_n_localization.api
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.chart_map_is_tildeChild3.api

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
theorem projChartAwayLiftCompat
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {B τ : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {x : A} {m : ℕ} (hx : x ∈ 𝒜 m) (hm : 0 < m) (n : ℤ)
    (b : HodgeAtoms.degreeNLocalization 𝒜 hx hm n)
    (y : Proj.basicOpen ℬ (f.toRingHom x))
    (hz : (AlgebraicGeometry.ProjectiveSpectrum.comap f hf y.val) ∈
      Proj.basicOpen 𝒜 x)
    [y.val.asHomogeneousIdeal.toIdeal.IsPrime]
    [(AlgebraicGeometry.ProjectiveSpectrum.comap f hf
      y.val).asHomogeneousIdeal.toIdeal.IsPrime] :
    Localization.awayLift (algebraMap B
        (Localization y.val.asHomogeneousIdeal.toIdeal.primeCompl))
        (f.toRingHom x)
        (IsLocalization.map_units
          (Localization y.val.asHomogeneousIdeal.toIdeal.primeCompl)
          (⟨f.toRingHom x, y.property⟩ :
            y.val.asHomogeneousIdeal.toIdeal.primeCompl))
        (Localization.awayMap f.toRingHom x b.1) =
      AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.localizationsMap
        f hf y.val
        (Localization.awayLift (algebraMap A (Localization
            (AlgebraicGeometry.ProjectiveSpectrum.comap f hf
              y.val).asHomogeneousIdeal.toIdeal.primeCompl)) x
          (IsLocalization.map_units _
            (⟨x, hz⟩ : (AlgebraicGeometry.ProjectiveSpectrum.comap f hf
              y.val).asHomogeneousIdeal.toIdeal.primeCompl)) b.1) := by
  classical
  have hlift_generic : ∀ {C : Type u} [CommRing C] (p : Ideal C) [p.IsPrime]
      (t : C) (ht : t ∉ p) (c : C) (r : ℕ),
      Localization.awayLift (algebraMap C (Localization p.primeCompl)) t
        (IsLocalization.map_units (Localization p.primeCompl)
          (⟨t, ht⟩ : p.primeCompl))
        (Localization.mk c ⟨t ^ r, ⟨r, rfl⟩⟩) =
      Localization.mk c ⟨t ^ r, fun h =>
        ht ((inferInstance : p.IsPrime).mem_of_pow_mem r h)⟩ := by
    intro C _ p hp t ht c r
    rw [Localization.mk_eq_mk' (M := p.primeCompl),
      IsLocalization.eq_mk'_iff_mul_eq]
    have hspec := IsLocalization.mk'_spec (Localization.Away t) c
      (⟨t ^ r, r, rfl⟩ : Submonoid.powers t)
    rw [← Localization.mk_eq_mk'] at hspec
    have hcong := congrArg (Localization.awayLift
      (algebraMap C (Localization p.primeCompl)) t
      (IsLocalization.map_units (Localization p.primeCompl)
        (⟨t, ht⟩ : p.primeCompl))) hspec
    rw [map_mul] at hcong
    simpa only [Localization.awayLift, IsLocalization.Away.lift_eq] using hcong
  have haway_mk : ∀ (a : A) (r : ℕ),
      Localization.awayMap f.toRingHom x
          (Localization.mk a ⟨x ^ r, ⟨r, rfl⟩⟩) =
        Localization.mk (f.toRingHom a)
          (⟨(f.toRingHom x) ^ r, ⟨r, rfl⟩⟩ :
            Submonoid.powers (f.toRingHom x)) := by
    intro a r
    rw [Localization.awayMap, Localization.mk_eq_mk',
      IsLocalization.Away.map_mk', ← Localization.mk_eq_mk']
    simp [map_pow]
  obtain ⟨r, d, hd, a, ha, hc⟩ :=
    (HodgeAtoms.mem_degreeNLocalization_iff 𝒜 hx hm n).mp b.2
  rw [hc]
  have hleft : Localization.awayLift (algebraMap B
      (Localization y.val.asHomogeneousIdeal.toIdeal.primeCompl))
      (f.toRingHom x)
      (IsLocalization.map_units
        (Localization y.val.asHomogeneousIdeal.toIdeal.primeCompl)
        (⟨f.toRingHom x, y.property⟩ :
          y.val.asHomogeneousIdeal.toIdeal.primeCompl))
      (Localization.awayMap f.toRingHom x
        (Localization.mk a ⟨x ^ r, ⟨r, rfl⟩⟩)) =
      Localization.mk (f.toRingHom a)
        ⟨(f.toRingHom x) ^ r, fun h =>
          y.property (y.val.isPrime.mem_of_pow_mem r h)⟩ := by
    rw [haway_mk a r]
    exact hlift_generic _ _ _ (f.toRingHom a) r
  have hright : AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.localizationsMap
      f hf y.val
      (Localization.awayLift (algebraMap A (Localization
          (AlgebraicGeometry.ProjectiveSpectrum.comap f hf
            y.val).asHomogeneousIdeal.toIdeal.primeCompl)) x
        (IsLocalization.map_units _
          (⟨x, hz⟩ : (AlgebraicGeometry.ProjectiveSpectrum.comap f hf
            y.val).asHomogeneousIdeal.toIdeal.primeCompl))
        (Localization.mk a ⟨x ^ r, ⟨r, rfl⟩⟩)) =
      Localization.mk (f.toRingHom a)
        ⟨(f.toRingHom x) ^ r, fun h =>
          y.property (y.val.isPrime.mem_of_pow_mem r h)⟩ := by
    rw [hlift_generic _ _ _ a r]
    rw [AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk]
    simp [map_pow]
    exact hz
  exact hleft.trans hright.symm

theorem projChartSectionChase
    {Y Y' Z W : Scheme.{u}} (σ : Y ⟶ Y') (ιU : Y' ⟶ Z) (ιV : Y ⟶ W)
    (j : W ⟶ Z) (OU : Z.Modules) (OV : W.Modules)
    {U : Z.Opens} {V : W.Opens} (hUV : V ≤ j ⁻¹ᵁ U) (h : σ ≫ ιU = ιV ≫ j)
    (hU : (⊤ : Y'.Opens) ≤ ιU ⁻¹ᵁ U) (hV : (⊤ : Y.Opens) ≤ ιV ⁻¹ᵁ V)
    {P : Y'.Modules} (fA : P ⟶ (Scheme.Modules.pullback ιU).obj OU)
    (φ : (Scheme.Modules.pullback j).obj OU ⟶ OV)
    (t : Γ(P, ⊤)) (sA : Γ(OU, U)) (sB : Γ(OV, V))
    (hsAeq : fA.app ⊤ t = ιU.pullbackSectionsLE OU U ⊤ hU sA)
    (hφsec : φ.app V (j.pullbackSectionsLE OU U V hUV sA) = sB) :
    (((Scheme.Modules.pullback σ).map fA ≫
      (Scheme.Modules.pullbackComp σ ιU).hom.app OU ≫
      (Scheme.Modules.pullbackCongr h).hom.app OU ≫
      (Scheme.Modules.pullbackComp ιV j).inv.app OU ≫
      (Scheme.Modules.pullback ιV).map φ).app ⊤
      (Scheme.Hom.pullbackSections σ P ⊤ t)) =
      ιV.pullbackSectionsLE OV V ⊤ hV sB := by
  classical
  have hstep1 : ((Scheme.Modules.pullback σ).map fA).app ⊤
        (Scheme.Hom.pullbackSections σ P ⊤ t) =
      Scheme.Hom.pullbackSections σ ((Scheme.Modules.pullback ιU).obj OU) ⊤
        (fA.app ⊤ t) := by
    have hnat := Scheme.Hom.pullbackSections_naturality σ P ⊤ fA t
    exact hnat
  have hcompU : (⊤ : Y.Opens) ≤ (σ ≫ ιU) ⁻¹ᵁ U := by
    intro z _
    exact hU (show σ z ∈ (⊤ : Y'.Opens) from trivial)
  have hstep3 : (((Scheme.Modules.pullbackComp σ ιU).hom.app OU).app ⊤
        (Scheme.Hom.pullbackSections σ ((Scheme.Modules.pullback ιU).obj OU) ⊤
          (fA.app ⊤ t))) =
      (σ ≫ ιU).pullbackSectionsLE OU U ⊤ hcompU sA := by
    erw [hsAeq,
      ← Scheme.Hom.pullbackSectionsLE_top (g := σ)
        (M := (Scheme.Modules.pullback ιU).obj OU)]
    exact Scheme.Hom.pullbackSectionsLE_comp_hom (g := ιU) (M := OU)
      (U := U) (f := σ) (V := ⊤) (hV := hU) (W := ⊤) (hW := le_top) sA
  have hcompV : (⊤ : Y.Opens) ≤ (ιV ≫ j) ⁻¹ᵁ U := by
    intro z _
    rw [← h]
    exact hU (show σ z ∈ (⊤ : Y'.Opens) from trivial)
  have hstep4 : (((Scheme.Modules.pullbackCongr h).hom.app OU).app ⊤
        ((σ ≫ ιU).pullbackSectionsLE OU U ⊤ hcompU sA)) =
      (ιV ≫ j).pullbackSectionsLE OU U ⊤ hcompV sA :=
    Scheme.Hom.pullbackSectionsLE_congr (g := σ ≫ ιU) (g' := ιV ≫ j)
      (M := OU) (U := U) (V := ⊤) (hV := hcompU) h sA
  have hstep5 : ((((Scheme.Modules.pullbackComp ιV j).inv.app OU).app ⊤
        ((ιV ≫ j).pullbackSectionsLE OU U ⊤ hcompV sA))) =
      ιV.pullbackSectionsLE ((Scheme.Modules.pullback j).obj OU) V ⊤ hV
        (j.pullbackSectionsLE OU U V hUV sA) :=
    Scheme.Hom.pullbackSectionsLE_comp (g := j) (M := OU) (U := U)
      (f := ιV) (V := V) (hV := hUV) (W := ⊤) (hW := hV) sA
  have hstep6 : (((Scheme.Modules.pullback ιV).map φ).app ⊤
        (ιV.pullbackSectionsLE ((Scheme.Modules.pullback j).obj OU) V ⊤ hV
          (j.pullbackSectionsLE OU U V hUV sA))) =
      ιV.pullbackSectionsLE OV V ⊤ hV
        (φ.app V (j.pullbackSectionsLE OU U V hUV sA)) :=
    Scheme.Hom.pullbackSectionsLE_naturality (g := ιV)
      (M := (Scheme.Modules.pullback j).obj OU) (U := V) (V := ⊤)
      (hV := hV) φ (j.pullbackSectionsLE OU U V hUV sA)
  have hsplit : (((Scheme.Modules.pullback σ).map fA ≫
        (Scheme.Modules.pullbackComp σ ιU).hom.app OU ≫
        (Scheme.Modules.pullbackCongr h).hom.app OU ≫
        (Scheme.Modules.pullbackComp ιV j).inv.app OU ≫
        (Scheme.Modules.pullback ιV).map φ).app ⊤
        (Scheme.Hom.pullbackSections σ P ⊤ t)) =
      ((Scheme.Modules.pullback ιV).map φ).app ⊤
        (((Scheme.Modules.pullbackComp ιV j).inv.app OU).app ⊤
          (((Scheme.Modules.pullbackCongr h).hom.app OU).app ⊤
            (((Scheme.Modules.pullbackComp σ ιU).hom.app OU).app ⊤
              (((Scheme.Modules.pullback σ).map fA).app ⊤
                (Scheme.Hom.pullbackSections σ P ⊤ t))))) := rfl
  rw [hsplit, hstep1, hstep3, hstep4, hstep5, hstep6, hφsec]

/-- Two morphisms out of the pullback along `Spec` of `ϕ` of an associated sheaf
agree if they agree on pullbacks of the global sections coming from the module. -/
theorem pullbackTildeHomEq {R S : Type u} [CommRing R] [CommRing S] (ϕ : R →+* S)
    {M : ModuleCat R} {N : (Spec (CommRingCat.of S)).Modules}
    {f g : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom ϕ))).obj
        ((tilde.functor (CommRingCat.of R)).obj M) ⟶ N}
    (h : ∀ b : M,
      f.app ⊤ (Scheme.Hom.pullbackSections (Spec.map (CommRingCat.ofHom ϕ))
          ((tilde.functor (CommRingCat.of R)).obj M) ⊤
          (tilde.toOpen (R := CommRingCat.of R) M ⊤ b)) =
        g.app ⊤ (Scheme.Hom.pullbackSections (Spec.map (CommRingCat.ofHom ϕ))
          ((tilde.functor (CommRingCat.of R)).obj M) ⊤
          (tilde.toOpen (R := CommRingCat.of R) M ⊤ b))) :
    f = g := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction
    (Spec.map (CommRingCat.ofHom ϕ))).homEquiv _ _).injective
  apply TauCeti.AlgebraicGeometry.tilde_hom_ext
  intro b
  have hf : ∀ k : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom ϕ))).obj
        ((tilde.functor (CommRingCat.of R)).obj M) ⟶ N,
      ((Scheme.Modules.pullbackPushforwardAdjunction
          (Spec.map (CommRingCat.ofHom ϕ))).homEquiv _ _ k).app ⊤
          (tilde.toOpen (R := CommRingCat.of R) M ⊤ b) =
        k.app ⊤ (Scheme.Hom.pullbackSections (Spec.map (CommRingCat.ofHom ϕ))
          ((tilde.functor (CommRingCat.of R)).obj M) ⊤
          (tilde.toOpen (R := CommRingCat.of R) M ⊤ b)) := by
    intro k
    have hcomp : (((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom ϕ))).unit.app
          ((tilde.functor (CommRingCat.of R)).obj M)).app ⊤ ≫
        ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom ϕ))).map k).app ⊤)
        (tilde.toOpen (R := CommRingCat.of R) M ⊤ b) =
      ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom ϕ))).map k).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom ϕ))).unit.app
          ((tilde.functor (CommRingCat.of R)).obj M)).app ⊤
          (tilde.toOpen (R := CommRingCat.of R) M ⊤ b)) :=
      CategoryTheory.ConcreteCategory.comp_apply _ _ _
    rw [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app, hcomp]
    simp only [Scheme.Modules.pushforward_map_app, TopologicalSpace.Opens.map_top]
    exact congrArg (fun s => k.app ⊤ s)
      (Scheme.Hom.pullbackSections_apply (Spec.map (CommRingCat.ofHom ϕ))
        ((tilde.functor (CommRingCat.of R)).obj M) ⊤
        (tilde.toOpen (R := CommRingCat.of R) M ⊤ b)).symm
  exact (hf f).trans ((h b).trans (hf g).symm)

/-- For each degree-`n` fraction `b`, the chart section on the `B` side picked
out by `g b` is also pulled back from the common twisting-sheaf section: the
left composite sends the pulled-back section of `b` and the right chart map
sends the section of `g b` to the same pulled-back section. -/
theorem projChartLSection
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {B τ : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {x : A} {m : ℕ} (hx : x ∈ 𝒜 m) (hm : 0 < m) (n : ℤ)
    (g : ModuleCat.of (HomogeneousLocalization.Away 𝒜 x)
        (HodgeAtoms.degreeNLocalization 𝒜 hx hm n) ⟶
      (ModuleCat.restrictScalars (HomogeneousLocalization.Away.map f x)).obj
        (ModuleCat.of (HomogeneousLocalization.Away ℬ (f x))
          (HodgeAtoms.degreeNLocalization ℬ (f.map_mem hx) hm n)))
    (hg : ∀ b : HodgeAtoms.degreeNLocalization 𝒜 hx hm n,
      (g b).1 = Localization.awayMap f.toRingHom x b.1)
    (h : Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f x)) ≫
        AlgebraicGeometry.Proj.awayι 𝒜 x hx hm =
      AlgebraicGeometry.Proj.awayι ℬ (f x) (f.map_mem hx) hm ≫
        AlgebraicGeometry.Proj.map f hf)
    (b : HodgeAtoms.degreeNLocalization 𝒜 hx hm n) :
    ∃ sB : Γ(Proj.twistingSheaf ℬ n, Proj.basicOpen ℬ (f x)),
      (HodgeAtoms.projTwistChartMap ℬ (f.map_mem hx) hm n).app ⊤
          (tilde.toOpen (R := CommRingCat.of
              (HomogeneousLocalization.Away ℬ (f x)))
            (ModuleCat.of (HomogeneousLocalization.Away ℬ (f x))
              (HodgeAtoms.degreeNLocalization ℬ (f.map_mem hx) hm n)) ⊤ (g b)) =
        (AlgebraicGeometry.Proj.awayι ℬ (f x) (f.map_mem hx) hm).pullbackSectionsLE
          (Proj.twistingSheaf ℬ n) (Proj.basicOpen ℬ (f x)) ⊤
          (AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen (f.map_mem hx) hm) sB ∧
      (((Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f x)))).map
            (HodgeAtoms.projTwistChartMap 𝒜 hx hm n) ≫
          (Scheme.Modules.pullbackComp
            (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f x)))
            (AlgebraicGeometry.Proj.awayι 𝒜 x hx hm)).hom.app
            (Proj.twistingSheaf 𝒜 n) ≫
          (Scheme.Modules.pullbackCongr h).hom.app (Proj.twistingSheaf 𝒜 n) ≫
          (Scheme.Modules.pullbackComp
            (AlgebraicGeometry.Proj.awayι ℬ (f x) (f.map_mem hx) hm)
            (AlgebraicGeometry.Proj.map f hf)).inv.app (Proj.twistingSheaf 𝒜 n) ≫
          (Scheme.Modules.pullback
            (AlgebraicGeometry.Proj.awayι ℬ (f x) (f.map_mem hx) hm)).map
            (AlgebraicGeometry.Proj.pullbackTwistingSheafMap f hf n)).app ⊤
          (Scheme.Hom.pullbackSections
            (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f x)))
            (tilde (ModuleCat.of (HomogeneousLocalization.Away 𝒜 x)
              (HodgeAtoms.degreeNLocalization 𝒜 hx hm n))) ⊤
            (tilde.toOpen (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 x))
              (ModuleCat.of (HomogeneousLocalization.Away 𝒜 x)
                (HodgeAtoms.degreeNLocalization 𝒜 hx hm n)) ⊤ b))) =
        (AlgebraicGeometry.Proj.awayι ℬ (f x) (f.map_mem hx) hm).pullbackSectionsLE
          (Proj.twistingSheaf ℬ n) (Proj.basicOpen ℬ (f x)) ⊤
          (AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen (f.map_mem hx) hm) sB := by
  classical
  have hspecA := HodgeAtoms.projTwistChartMap_spec 𝒜 hx hm n
  have hspecB := HodgeAtoms.projTwistChartMap_spec ℬ (f.map_mem hx) hm n
  have hUV : Proj.basicOpen ℬ (f x) ≤
      (AlgebraicGeometry.Proj.map f hf) ⁻¹ᵁ Proj.basicOpen 𝒜 x :=
    le_of_eq (AlgebraicGeometry.Proj.map_preimage_basicOpen f hf x).symm
  obtain ⟨sA, hsA_pt, hsA_eq⟩ := hspecA.2 b
  obtain ⟨sB, hsB_pt, hsB_eq⟩ := hspecB.2 (g b)
  refine ⟨sB, hsB_eq, ?_⟩
  have hcompat_b : sB =
      AlgebraicGeometry.Proj.twistingSheaf.comap f hf hUV sA := by
    apply AlgebraicGeometry.Proj.twistingSheaf.ext
    intro y
    haveI : (y.val.asHomogeneousIdeal.toIdeal).IsPrime := y.val.isPrime
    haveI : ((AlgebraicGeometry.ProjectiveSpectrum.comap f hf
        y.val).asHomogeneousIdeal.toIdeal).IsPrime :=
      (AlgebraicGeometry.ProjectiveSpectrum.comap f hf y.val).isPrime
    have hz : (AlgebraicGeometry.ProjectiveSpectrum.comap f hf y.val) ∈
        Proj.basicOpen 𝒜 x := hUV y.property
    exact (hsB_pt y).trans
      ((congrArg (fun t => Localization.awayLift (algebraMap B
          (Localization y.val.asHomogeneousIdeal.toIdeal.primeCompl))
          (f x)
          (IsLocalization.map_units
            (Localization y.val.asHomogeneousIdeal.toIdeal.primeCompl)
            (⟨f.toRingHom x, y.property⟩ :
              y.val.asHomogeneousIdeal.toIdeal.primeCompl)) t) (hg b)).trans
        ((projChartAwayLiftCompat 𝒜 ℬ f hf hx hm n b y hz).trans
          ((congrArg (AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.localizationsMap
              f hf y.val)
              (hsA_pt ⟨AlgebraicGeometry.ProjectiveSpectrum.comap f hf y.val,
                hz⟩).symm).trans
            (AlgebraicGeometry.Proj.twistingSheaf.comap_apply f hf hUV sA y).symm)))
  have hsJ : (AlgebraicGeometry.Proj.map f hf).pullbackSectionsLE
        (Proj.twistingSheaf 𝒜 n) (Proj.basicOpen 𝒜 x) (Proj.basicOpen ℬ (f x))
        hUV sA =
      Scheme.Hom.pullbackSections (AlgebraicGeometry.Proj.map f hf)
        (Proj.twistingSheaf 𝒜 n) (Proj.basicOpen 𝒜 x) sA :=
    Scheme.Hom.pullbackSectionsLE_self (g := AlgebraicGeometry.Proj.map f hf)
      (M := Proj.twistingSheaf 𝒜 n) (U := Proj.basicOpen 𝒜 x) sA
  have hφsec : (AlgebraicGeometry.Proj.pullbackTwistingSheafMap f hf n).app
        (Proj.basicOpen ℬ (f x))
        ((AlgebraicGeometry.Proj.map f hf).pullbackSectionsLE (Proj.twistingSheaf 𝒜 n)
          (Proj.basicOpen 𝒜 x) (Proj.basicOpen ℬ (f x)) hUV sA) =
      AlgebraicGeometry.Proj.twistingSheaf.comap f hf
        (U := Proj.basicOpen 𝒜 x) Set.Subset.rfl sA := by
    rw [hsJ]
    exact AlgebraicGeometry.Proj.pullbackTwistingSheafMap_app_pullbackSections
      (f := f) (hf := hf) (n := n) (Proj.basicOpen 𝒜 x) sA
  have hQ := projChartSectionChase
    (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f x)))
    (AlgebraicGeometry.Proj.awayι 𝒜 x hx hm)
    (AlgebraicGeometry.Proj.awayι ℬ (f x) (f.map_mem hx) hm)
    (AlgebraicGeometry.Proj.map f hf) (Proj.twistingSheaf 𝒜 n) (Proj.twistingSheaf ℬ n)
    hUV h
    (AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen hx hm)
    (AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen (f.map_mem hx) hm)
    (HodgeAtoms.projTwistChartMap 𝒜 hx hm n)
    (AlgebraicGeometry.Proj.pullbackTwistingSheafMap f hf n)
    (tilde.toOpen (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 x))
      (ModuleCat.of (HomogeneousLocalization.Away 𝒜 x)
        (HodgeAtoms.degreeNLocalization 𝒜 hx hm n)) ⊤ b) sA sB hsA_eq
    (hφsec.trans hcompat_b.symm)
  exact hQ

end HodgeAtoms
