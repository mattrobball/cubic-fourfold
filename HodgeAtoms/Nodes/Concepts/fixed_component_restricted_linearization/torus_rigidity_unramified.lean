module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.Unramified.Pi
public import TauCeti.RingTheory.Flat.Pi
public import StacksFrontier.RingTheory.FormallySmooth.FaithfullyFlatDescent
public import HodgeAtoms.Nodes.«def».stack_layer.separated_dm_isom_scheme_finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.EquivariantFixedComponentData

universe u

/-- If an affine scheme map comes from a point lying in the image of an affine cover of the
source, then the corresponding prime of the target global sections lifts along the ring map. -/
lemma exists_prime_comap_eq_of_point {X Z : Scheme.{u}} [IsAffine X] [IsAffine Z]
    (g : Z ⟶ X) (p : PrimeSpectrum (Γ(X, ⊤))) (z : Z)
    (hz : g.base z = X.isoSpec.inv.base p) :
    ∃ q : PrimeSpectrum (Γ(Z, ⊤)), PrimeSpectrum.comap (g.appTop.hom) q = p := by
  let zspec : Spec Γ(Z, ⊤) := Z.isoSpec.hom.base z
  have hnat := Scheme.isoSpec_hom_naturality g
  have hpt : Spec.map g.appTop zspec = X.isoSpec.hom.base (g.base z) := by
    have h := congrArg (fun φ : Z ⟶ Spec Γ(X, ⊤) => φ.base z) hnat
    simpa [zspec, Scheme.Hom.comp_apply] using h
  have hpt' : Spec.map g.appTop zspec = p := by
    rw [hpt, hz]
    have hinv := congrArg (fun φ : Spec Γ(X, ⊤) ⟶ Spec Γ(X, ⊤) => φ.base p)
      X.isoSpec.inv_hom_id
    change X.isoSpec.hom.base (X.isoSpec.inv.base p) = p at hinv
    exact hinv
  refine ⟨zspec, ?_⟩
  -- Both sides are points of `Spec Γ(X, ⊤) = PrimeSpectrum Γ(X, ⊤)`.
  exact hpt'

/-- Formal unramifiedness descends along a surjective étale morphism of affine schemes. -/
theorem formallyUnramified_of_etale_cover {X Y E : Scheme.{u}} (f : X ⟶ Y) (q : E ⟶ X)
    (hq_et : Etale q) (hq_surj : Surjective q)
    (hcomp : FormallyUnramified (q ≫ f))
    [IsAffine X] [IsAffine Y] : FormallyUnramified f := by
  classical
  rw [HasRingHomProperty.iff_of_isAffine (P := @FormallyUnramified)]
  let R := (Γ(Y, ⊤) : Type u)
  let B := (Γ(X, ⊤) : Type u)
  letI : Algebra R B := f.appTop.hom.toAlgebra
  change Algebra.FormallyUnramified R B
  have hEt := Etale.iff_flat_and_formallyUnramified.mp hq_et
  letI : Flat q := hEt.1
  letI : LocallyOfFinitePresentation q := hEt.2.2
  letI : UniversallyOpen q := UniversallyOpen.of_flat q
  have hq_open : IsOpenMap q := Scheme.Hom.isOpenMap q
  have hU_open : ∀ U : E.affineOpens, IsOpen (q '' (U.val : Set E)) :=
    fun U => hq_open (U.val : Set E) U.val.isOpen
  have hcover : (Set.univ : Set X) ⊆
      ⋃ U : E.affineOpens, q '' (U.val : Set E) := by
    intro x _
    obtain ⟨e, he⟩ := hq_surj.surj x
    obtain ⟨W, hWaff, heW, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := E) (x := e) (U := ⊤) (by trivial)
    exact Set.mem_iUnion.mpr ⟨⟨W, hWaff⟩, e, heW, he⟩
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover
    (fun U : E.affineOpens => q '' (U.val : Set E)) hU_open hcover
  let ι := {U : E.affineOpens // U ∈ t}
  haveI : Finite ι := (Finset.finite_toSet t).to_subtype
  let E_i : ι → Scheme.{u} := fun i => i.1.1.toScheme
  let g_i : ∀ i, E_i i ⟶ X := fun i => i.1.1.ι ≫ q
  let C : ι → Type u := fun i => (Γ(E_i i, ⊤) : Type u)
  haveI : ∀ i, IsAffine (E_i i) := fun i => i.1.property
  let algB (i : ι) : Algebra B (C i) := (g_i i).appTop.hom.toAlgebra
  let algR (i : ι) : Algebra R (C i) := ((g_i i ≫ f).appTop.hom).toAlgebra
  letI : ∀ i, Algebra B (C i) := algB
  letI : ∀ i, Algebra R (C i) := algR
  haveI tower_i : ∀ i, IsScalarTower R B (C i) := by
    intro i
    letI : Algebra B (C i) := algB i
    letI : Algebra R (C i) := algR i
    apply IsScalarTower.of_algebraMap_eq
    intro r
    change (g_i i ≫ f).appTop.hom r = (g_i i).appTop.hom (f.appTop.hom r)
    have htop : (g_i i ≫ f).appTop = f.appTop ≫ (g_i i).appTop :=
      Scheme.Hom.comp_appTop (g_i i) f
    rw [htop]
    simp [CommRingCat.hom_comp, RingHom.comp_apply]
  have hprime : ∀ p : PrimeSpectrum B,
      ∃ i, ∃ r : PrimeSpectrum (C i),
        PrimeSpectrum.comap (algebraMap B (C i)) r = p := by
    intro p
    let x : X := X.isoSpec.inv.base p
    have hx : x ∈ ⋃ U ∈ t, q '' (U.val : Set E) := by
      simpa using ht (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨U, hUt, e, heU, hqe⟩ := hx
    let i : ι := ⟨U, hUt⟩
    haveI : IsAffine (E_i i) := i.1.property
    let z : E_i i := ⟨e, heU⟩
    refine ⟨i, ?_⟩
    have hgz : (g_i i).base z = X.isoSpec.inv.base p := by
      change q.base e = X.isoSpec.inv.base p
      exact hqe
    obtain ⟨r, hr⟩ := exists_prime_comap_eq_of_point (g_i i) p z hgz
    refine ⟨r, ?_⟩
    change PrimeSpectrum.comap (g_i i).appTop.hom r = p
    exact hr
  have hUnram_i : ∀ i, Algebra.FormallyUnramified R (C i) := by
    intro i
    letI : Algebra R (C i) := algR i
    rw [← RingHom.formallyUnramified_algebraMap]
    change ((g_i i ≫ f).appTop.hom).FormallyUnramified
    have hUi_et : Etale i.1.1.ι := inferInstance
    letI : FormallyUnramified i.1.1.ι := inferInstance
    have hscheme : FormallyUnramified (g_i i ≫ f) := by
      have hc : FormallyUnramified (i.1.1.ι ≫ (q ≫ f)) :=
        MorphismProperty.comp_mem (@FormallyUnramified) i.1.1.ι (q ≫ f)
          (by infer_instance : FormallyUnramified i.1.1.ι) hcomp
      simpa [g_i, Category.assoc] using hc
    exact HasRingHomProperty.appTop (P := @FormallyUnramified) (g_i i ≫ f) hscheme
  have hEtScheme_i : ∀ i, Etale (g_i i) := by
    intro i
    have hUi_et : Etale i.1.1.ι := inferInstance
    exact Etale.etale_comp i.1.1.ι q
  have hEtRing_i : ∀ i, (g_i i).appTop.hom.Etale := fun i =>
    HasRingHomProperty.appTop (P := @Etale) (g_i i) (hEtScheme_i i)
  have hFormalEtale_i : ∀ i, Algebra.FormallyEtale B (C i) := by
    intro i
    letI : Algebra B (C i) := algB i
    haveI hEtAlg : @Algebra.Etale B (C i) _ _ (g_i i).appTop.hom.toAlgebra :=
      (hEtRing_i i).toAlgebra
    exact @Algebra.Etale.formallyEtale B (C i) _ _ (g_i i).appTop.hom.toAlgebra hEtAlg
  have hFlat_i : ∀ i, Module.Flat B (C i) := by
    intro i
    letI : Algebra B (C i) := algB i
    exact (RingHom.Etale.iff_flat_and_formallyUnramified.mp (hEtRing_i i)).1
  let Cprod := ∀ i, C i
  haveI : IsScalarTower R B Cprod := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    funext i
    letI : Algebra B (C i) := algB i
    letI : Algebra R (C i) := algR i
    haveI : IsScalarTower R B (C i) := tower_i i
    exact IsScalarTower.algebraMap_apply R B (C i) r
  have hUnramProd : Algebra.FormallyUnramified R Cprod :=
    (Algebra.FormallyUnramified.pi_iff (fun i => C i)).mpr hUnram_i
  have hEtaleProd : Algebra.FormallyEtale B Cprod :=
    (Algebra.FormallyEtale.pi_iff (fun i => C i)).mpr hFormalEtale_i
  have hFlatProd : Module.Flat B Cprod := by
    letI : ∀ i, Module.Flat B (C i) := hFlat_i
    exact inferInstance
  have hFF : Module.FaithfullyFlat B Cprod := by
    apply Module.FaithfullyFlat.pi_of_exists_submodule_ne_top
    intro m hm
    let p : PrimeSpectrum B := ⟨m, hm.isPrime⟩
    obtain ⟨i, r, hr⟩ := hprime p
    refine ⟨i, ?_⟩
    letI : Algebra B (C i) := algB i
    intro htop
    have hsmul : m • (⊤ : Submodule B (C i)) =
        (m.map (algebraMap B (C i))).restrictScalars B :=
      Ideal.smul_top_eq_map m
    have hmem : (1 : C i) ∈ m • (⊤ : Submodule B (C i)) := by
      rw [htop]
      trivial
    rw [hsmul] at hmem
    have hle : m.map (algebraMap B (C i)) ≤ r.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      change m ≤ PrimeSpectrum.comap (algebraMap B (C i)) r
      rw [hr]
    have hmem' : (1 : C i) ∈ m.map (algebraMap B (C i)) := hmem
    exact r.isPrime.ne_top ((Ideal.eq_top_iff_one r.asIdeal).mpr (hle hmem'))
  haveI : Module.Flat B Cprod := hFlatProd
  haveI : Module.FaithfullyFlat B Cprod := hFF
  haveI : Algebra.FormallyUnramified R Cprod := hUnramProd
  haveI : Algebra.FormallyEtale B Cprod := hEtaleProd
  haveI : Subsingleton (Algebra.H1Cotangent B Cprod) :=
    Algebra.FormallyEtale.subsingleton_h1Cotangent (R := B) (A := Cprod)
  exact Stacks.RingTheory.FormallySmoothDescent.formallyUnramified_of_faithfullyFlat R B Cprod

/-- The isomorphism scheme of two maps to a separated Deligne-Mumford stack represents the
isomorphism presheaf as a finite formally unramified morphism over its base. -/
theorem formallyUnramified_of_finite_isomPointwise {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hDM : IsDeligneMumford Z.X)
    (W : Scheme.{u})
    (a b : StackInGroupoids.Hom (schemeStack W) Z.X)
    (I : Scheme.{u}) (f : I ⟶ W) [IsFinite f]
    (e : yoneda.obj I ≅ StacksBridge.isomPointwise a b)
    (he : e.hom ≫ StacksBridge.isomPointwiseToBase a b = yoneda.map f) :
    FormallyUnramified f := by
  classical
  have hrepa := scheme_to_DMStack_representable (X := Z.X) hDM W a
  obtain ⟨-, -, hR0exists⟩ := hrepa
  obtain ⟨R0, -⟩ := hR0exists W b
  obtain ⟨π, hπ_unram, -⟩ :=
    unramified_diagonal_of_dm Z.X hDM W a b R0
  obtain ⟨isoPW, hisoPW_hom, -⟩ :=
    StacksBridge.isomSpace_iso_isomPointwise R0
  have isoPW_base : isoPW.hom ≫ StacksBridge.isomPointwiseToBase a b = R0.isomToBase := by
    ext X s
    obtain ⟨i, hi⟩ := hisoPW_hom X s
    show (StacksBridge.isomPointwiseToBase a b).app X (isoPW.hom.app X s) =
      R0.isomToBase.app X s
    rw [hi]
    exact StacksBridge.isomPointwiseToBase_app a b X _ 
  let iso : R0.isomSpace ≅ yoneda.obj I := isoPW ≪≫ e.symm
  have he' : StacksBridge.isomPointwiseToBase a b = e.inv ≫ yoneda.map f := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbase : iso.hom ≫ yoneda.map f = R0.isomToBase := by
    change (isoPW.hom ≫ e.inv) ≫ yoneda.map f = R0.isomToBase
    rw [Category.assoc, ← he', isoPW_base]
  let q : π.U ⟶ I := yoneda.preimage (π.a ≫ iso.hom)
  have hq_yoneda : yoneda.map q = π.a ≫ iso.hom := by
    dsimp only [q]
    exact Functor.map_preimage yoneda (π.a ≫ iso.hom)
  have hatlas : EtaleAtlas (yoneda.map q) := by
    rw [hq_yoneda]
    exact π.isEtaleAtlas.comp_iso iso
  have hq_et_surj : Etale q ∧ Surjective q :=
    (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff q).mp hatlas
  have hqf_map : yoneda.map (q ≫ f) = π.a ≫ R0.isomToBase := by
    rw [Functor.map_comp, hq_yoneda, Category.assoc, hbase]
  have hqf_eq : q ≫ f = yoneda.preimage (π.a ≫ R0.isomToBase) := by
    apply Functor.map_injective yoneda
    rw [Functor.map_preimage]
    exact hqf_map
  have hcomp : FormallyUnramified (q ≫ f) := by
    rw [hqf_eq]
    exact hπ_unram
  haveI : IsZariskiLocalAtTarget @FormallyUnramified :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtTarget @FormallyUnramified
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @FormallyUnramified) W.affineCover]
  intro i
  change FormallyUnramified (pullback.snd f (W.affineCover.f i))
  let f_i := pullback.snd f (W.affineCover.f i)
  haveI : IsFinite f_i := inferInstance
  haveI : IsAffine (W.affineCover.X i) := Scheme.isAffine_affineCover W i
  haveI : IsAffine (pullback f (W.affineCover.f i)) := isAffine_of_isAffineHom f_i
  let p := pullback.fst f (W.affineCover.f i)
  let q_i := pullback.snd q p
  have hqi_et : Etale q_i := by
    haveI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) p :=
      MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange @Etale p
    exact MorphismProperty.pullback_snd (P := @Etale) q p hq_et_surj.1
  have hqi_surj : Surjective q_i := by
    haveI : MorphismProperty.IsStableUnderBaseChangeAlong (@Surjective) p :=
      MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange @Surjective p
    exact MorphismProperty.pullback_snd (P := @Surjective) q p hq_et_surj.2
  have hcomp_i : FormallyUnramified (q_i ≫ f_i) := by
    haveI : FormallyUnramified (W.affineCover.f i) := by
      letI : Etale (W.affineCover.f i) := inferInstance
      exact inferInstance
    have hcomp2 : FormallyUnramified ((q_i ≫ f_i) ≫ W.affineCover.f i) := by
      have hleft : (q_i ≫ f_i) ≫ W.affineCover.f i =
          (pullback.fst q p) ≫ (q ≫ f) := by
        dsimp only [q_i, f_i, p]
        rw [Category.assoc, ← pullback.condition (f := f) (g := W.affineCover.f i),
          ← Category.assoc, ← pullback.condition (f := q) (g := pullback.fst f (W.affineCover.f i)),
          Category.assoc]
      rw [hleft]
      haveI : IsOpenImmersion p := by
        dsimp only [p]
        exact inferInstance
      letI : Etale (pullback.fst q p) := inferInstance
      letI : FormallyUnramified (pullback.fst q p) := inferInstance
      exact MorphismProperty.comp_mem (@FormallyUnramified) (pullback.fst q p) (q ≫ f)
        (by infer_instance) hcomp
    haveI := hcomp2
    exact FormallyUnramified.of_comp (q_i ≫ f_i) (W.affineCover.f i)
  exact formallyUnramified_of_etale_cover f_i q_i hqi_et hqi_surj hcomp_i

end HodgeAtoms.EquivariantFixedComponentData
