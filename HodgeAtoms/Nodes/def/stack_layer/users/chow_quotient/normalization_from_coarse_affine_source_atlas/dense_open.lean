module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Coproduct
public import TauCeti.AlgebraicGeometry.Normalization.Finite
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.ResidueField

public section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

private lemma finite_genericPoints {D : Scheme.{u}} [IsNoetherian D] :
    Finite (genericPoints D) :=
  (genericPoints.finite finite_irreducibleComponents_of_isNoetherian).to_subtype

private lemma genericPointScheme_isAffine (D : Scheme.{u}) [IsNoetherian D] :
    IsAffine D.genericPointScheme :=
  letI := finite_genericPoints (D := D)
  inferInstance

/-- The inclusion of one residue-field component of the generic-point scheme. -/
private noncomputable abbrev componentHom {D : Scheme.{u}} (y : genericPoints D) :
    Spec (D.residueField y) ⟶ D.genericPointScheme :=
  Sigma.ι (fun y : genericPoints D ↦ Spec (D.residueField y)) y

private lemma isOpenImmersion_componentHom {D : Scheme.{u}} (y : genericPoints D) :
    IsOpenImmersion (componentHom y) :=
  (sigmaOpenCover _).map_prop y

private lemma componentHom_comp_fromGenericPointScheme {D : Scheme.{u}} (y : genericPoints D) :
    componentHom y ≫ D.fromGenericPointScheme = D.fromSpecResidueField (y : D) := by
  simp [componentHom]

/-- The index type of generic points of `D` lying in an open `V`. -/
private abbrev Jset {D : Scheme.{u}} (V : D.Opens) : Type _ :=
  {y : genericPoints D // (y : D) ∈ V}

private instance finite_Jset {D : Scheme.{u}} [IsNoetherian D] {V : D.Opens} :
    Finite (Jset V) :=
  have : Finite (genericPoints D) := finite_genericPoints
  Finite.of_injective Subtype.val Subtype.val_injective

private lemma opensRange_disjoint {D : Scheme.{u}} {y z : genericPoints D} (h : y ≠ z) :
    Disjoint (componentHom y).opensRange (componentHom z).opensRange :=
  disjoint_opensRange_sigmaι _ y z h

/-- The points of the generic-point scheme over `V` are exactly the points of the components
whose indexing generic point lies in `V`. -/
private lemma preimage_fromGenericPointScheme_eq_componentOpens {D : Scheme.{u}} (V : D.Opens) :
    D.fromGenericPointScheme ⁻¹ᵁ V =
      ⨆ j : Jset V, (componentHom j.1).opensRange := by
  ext p
  constructor
  · intro hp
    obtain ⟨⟨y, t⟩, rfl⟩ := (sigmaMk _).surjective p
    rw [sigmaMk_mk] at hp
    change D.fromGenericPointScheme (componentHom y t) ∈ V at hp
    rw [Scheme.fromGenericPointScheme_ι_apply] at hp
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hp⟩, ?_⟩
    exact Scheme.Hom.mem_opensRange.mpr ⟨t, (sigmaMk_mk _ _ _).symm⟩
  · intro hp
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    obtain ⟨t, rfl⟩ := Scheme.Hom.mem_opensRange.mp hj
    change D.fromGenericPointScheme (componentHom j.1 t) ∈ V
    rw [Scheme.fromGenericPointScheme_ι_apply]
    exact j.2

/-- In the small affine open of a generic point, every prime dominates the prime of the
generic point: the generic point specializes to every point of the open. -/
private lemma primeIdealOf_le_of_mem_closure {D : Scheme.{u}} [IsNoetherian D]
    {V : D.Opens} (hVaff : IsAffineOpen V) (y₀ : genericPoints D) (hy : y₀.1 ∈ V)
    (hVcl : (V : Set D) ⊆ closure {y₀.1}) (q : PrimeSpectrum Γ(D, V)) :
    (hVaff.primeIdealOf ⟨y₀.1, hy⟩).asIdeal ≤ q.asIdeal := by
  have hqV : hVaff.fromSpec q ∈ V := hVaff.range_fromSpec.subset ⟨q, rfl⟩
  have hsp : y₀.1 ⤳ hVaff.fromSpec q :=
    specializes_iff_mem_closure.mpr (hVcl hqV)
  have hspV : (⟨y₀.1, hy⟩ : V) ⤳ ⟨hVaff.fromSpec q, hqV⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp hsp
  have hqeq : hVaff.primeIdealOf ⟨hVaff.fromSpec q, hqV⟩ = q :=
    hVaff.fromSpec.isOpenEmbedding.injective (hVaff.fromSpec_primeIdealOf _)
  have hsp' : hVaff.primeIdealOf ⟨y₀.1, hy⟩ ⤳ hVaff.primeIdealOf ⟨hVaff.fromSpec q, hqV⟩ :=
    hspV.map hVaff.isoSpec.hom.continuous
  rw [hqeq] at hsp'
  exact PrimeSpectrum.le_iff_specializes _ _ |>.mpr hsp'

/-- The prime of the generic point in the small affine open is minimal. -/
private lemma primeIdealOf_mem_minimalPrimes {D : Scheme.{u}} [IsNoetherian D]
    {V : D.Opens} (hVaff : IsAffineOpen V) (y₀ : genericPoints D) (hy : y₀.1 ∈ V)
    (hVcl : (V : Set D) ⊆ closure {y₀.1}) :
    (hVaff.primeIdealOf ⟨y₀.1, hy⟩).asIdeal ∈ minimalPrimes Γ(D, V) := by
  rw [minimalPrimes_eq_minimals, Set.mem_ofPred_eq]
  refine ⟨(hVaff.primeIdealOf ⟨y₀.1, hy⟩).isPrime, fun q hq hqp => ?_⟩
  exact primeIdealOf_le_of_mem_closure hVaff y₀ hy hVcl ⟨q, hq⟩

/-- Evaluation at the generic point kills exactly the prime of the generic point. -/
private lemma evaluation_eq_zero_iff_mem_primeIdealOf {D : Scheme.{u}}
    {V : D.Opens} (hVaff : IsAffineOpen V) (y₀ : genericPoints D) (hy : y₀.1 ∈ V)
    (a : Γ(D, V)) :
    (D.evaluation V y₀.1 hy) a = 0 ↔
      a ∈ (hVaff.primeIdealOf ⟨y₀.1, hy⟩).asIdeal := by
  rw [D.evaluation_eq_zero_iff_notMem_basicOpen y₀.1 hy a]
  have h := IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf hVaff ⟨y₀.1, hy⟩ a
  exact (not_iff_not.mpr h).trans not_not

/-- Every element of the residue field is a ratio of values of sections over the small
affine open, with denominator outside the prime of the generic point. -/
private lemma exists_evaluation_div {D : Scheme.{u}} [IsNoetherian D]
    {V : D.Opens} (hVaff : IsAffineOpen V) (y₀ : genericPoints D) (hy : y₀.1 ∈ V)
    (α : D.residueField y₀.1) :
    ∃ a s : Γ(D, V), s ∉ (hVaff.primeIdealOf ⟨y₀.1, hy⟩).asIdeal ∧
      α * (D.evaluation V y₀.1 hy) s = (D.evaluation V y₀.1 hy) a := by
  obtain ⟨z, hz⟩ := IsLocalRing.residue_surjective α
  let := D.presheaf.algebra_section_stalk ⟨y₀.1, hy⟩
  letI := hVaff.isLocalization_stalk ⟨y₀.1, hy⟩
  obtain ⟨⟨a, ⟨t, ht⟩⟩, hz'⟩ :=
    IsLocalization.mk'_surjective (hVaff.primeIdealOf ⟨y₀.1, hy⟩).asIdeal.primeCompl z
  have htm : t ∉ (hVaff.primeIdealOf ⟨y₀.1, hy⟩).asIdeal := ht
  refine ⟨a, t, htm, ?_⟩
  have hza : z * algebraMap Γ(D, V) (D.presheaf.stalk y₀.1) t =
      algebraMap Γ(D, V) (D.presheaf.stalk y₀.1) a := by
    rw [← hz', mul_comm]
    exact IsLocalization.mk'_spec' (D.presheaf.stalk y₀.1) a ⟨t, ht⟩
  have hE : ∀ r : Γ(D, V), (D.evaluation V y₀.1 hy) r =
      IsLocalRing.residue (D.presheaf.stalk y₀.1)
        (algebraMap Γ(D, V) (D.presheaf.stalk y₀.1) r) := fun _ => rfl
  have h1 : IsLocalRing.residue (D.presheaf.stalk y₀.1)
      (algebraMap Γ(D, V) (D.presheaf.stalk y₀.1) a) =
      IsLocalRing.residue (D.presheaf.stalk y₀.1)
        (z * algebraMap Γ(D, V) (D.presheaf.stalk y₀.1) t) :=
    congrArg _ hza.symm
  rw [hE, hE, h1, map_mul, hz]
  rfl

/-- In a reduced ring, every element of a minimal prime is annihilated by some element
outside the prime. -/
private lemma exists_notMem_mul_eq_zero {A : Type*} [CommRing A] [IsReduced A]
    (p : Ideal A) (hp : p ∈ minimalPrimes A) (a : A) (ha : a ∈ p) :
    ∃ s ∉ p, s * a = 0 := by
  have hp' : p.IsPrime := hp.1.1
  have : p.IsPrime := hp'
  haveI := this
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hp'.ne_top (Subsingleton.elim p ⊤)
  have this : Nontrivial (Localization.AtPrime p) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h1 : algebraMap A (Localization.AtPrime p) 1 = 0 := by
      rw [map_one]; exact h.symm
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ _).mp h1
    have : (m : A) = 0 := by simpa using hm
    exact m.property (this ▸ Ideal.zero_mem p)
  let P₀ : PrimeSpectrum (Localization.AtPrime p) :=
    ⟨p.map (algebraMap A (Localization.AtPrime p)),
      Ideal.isPrime_map_of_isLocalizationAtPrime p (le_refl p)⟩
  have hsub : Subsingleton (PrimeSpectrum (Localization.AtPrime p)) :=
    IsLocalization.subsingleton_primeSpectrum_of_mem_minimalPrimes p hp _
  haveI := hsub
  have huniq : ∀ (I : Ideal (Localization.AtPrime p)) (hI : I.IsPrime),
      I = P₀.asIdeal := by
    intro I hI
    have e : (⟨I, hI⟩ : PrimeSpectrum (Localization.AtPrime p)) = P₀ :=
      Subsingleton.elim _ _
    exact congrArg PrimeSpectrum.asIdeal e
  have hnil : nilradical (Localization.AtPrime p) = ⊥ := nilradical_eq_zero _
  have hmap : p.map (algebraMap A (Localization.AtPrime p)) = ⊥ := by
    have hprimeuniq : sInf {I : Ideal (Localization.AtPrime p) | I.IsPrime} = P₀.asIdeal := by
      refine le_antisymm ?_ ?_
      · exact sInf_le P₀.2
      · refine le_sInf fun I hI => ?_
        rw [huniq I hI]
    rw [← hnil, nilradical_eq_sInf, hprimeuniq]
  have ha0 : algebraMap A (Localization.AtPrime p) a = 0 := by
    have hmem : algebraMap A (Localization.AtPrime p) a ∈
        p.map (algebraMap A (Localization.AtPrime p)) :=
      Ideal.mem_map_of_mem _ ha
    rw [hmap] at hmem
    exact Ideal.mem_bot.mp hmem
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ _).mp ha0
  refine ⟨m.1, m.property, ?_⟩
  simpa using hm

/-- In a reduced Noetherian ring, a minimal prime is annihilated by a single element outside it. -/
private lemma exists_notMem_mul_prime_eq_zero {A : Type*} [CommRing A]
    [IsReduced A] [IsNoetherianRing A]
    (p : Ideal A) (hp : p ∈ minimalPrimes A) :
    ∃ T ∉ p, ∀ a ∈ p, T * a = 0 := by
  classical
  have hp' : p.IsPrime := hp.1.1
  haveI := hp'
  obtain ⟨gens, hspan⟩ := (isNoetherianRing_iff_ideal_fg A).mp inferInstance p
  by_cases hgens : gens = ∅
  · refine ⟨1, fun h => hp'.ne_top (p.eq_top_iff_one.mpr h), fun a ha => ?_⟩
    rw [hgens] at hspan
    have ha' : a ∈ Ideal.span (↑(∅ : Finset A)) := hspan ▸ ha
    simp at ha'
    simp [ha']
  · choose t ht using fun g : ↥gens =>
      exists_notMem_mul_eq_zero p hp (g : A)
        (hspan ▸ Ideal.subset_span g.2)
    set T := ∏ g : ↥gens, t g
    refine ⟨T, ?_, ?_⟩
    · intro hT
      obtain ⟨g, -, hg⟩ :=
        (Ideal.IsPrime.prod_mem_iff (s := Finset.univ) (x := t)).mp hT
      exact (ht g).1 hg
    · intro a ha
      have ha' : a ∈ Ideal.span (gens : Set A) := hspan.symm ▸ ha
      rcases (Submodule.mem_span_finset').mp ha' with ⟨c, rfl⟩
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun g hg => ?_
      have key : T * (g : A) = 0 := by
        have h1 : T = t g * ∏ b ∈ Finset.univ.erase g, t b :=
          (Finset.mul_prod_erase Finset.univ t (Finset.mem_univ g)).symm
        calc T * (g : A) = t g * (∏ b ∈ Finset.univ.erase g, t b) * (g : A) := by rw [h1]
          _ = (t g * (g : A)) * ∏ b ∈ Finset.univ.erase g, t b := by ring
          _ = 0 := by rw [(ht g).2]; ring
      rw [smul_eq_mul, mul_left_comm, key, mul_zero]

/-- For every generic point `y₀` of a Noetherian scheme there is an affine open `V ∋ y₀`
inside `closure {y₀}`. -/
private lemma exists_affineOpen_subset_closure {D : Scheme.{u}} [IsNoetherian D]
    (y₀ : genericPoints D) :
    ∃ V : D.Opens, IsAffineOpen V ∧ y₀.1 ∈ V ∧
      ((V : D.Opens) : Set D) ⊆ closure {y₀.1} ∧
      ∀ y : genericPoints D, y ≠ y₀ → Disjoint ((V : D.Opens) : Set D) (closure {y.1}) := by
  classical
  haveI : Finite (genericPoints D) := finite_genericPoints
  have hnot : ∀ y : genericPoints D, y ≠ y₀ → y₀.1 ∉ closure {y.1} := by
    intro y hyy hmem
    have hsub0 : ({y₀.1} : Set D) ⊆ closure {y.1} := by simpa using hmem
    have hc : closure (closure ({y.1} : Set D)) = closure {y.1} := closure_closure
    have hsub : closure {y₀.1} ⊆ closure {y.1} := hc ▸ closure_mono hsub0
    have hBA : closure {y.1} ⊆ closure {y₀.1} :=
      (y₀.2).2 isIrreducible_singleton.closure hsub
    have heq : closure {y.1} = closure {y₀.1} := le_antisymm hBA hsub
    have hy_eq : y₀.1 = y.1 :=
      IsGenericPoint.eq isGenericPoint_closure (heq ▸ isGenericPoint_closure (x := y.1))
    exact hyy (Subtype.ext hy_eq.symm)
  have huniv : (⋃ y : genericPoints D, closure {y.1}) = (Set.univ : Set D) := by
    have h2 : closure (⋃ y : genericPoints D, ({y.1} : Set D)) =
        ⋃ y : genericPoints D, closure {y.1} :=
      closure_iUnion_of_finite _
    have h3 : (⋃ y : genericPoints D, ({y.1} : Set D)) = genericPoints D := by
      rw [Set.iUnion_singleton_eq_range, Subtype.range_coe]
    rw [h3, genericPoints.closure] at h2
    exact h2.symm
  have hFfin : ({y₀}ᶜ : Set (genericPoints D)).Finite := Set.toFinite _
  set Z : Set D := ⋃ y ∈ ({y₀}ᶜ : Set (genericPoints D)), closure {y.1} with hZ
  have hZc : IsClosed Z := hFfin.isClosed_biUnion fun y _ ↦ isClosed_closure
  set W : D.Opens := ⟨Zᶜ, hZc.isOpen_compl⟩ with hW
  have hy₀W : y₀.1 ∈ W := by
    by_contra hmem
    have hZy : y₀.1 ∈ Z := by
      by_contra hz
      exact hmem hz
    obtain ⟨y, hyS, hymem⟩ := Set.mem_iUnion₂.mp hZy
    exact hnot y hyS hymem
  have huniv' : closure {y₀.1} ∪ Z = (Set.univ : Set D) := by
    apply Set.eq_univ_of_forall
    intro x
    have hx := huniv.symm ▸ Set.mem_univ x
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
    by_cases hyy : y = y₀
    · exact Or.inl (hyy ▸ hy)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, hyy, hy⟩)
  obtain ⟨V, hVaff, hy₀V, hVW⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp D.isBasis_affineOpens) hy₀W
  refine ⟨V, hVaff, hy₀V, fun x hx => ?_, ?_⟩
  · have hxW : x ∈ W := hVW hx
    have hxZ : x ∉ Z := hxW
    have hmem := huniv' ▸ Set.mem_univ x
    rcases Set.mem_or_mem_of_mem_union hmem with hxC | hxC
    · exact hxC
    · exact absurd hxC hxZ
  · intro y hyy
    refine Set.disjoint_left.mpr fun x hx hxcl => ?_
    have hxW : x ∈ W := hVW hx
    have hxZ : x ∉ Z := hxW
    exact hxZ (Set.mem_iUnion₂.mpr ⟨y, hyy, hxcl⟩)

/-- Over an open `V` avoiding every other component's closure, the part of the generic-point
scheme above `V` is exactly component `y₀`. -/
private lemma fromGenericPointScheme_preimage_eq_opensRange {D : Scheme.{u}} [IsNoetherian D]
    {V : D.Opens} (y₀ : genericPoints D) (hy₀V : y₀.1 ∈ V)
    (hVdisj : ∀ y : genericPoints D, y ≠ y₀ →
      Disjoint ((V : D.Opens) : Set D) (closure {y.1})) :
    D.fromGenericPointScheme ⁻¹ᵁ V = (componentHom y₀).opensRange := by
  rw [preimage_fromGenericPointScheme_eq_componentOpens]
  ext p
  constructor
  · intro hp
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    obtain ⟨y, hy⟩ := j
    have hyy : y = y₀ := by
      by_contra hne
      exact Set.disjoint_left.mp (hVdisj y hne) hy
        (subset_closure (Set.mem_singleton _))
    subst hyy
    exact hj
  · intro hp
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y₀, hy₀V⟩, hp⟩

/-- One component of the generic-point scheme: over a small affine open around its generic
point, the relative normalization becomes an isomorphism over a dense open neighborhood. -/
private lemma exists_isIso_fromNormalization_restrict (D : Scheme.{u}) [IsReduced D] [IsNoetherian D]
    [QuasiCompact D.fromGenericPointScheme] [QuasiSeparated D.fromGenericPointScheme]
    [IsFinite D.fromGenericPointScheme.fromNormalization] (y₀ : genericPoints D) :
    ∃ W : D.Opens, y₀.1 ∈ W ∧
      IsIso (D.fromGenericPointScheme.fromNormalization ∣_ W) := by
  classical
  set g := D.fromGenericPointScheme with hg_def
  obtain ⟨V, hVaff, hy₀V, hVcl, hVdisj⟩ := exists_affineOpen_subset_closure y₀
  have hpre : g ⁻¹ᵁ V = (componentHom y₀).opensRange :=
    fromGenericPointScheme_preimage_eq_opensRange y₀ hy₀V hVdisj
  haveI := isOpenImmersion_componentHom y₀
  have hGV : IsAffineOpen (g⁻¹ᵁ V) := hpre ▸ isAffineOpen_opensRange (componentHom y₀)
  have hGViso : IsIso ((componentHom y₀).app (g⁻¹ᵁ V)) :=
    (componentHom y₀).isIso_app (g⁻¹ᵁ V) hpre.le
  let := (g.app V).hom.toAlgebra
  have hopen_eq : (D.fromSpecResidueField y₀.1) ⁻¹ᵁ V = (componentHom y₀) ⁻¹ᵁ (g⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, componentHom_comp_fromGenericPointScheme]
  let e1 : Γ(D.genericPointScheme, g⁻¹ᵁ V) ≅
      Γ(Spec (D.residueField y₀.1), (D.fromSpecResidueField y₀.1) ⁻¹ᵁ V) :=
    asIso ((componentHom y₀).app (g⁻¹ᵁ V)) ≪≫
      (Spec (D.residueField y₀.1)).presheaf.mapIso (eqToIso hopen_eq).op
  let e2 : Γ(D.genericPointScheme, g⁻¹ᵁ V) ≅ D.residueField y₀.1 :=
    e1 ≪≫ D.residueFieldSectionsIso y₀.1 hy₀V
  have he2_comm : g.app V ≫ e2.hom = D.evaluation V y₀.1 hy₀V := by
    have h1 : g.app V ≫ e1.hom = (D.fromSpecResidueField y₀.1).app V := by
      dsimp only [e1, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.op_hom]
      rw [← Category.assoc, ← Scheme.Hom.comp_app]
      exact (Scheme.Hom.congr_app (componentHom_comp_fromGenericPointScheme y₀).symm V).symm
    dsimp only [e2, Iso.trans_hom]
    rw [← Category.assoc, h1]
    exact Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom y₀.1 hy₀V
  have hfinA : Module.Finite Γ(D, V) (integralClosure Γ(D, V) Γ(D.genericPointScheme, g⁻¹ᵁ V)) :=
    (AlgebraicGeometry.Scheme.Hom.isFinite_fromNormalization_iff g).mp
      ‹IsFinite D.fromGenericPointScheme.fromNormalization› V hVaff
  obtain ⟨n, genB, hgenB⟩ := Module.Finite.exists_fin (R := Γ(D, V))
    (M := integralClosure Γ(D, V) Γ(D.genericPointScheme, g⁻¹ᵁ V))
  have hker_g : ∀ a : Γ(D, V), (g.app V).hom a = 0 ↔
      a ∈ (hVaff.primeIdealOf ⟨y₀.1, hy₀V⟩).asIdeal := by
    intro a
    have he2inj : Function.Injective e2.hom :=
      ((ConcreteCategory.isIso_iff_bijective e2.hom).mp inferInstance).injective
    have hE : ∀ r : Γ(D, V), (D.evaluation V y₀.1 hy₀V) r =
        e2.hom ((g.app V).hom r) := fun r => by
      have h : (D.evaluation V y₀.1 hy₀V) r = (g.app V ≫ e2.hom) r := by rw [he2_comm]
      exact h
    constructor
    · intro h
      have hE0 : (D.evaluation V y₀.1 hy₀V) a = 0 := by rw [hE, h, map_zero]
      exact (evaluation_eq_zero_iff_mem_primeIdealOf hVaff y₀ hy₀V a).mp hE0
    · intro h
      have hE0 : (D.evaluation V y₀.1 hy₀V) a = 0 :=
        (evaluation_eq_zero_iff_mem_primeIdealOf hVaff y₀ hy₀V a).mpr h
      rw [hE] at hE0
      exact he2inj (hE0.trans (map_zero _).symm)
  have hpmin : (hVaff.primeIdealOf ⟨y₀.1, hy₀V⟩).asIdeal ∈ minimalPrimes Γ(D, V) :=
    primeIdealOf_mem_minimalPrimes hVaff y₀ hy₀V hVcl
  have hE' : ∀ r : Γ(D, V), (D.evaluation V y₀.1 hy₀V) r =
      e2.hom ((g.app V).hom r) := fun r => by
    have h : (D.evaluation V y₀.1 hy₀V) r = (g.app V ≫ e2.hom) r := by rw [he2_comm]
    exact h
  have he2inj : Function.Injective e2.hom :=
    ((ConcreteCategory.isIso_iff_bijective e2.hom).mp inferInstance).injective
  -- each integral-closure generator is an evaluation ratio
  have hgen : ∀ i : Fin n, ∃ t : Γ(D, V),
      t ∉ (hVaff.primeIdealOf ⟨y₀.1, hy₀V⟩).asIdeal ∧
        ∃ a : Γ(D, V),
          (genB i : Γ(D.genericPointScheme, g⁻¹ᵁ V)) * (g.app V).hom t = (g.app V).hom a := by
    intro i
    obtain ⟨a, t, ht, hdiv⟩ :=
      exists_evaluation_div hVaff y₀ hy₀V
        (e2.hom (genB i : Γ(D.genericPointScheme, g⁻¹ᵁ V)))
    refine ⟨t, ht, a, he2inj ?_⟩
    rw [map_mul, ← hE', ← hE']
    exact hdiv
  choose t ht hta using hgen
  choose a ha using hta
  -- the punch element
  classical
  haveI := IsLocallyNoetherian.component_noetherian (X := D) ⟨V, hVaff⟩
  obtain ⟨T₁, hT₁, hT₁_kill⟩ :=
    exists_notMem_mul_prime_eq_zero (hVaff.primeIdealOf ⟨y₀.1, hy₀V⟩).asIdeal hpmin
  set T₂ := ∏ i, t i with hT₂def
  set T := T₁ * T₂ with hTdef
  have hpprime : (hVaff.primeIdealOf ⟨y₀.1, hy₀V⟩).asIdeal.IsPrime :=
    (hVaff.primeIdealOf ⟨y₀.1, hy₀V⟩).isPrime
  haveI := hpprime
  have hT₂ : T₂ ∉ (hVaff.primeIdealOf ⟨y₀.1, hy₀V⟩).asIdeal := by
    intro hmem
    obtain ⟨i, -, hi⟩ := hpprime.prod_mem_iff.mp hmem
    exact (ht i) hi
  have hT : T ∉ (hVaff.primeIdealOf ⟨y₀.1, hy₀V⟩).asIdeal := by
    intro hmem
    exact (hpprime.mul_mem_iff_mem_or_mem.mp hmem).elim hT₁ hT₂
  set W := D.basicOpen T with hWdef
  have hWV : W ≤ V := Scheme.basicOpen_le D T
  have hWaff : IsAffineOpen W := hVaff.basicOpen T
  have hy₀W : y₀.1 ∈ W := by
    rw [hWdef]
    exact (IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf hVaff ⟨y₀.1, hy₀V⟩ T).mpr hT
  have hpreW : g ⁻¹ᵁ W = D.genericPointScheme.basicOpen (g.app V T) :=
    Scheme.Hom.preimage_basicOpen g T
  letI instAlgS_S' : Algebra Γ(D.genericPointScheme, g ⁻¹ᵁ V)
      Γ(D.genericPointScheme, g ⁻¹ᵁ W) :=
    (D.genericPointScheme.presheaf.map
      (homOfLE (g.preimage_mono hWV) : g ⁻¹ᵁ W ⟶ g ⁻¹ᵁ V).op).hom.toAlgebra
  haveI instS := hGV.isLocalization_of_eq_basicOpen (g.app V T)
      (homOfLE (g.preimage_mono hWV) : g ⁻¹ᵁ W ⟶ g ⁻¹ᵁ V) hpreW
  letI instAlgA_S' : Algebra Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ W) :=
    ((algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V) Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
      (g.app V).hom).toAlgebra
  letI instAlgR_S' : Algebra Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W) :=
    (g.app W).hom.toAlgebra
  have h_alg_AS' : algebraMap Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ W) =
      (algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V) Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
        (g.app V).hom :=
    RingHom.algebraMap_toAlgebra ((algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V)
      Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp (g.app V).hom)
  have h_alg_SS' : algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V) Γ(D.genericPointScheme, g ⁻¹ᵁ W) =
      (D.genericPointScheme.presheaf.map
        (homOfLE (g.preimage_mono hWV) : g ⁻¹ᵁ W ⟶ g ⁻¹ᵁ V).op).hom :=
    RingHom.algebraMap_toAlgebra _
  have h_alg_AS : algebraMap Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V) = (g.app V).hom :=
    RingHom.algebraMap_toAlgebra _
  have h_alg_WS' : algebraMap Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W) = (g.app W).hom :=
    RingHom.algebraMap_toAlgebra _
  have h_alg_ARν : algebraMap Γ(D, V) Γ(D, W) =
      (D.presheaf.map (homOfLE hWV : W ⟶ V).op).hom :=
    RingHom.algebraMap_toAlgebra _
  have hring1 : algebraMap Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ W) =
      (algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V) Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
        (algebraMap Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)) := by
    rw [h_alg_AS', h_alg_SS', h_alg_AS]
  haveI tower1 : IsScalarTower Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)
      Γ(D.genericPointScheme, g ⁻¹ᵁ W) :=
    .of_algebraMap_eq' hring1
  have hnat : D.presheaf.map (homOfLE hWV).op ≫ g.app W =
      g.app V ≫ D.genericPointScheme.presheaf.map
        ((TopologicalSpace.Opens.map g.base).map (homOfLE hWV)).op :=
    g.naturality _
  have hsub : (TopologicalSpace.Opens.map g.base).map (homOfLE hWV) =
      homOfLE (g.preimage_mono hWV) :=
    Subsingleton.elim _ _
  rw [hsub] at hnat
  have hring2 : algebraMap Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ W) =
      (algebraMap Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
        (algebraMap Γ(D, V) Γ(D, W)) := by
    rw [h_alg_AS', h_alg_SS', h_alg_WS', h_alg_ARν]
    have e := congrArg (fun f : Γ(D, V) ⟶ Γ(D.genericPointScheme, g ⁻¹ᵁ W) => f.hom) hnat
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at e
    exact e.symm
  haveI tower2 : IsScalarTower Γ(D, V) Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W) :=
    .of_algebraMap_eq' hring2
  -- the integral closure over the basic open is the localization of the integral closure
  have hFmem : ∀ b : ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)),
      algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V) Γ(D.genericPointScheme, g ⁻¹ᵁ W)
          (b : Γ(D.genericPointScheme, g ⁻¹ᵁ V)) ∈
        integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W) := by
    rintro ⟨b, hb⟩
    rw [mem_integralClosure_iff] at hb ⊢
    have hpb' : Polynomial.aeval (b : Γ(D.genericPointScheme, g ⁻¹ᵁ V)) hb.choose = 0 :=
      hb.choose_spec.2
    refine ⟨hb.choose.map (algebraMap Γ(D, V) Γ(D, W)), hb.choose_spec.1.map _, ?_⟩
    have hma := Polynomial.map_aeval_eq_aeval_map
      (R := Γ(D, V)) (S := Γ(D.genericPointScheme, g ⁻¹ᵁ V)) (T := Γ(D, W))
      (U := Γ(D.genericPointScheme, g ⁻¹ᵁ W))
      (φ := algebraMap Γ(D, V) Γ(D, W))
      (ψ := algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V) Γ(D.genericPointScheme, g ⁻¹ᵁ W))
      (show (algebraMap Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
            (algebraMap Γ(D, V) Γ(D, W)) =
          (algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V) Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
            (algebraMap Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))
          from hring2.symm.trans hring1) hb.choose b
    rw [show Polynomial.aeval b hb.choose = 0 from hpb', map_zero] at hma
    exact hma.symm
  have hFmemA : ∀ a : Γ(D, V),
      (((algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V) Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
        (integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)).val).comp
        (algebraMap Γ(D, V) ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)))) a ∈
        integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W) :=
    fun a => hFmem _
  letI instAlgB₀_B' : Algebra
      ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))
      ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)) :=
    RingHom.toAlgebra (((algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V)
        Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
      (integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)).val).codRestrict
        (integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)) hFmem)
  letI instAlgB'_S' : Algebra
      ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W))
      Γ(D.genericPointScheme, g ⁻¹ᵁ W) :=
    RingHom.toAlgebra
      (integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)).val
  letI instAlgB₀_S' : Algebra
      ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))
      Γ(D.genericPointScheme, g ⁻¹ᵁ W) :=
    RingHom.toAlgebra ((algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V)
      Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
      (integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)).val)
  letI instAlgA_B' : Algebra Γ(D, V)
      ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)) :=
    RingHom.toAlgebra ((((algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V)
        Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
      (integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)).val).comp
      (algebraMap Γ(D, V) ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)))).codRestrict
        (integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)) hFmemA)
  have h_alg_B₀S' : algebraMap ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))
      Γ(D.genericPointScheme, g ⁻¹ᵁ W) =
        ((algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V) Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
          (integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)).val) :=
    RingHom.algebraMap_toAlgebra _
  have h_alg_B₀B' : algebraMap ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))
      ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)) =
        (((algebraMap Γ(D.genericPointScheme, g ⁻¹ᵁ V) Γ(D.genericPointScheme, g ⁻¹ᵁ W)).comp
          (integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)).val).codRestrict
            (integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)) hFmem) :=
    RingHom.algebraMap_toAlgebra _
  letI towerAB₀B' : IsScalarTower Γ(D, V)
      ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))
      ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)) :=
    .of_algebraMap_eq fun _ => rfl
  letI towerB₀B'S' : IsScalarTower
      ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))
      ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W))
      Γ(D.genericPointScheme, g ⁻¹ᵁ W) :=
    .of_algebraMap_eq fun _ => rfl
  haveI := hVaff.isLocalization_basicOpen T
  haveI hlocS : IsLocalization.Away
      ((algebraMap Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)) T)
      Γ(D.genericPointScheme, g ⁻¹ᵁ W) := by
    rwa [h_alg_AS]
  haveI hloc : IsLocalization.Away
      (algebraMap Γ(D, V) ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)) T)
      ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)) :=
    @IsLocalization.Away.integralClosure
      (R := ↑Γ(D, V)) (S := ↑Γ(D.genericPointScheme, g ⁻¹ᵁ V))
      (Rf := ↑Γ(D, W)) (Sf := ↑Γ(D.genericPointScheme, g ⁻¹ᵁ W))
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance instAlgS_S' instAlgR_S' instAlgA_S' tower1 tower2 T
      (hVaff.isLocalization_basicOpen T) hlocS instAlgB₀_B' towerB₀B'S' towerAB₀B'
  have hφ : algebraMap Γ(D, W) ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)) =
      IsLocalization.Away.map Γ(D, W)
        ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W))
        (algebraMap Γ(D, V) ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))) T := by
    have h : (algebraMap Γ(D, W) ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W))).comp
          (algebraMap Γ(D, V) Γ(D, W)) =
        (IsLocalization.Away.map Γ(D, W)
          ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W))
          (algebraMap Γ(D, V) ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))) T).comp
          (algebraMap Γ(D, V) Γ(D, W)) := by
      apply RingHom.ext
      intro a
      have e := congrArg (fun f : Γ(D, V) ⟶ Γ(D.genericPointScheme, g ⁻¹ᵁ W) => f.hom) hnat
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at e
      apply Subtype.ext
      rw [RingHom.comp_apply, RingHom.comp_apply, SubalgebraClass.coe_algebraMap, h_alg_WS']
      have hmap : IsLocalization.Away.map Γ(D, W)
          ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W))
          (algebraMap Γ(D, V) ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))) T
          ((algebraMap Γ(D, V) Γ(D, W)) a) =
        algebraMap ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))
          ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W))
          (algebraMap Γ(D, V) ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)) a) :=
        IsLocalization.map_eq _ a
      rw [hmap]
      show (g.app W).hom ((D.presheaf.map (homOfLE hWV : W ⟶ V).op).hom a) =
        (D.genericPointScheme.presheaf.map
          (homOfLE (g.preimage_mono hWV) : g ⁻¹ᵁ W ⟶ g ⁻¹ᵁ V).op).hom ((g.app V).hom a)
      exact DFunLike.congr_fun e a
    exact IsLocalization.ringHom_ext (Submonoid.powers T) h
  have hInj : Function.Injective (IsLocalization.Away.map Γ(D, W)
      ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W))
      (algebraMap Γ(D, V) ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))) T) := by
    rw [IsLocalization.Away.map_injective_iff]
    intro a ha
    have h0 : (g.app V).hom a = 0 := by
      have h0 := congrArg Subtype.val ha
      rwa [SubalgebraClass.coe_algebraMap, h_alg_AS] at h0
    have hap : a ∈ (hVaff.primeIdealOf ⟨y₀.1, hy₀V⟩).asIdeal := (hker_g a).mp h0
    refine ⟨1, ?_⟩
    rw [pow_one, hTdef, mul_assoc, mul_comm T₂ a, ← mul_assoc, hT₁_kill a hap, zero_mul]
  have hSurj : Function.Surjective (IsLocalization.Away.map Γ(D, W)
      ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W))
      (algebraMap Γ(D, V) ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))) T) := by
    rw [IsLocalization.Away.map_surjective_iff]
    intro x
    have hc0 : x ∈ Submodule.span Γ(D, V) (Set.range genB) := by
      rw [hgenB]
      exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hc0
    obtain ⟨c, hc⟩ := hc0
    have hci : ∀ i : Fin n, algebraMap Γ(D, V)
        ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V))
        ((∏ j ∈ Finset.univ.erase i, t j) * a i) =
        algebraMap Γ(D, V) ↥(integralClosure Γ(D, V) Γ(D.genericPointScheme, g ⁻¹ᵁ V)) T₂ *
          genB i := by
      intro i
      apply Subtype.ext
      show (g.app V).hom ((∏ j ∈ Finset.univ.erase i, t j) * a i) =
        (g.app V).hom T₂ * (genB i : Γ(D.genericPointScheme, g ⁻¹ᵁ V))
      have hsplit : (∏ j ∈ Finset.univ.erase i, (g.app V).hom (t j)) * (g.app V).hom (t i) =
          ∏ j ∈ Finset.univ, (g.app V).hom (t j) :=
        Finset.prod_erase_mul Finset.univ (fun j => (g.app V).hom (t j))
          (Finset.mem_univ i)
      rw [map_mul, map_prod, hT₂def, map_prod, ← hsplit, mul_assoc, mul_comm
        ((g.app V).hom (t i)) (↑(genB i) : Γ(D.genericPointScheme, g ⁻¹ᵁ V)), ← ha i]
    refine ⟨T₁ * ∑ i, c i * ((∏ j ∈ Finset.univ.erase i, t j) * a i), 1, ?_⟩
    rw [pow_one, ← hc, hTdef, map_mul, map_sum, Finset.mul_sum, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hci i, Algebra.smul_def]
    ring
  have hBijective : Function.Bijective (algebraMap Γ(D, W)
      ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W))) :=
    ⟨by rw [hφ]; exact hInj, by rw [hφ]; exact hSurj⟩
  have hIsoApp : IsIso (g.fromNormalization.app W) := by
    rw [AlgebraicGeometry.Scheme.Hom.fromNormalization_app g hWaff]
    have hIsoO : IsIso (CommRingCat.ofHom (algebraMap Γ(D, W)
        ↥(integralClosure Γ(D, W) Γ(D.genericPointScheme, g ⁻¹ᵁ W)))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hBijective
    haveI := hIsoO
    infer_instance
  have hIsoRestrict : IsIso (g.fromNormalization ∣_ W) :=
    (AlgebraicGeometry.isIso_morphismRestrict_iff_isIso_app _ hWaff).mpr hIsoApp
  exact ⟨W, hy₀W, hIsoRestrict⟩

/-- The relative normalization of the generic-point coproduct of a reduced Noetherian scheme is
an isomorphism over some dense open whenever it is finite. -/
@[blueprint "HodgeAtoms.Stack.IntegralSubstack.genericNormalization_denseOpenIso"]
theorem genericNormalization_denseOpenIso (D : Scheme.{u}) [IsReduced D] [IsNoetherian D]
    [QuasiCompact D.fromGenericPointScheme] [QuasiSeparated D.fromGenericPointScheme]
    [IsFinite D.fromGenericPointScheme.fromNormalization] :
    ∃ (D₀ : Scheme.{u}) (ι : D₀ ⟶ D),
      IsOpenImmersion ι ∧ DenseRange ι ∧
      IsIso (Limits.pullback.fst (f := ι) (g := D.fromGenericPointScheme.fromNormalization)) := by
  classical
  set g := D.fromGenericPointScheme with hg_def
  set q := g.fromNormalization with hq_def
  choose W hyW hIsoW using fun y ↦ exists_isIso_fromNormalization_restrict D y
  set U₀ : D.Opens := ⨆ y : genericPoints D, W y with hU₀def
  haveI hIsoRest : IsIso (q ∣_ U₀) :=
    AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_iSup q
      (fun y : genericPoints D ↦ W y) hIsoW
  refine ⟨U₀.toScheme, U₀.ι, inferInstance, ?_, ?_⟩
  · show Dense (Set.range U₀.ι)
    rw [Scheme.Opens.range_ι, hU₀def]
    exact (dense_iff_closure_eq.mpr genericPoints.closure).mono fun η hη ↦
      Opens.mem_iSup.mpr ⟨⟨η, hη⟩, hyW ⟨η, hη⟩⟩
  · have hPB := isPullback_morphismRestrict q U₀
    rw [← hPB.isoPullback_inv_fst]
    infer_instance


end HodgeAtoms.Stack.IntegralSubstack
