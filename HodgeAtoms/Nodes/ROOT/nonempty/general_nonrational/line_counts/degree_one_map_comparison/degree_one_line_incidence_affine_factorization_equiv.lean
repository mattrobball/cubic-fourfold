module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.local_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Coordinate tests on affine points extend to every affine point over the base. -/
@[blueprint "degree_one_line_incidence_affine_factorization_equiv"]
theorem degreeOneLineIncidenceAffineFactorizationEquiv
    {R : Type} [CommRing R] {X : Scheme.{0}} {ι₁ ι₂ κ : Type} [Fintype ι₁] [Fintype ι₂]
    (structureMap : X ⟶ Spec (CommRingCat.of R))
    (fst : X ⟶ ProjectiveSpace ι₁ (Spec (CommRingCat.of R)))
    (snd : X ⟶ ProjectiveSpace ι₂ (Spec (CommRingCat.of R)))
    (hfst : fst ≫ ProjectiveSpace.toBase ι₁ (Spec (CommRingCat.of R)) = structureMap)
    (hsnd : snd ≫ ProjectiveSpace.toBase ι₂ (Spec (CommRingCat.of R)) = structureMap)
    (coeff : κ → MvPolynomial (ι₁ ⊕ ι₂) R)
    (I J : X.IdealSheafData)
    (hI : ∀ (A : Type) [CommRing A] [Algebra R A] (x : ι₁ → A) (y : ι₂ → A)
      (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
      (g : Spec (CommRingCat.of A) ⟶ X),
      g ≫ fst = projectiveCoordinatePoint (R := R) x hx →
      g ≫ snd = projectiveCoordinatePoint (R := R) y hy →
      ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
        ∀ k : κ, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0))
    (hJ : ∀ (A : Type) [CommRing A] [Algebra R A] (x : ι₁ → A) (y : ι₂ → A)
      (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
      (g : Spec (CommRingCat.of A) ⟶ X),
      g ≫ fst = projectiveCoordinatePoint (R := R) x hx →
      g ≫ snd = projectiveCoordinatePoint (R := R) y hy →
      ((∃ h : Spec (CommRingCat.of A) ⟶ J.subscheme, h ≫ J.subschemeι = g) ↔
        ∀ k : κ, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) :
    ∀ (A : Type) [CommRing A] [Algebra R A] (g : Spec (CommRingCat.of A) ⟶ X),
      g ≫ structureMap = Spec.map (CommRingCat.ofHom (algebraMap R A)) →
      ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
        ∃ h : Spec (CommRingCat.of A) ⟶ J.subscheme, h ≫ J.subschemeι = g) := by
  -- Factorization through a closed subscheme is the kernel inequality.
  have hfact : ∀ {T : Scheme.{0}} (K : X.IdealSheafData) (f : T ⟶ X),
      (∃ h : T ⟶ K.subscheme, h ≫ K.subschemeι = f) ↔ K ≤ f.ker := by
    intro T K f
    constructor
    · rintro ⟨h, hh⟩
      calc K = K.subschemeι.ker := K.ker_subschemeι.symm
        _ ≤ (h ≫ K.subschemeι).ker := Scheme.Hom.le_ker_comp h K.subschemeι
        _ = f.ker := by rw [hh]
    · intro hK
      refine ⟨IsClosedImmersion.lift K.subschemeι f ?_, IsClosedImmersion.lift_fac _ _ _⟩
      rwa [K.ker_subschemeι]
  -- Over a local ring, a projective point has homogeneous coordinates: some member of the
  -- local-coordinate cover is a unit, and inverting a unit does not change the ring.
  have hcoords : ∀ {S : Type} [CommRing S] [Algebra R S] [IsLocalRing S]
      {ι : Type} [Fintype ι]
      (p : Spec (CommRingCat.of S) ⟶ ProjectiveSpace ι (Spec (CommRingCat.of R)))
      (hp : p ≫ ProjectiveSpace.toBase ι (Spec (CommRingCat.of R)) =
        Spec.map (CommRingCat.ofHom (algebraMap R S))),
      ∃ (x : ι → S) (hx : Ideal.span (Set.range x) = ⊤),
        p = projectiveCoordinatePoint (R := R) x hx := by
    intro S _ _ _ ι _ p hp
    obtain ⟨s, hs, hs'⟩ := projective_local_coordinates p hp
    obtain ⟨r, hrs, hrunit⟩ : ∃ r ∈ s, IsUnit r := by
      by_contra hcon
      push Not at hcon
      have hle : Ideal.span s ≤ IsLocalRing.maximalIdeal S := by
        rw [Ideal.span_le]
        intro a ha
        exact (IsLocalRing.mem_maximalIdeal a).mpr (hcon a ha)
      rw [hs] at hle
      have h1 : (1 : S) ∈ IsLocalRing.maximalIdeal S := hle trivial
      exact (IsLocalRing.mem_maximalIdeal 1).mp h1 isUnit_one
    obtain ⟨xB, hxB, hxBeq⟩ := hs' ⟨r, hrs⟩
    have : IsLocalization.Away r S :=
      IsLocalization.away_of_isUnit_of_bijective S hrunit (by
        rw [Algebra.algebraMap_self]
        exact Function.bijective_id)
    let e := IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) S
    let f : Localization.Away r →ₐ[R] S := e.toAlgHom.restrictScalars R
    have hxS : Ideal.span (Set.range (fun i => f (xB i))) = ⊤ := by
      have hrange : Set.range (fun i => f (xB i)) = f.toRingHom '' Set.range xB :=
        Set.range_comp f.toRingHom xB
      rw [hrange, ← Ideal.map_span, hxB, Ideal.map_top]
    refine ⟨fun i => f (xB i), hxS, ?_⟩
    have hcomp : Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))) ≫ p) = p := by
      rw [← Category.assoc, ← Spec.map_comp]
      have hhom : CommRingCat.ofHom (algebraMap S (Localization.Away r)) ≫
          CommRingCat.ofHom f.toRingHom = 𝟙 _ := by
        apply CommRingCat.hom_ext
        ext a
        simp [f, e.commutes a]
      rw [hhom]
      simp
    calc p = Spec.map (CommRingCat.ofHom f.toRingHom) ≫
          (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))) ≫ p) := hcomp.symm
      _ = Spec.map (CommRingCat.ofHom f.toRingHom) ≫
          projectiveCoordinatePoint (R := R) xB hxB := by rw [hxBeq]
      _ = projectiveCoordinatePoint (R := R) (fun i => f (xB i)) hxS :=
        projectiveCoordinatePoint_map f xB hxB hxS
  -- Hence the two factorization tests agree on every local-ring point of `X` over the base.
  have hlocal : ∀ {S : Type} [CommRing S] [Algebra R S] [IsLocalRing S]
      (ψ : Spec (CommRingCat.of S) ⟶ X),
      ψ ≫ structureMap = Spec.map (CommRingCat.ofHom (algebraMap R S)) →
      ((∃ h : Spec (CommRingCat.of S) ⟶ I.subscheme, h ≫ I.subschemeι = ψ) ↔
        ∃ h : Spec (CommRingCat.of S) ⟶ J.subscheme, h ≫ J.subschemeι = ψ) := by
    intro S _ _ _ ψ hψ
    obtain ⟨x, hx, hxeq⟩ := hcoords (ψ ≫ fst) (by rw [Category.assoc, hfst, hψ])
    obtain ⟨y, hy, hyeq⟩ := hcoords (ψ ≫ snd) (by rw [Category.assoc, hsnd, hψ])
    exact (hI S x y hx hy ψ hxeq hyeq).trans (hJ S x y hx hy ψ hxeq hyeq).symm
  intro A _ _ g hg
  -- Descend a vanishing `comap` from local-ring points of `Spec A`.
  have hdesc : ∀ {K L : X.IdealSheafData},
      (∀ {S : Type} [CommRing S] [Algebra R S] [IsLocalRing S]
        (ψ : Spec (CommRingCat.of S) ⟶ X),
        ψ ≫ structureMap = Spec.map (CommRingCat.ofHom (algebraMap R S)) →
        ((∃ h : Spec (CommRingCat.of S) ⟶ K.subscheme, h ≫ K.subschemeι = ψ) ↔
          ∃ h : Spec (CommRingCat.of S) ⟶ L.subscheme, h ≫ L.subschemeι = ψ)) →
      K.comap g = ⊥ → L.comap g = ⊥ := by
    intro K L hKL hKg
    apply le_bot_iff.mp
    apply Scheme.IdealSheafData.le_of_comap_Spec_isLocalRing
    intro S _ _ φ
    rw [Scheme.IdealSheafData.comap_bot, le_bot_iff,
      ← Scheme.IdealSheafData.comap_comp]
    obtain ⟨φr, hφr⟩ := Spec.map_surjective φ
    let : Algebra R S := (φr.hom.comp (algebraMap R A)).toAlgebra
    have halg : algebraMap R S = φr.hom.comp (algebraMap R A) :=
      RingHom.algebraMap_toAlgebra _
    have hψ : (φ ≫ g) ≫ structureMap =
        Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
      calc (φ ≫ g) ≫ structureMap = φ ≫ (g ≫ structureMap) := Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
          rw [hg, ← hφr, halg, ← Spec.map_comp]
          congr 1
    have hKψ : K.comap (φ ≫ g) = ⊥ := by
      rw [Scheme.IdealSheafData.comap_comp, hKg, Scheme.IdealSheafData.comap_bot]
    exact (Scheme.IdealSheafData.le_ker_iff_comap_eq_bot L (φ ≫ g)).mp
      ((hfact L (φ ≫ g)).mp ((hKL (φ ≫ g) hψ).mp
        ((hfact K (φ ≫ g)).mpr
          ((Scheme.IdealSheafData.le_ker_iff_comap_eq_bot K (φ ≫ g)).mpr hKψ))))
  rw [hfact I g, hfact J g,
    Scheme.IdealSheafData.le_ker_iff_comap_eq_bot I g,
    Scheme.IdealSheafData.le_ker_iff_comap_eq_bot J g]
  constructor
  · intro hIg
    exact hdesc (fun ψ hψ => hlocal ψ hψ) hIg
  · intro hJg
    exact hdesc (fun ψ hψ => (hlocal ψ hψ).symm) hJg

end HodgeAtoms
