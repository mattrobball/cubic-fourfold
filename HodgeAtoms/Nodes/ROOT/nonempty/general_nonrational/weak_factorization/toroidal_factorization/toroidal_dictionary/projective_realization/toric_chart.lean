module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.monomial_algebra
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.dense_torus_iff

/-!
# The toric morphism of a subdivision on an affine chart

On the chart of a cone the toric morphism to affine space is given by the homomorphism from the
polynomial ring which sends the coordinates to the monomials of the coordinate characters.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell) [Fintype (K.rays c)]

/-- The coordinate characters are nonnegative on every cone of a subdivision. -/
theorem exists_coordCharacter (σ : (Δ.fan c).cones) :
    ∃ g : K.rays c → dualSemigroup (Δ.fan c).lattice σ.1,
      ∀ r, (g r : (K.rays c → ℤ) →+ ℤ) = ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom :=
  ⟨fun r => ⟨_, coord_mem_dualSemigroup Δ c σ r⟩, fun _ => rfl⟩

private theorem appTop_ΓSpecIso_inv {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) :
    (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (.of R)).inv x) =
      (Scheme.ΓSpecIso (.of S)).inv (φ x) := by
  have h1 : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  exact congrArg (fun k => k.hom x) h1

private theorem appTop_specMap_comp {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {Z : Scheme.{0}} (f : Spec (.of R) ⟶ Z) (s : Γ(Z, ⊤)) (x : R)
    (h : f.appTop s = (Scheme.ΓSpecIso (.of R)).inv x) :
    (Spec.map (CommRingCat.ofHom φ) ≫ f).appTop s = (Scheme.ΓSpecIso (.of S)).inv (φ x) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h]
  exact appTop_ΓSpecIso_inv φ x

/-- On the chart of a cone `σ` the toric morphism of a subdivision is given by the homomorphism from
the polynomial ring to the coordinate ring of `σ` which sends the coordinate of a ray to the monomial
of its coordinate character. -/
theorem affineToricChartι_comp_toricMap (σ : (Δ.fan c).cones)
    {g : K.rays c → dualSemigroup (Δ.fan c).lattice σ.1}
    (hg : ∀ r, (g r : (K.rays c → ℤ) →+ ℤ) = ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom) :
    (Δ.fan c).affineToricChartι σ ≫ (Δ.toricMap c).left =
      Spec.map (CommRingCat.ofHom (monomialHom ℂ g :
        MvPolynomial (K.rays c) ℂ →+* affineCoordinateRing (Δ.fan c).lattice σ.1)) ≫
          (AffineSpace.SpecIso (K.rays c) (.of ℂ)).inv := by
  let b := Pi.basisFun ℤ (K.rays c)
  let hi := (Δ.fan c).lattice
  let φ := (Δ.isSubdivision_affineSpace c).toFanHom
  let O := Fan.affineSpace b hi
  let M := Fan.affineSpaceMaximalCone b hi
  have hmaps : Set.MapsTo φ.realMap (σ.1 : Set (K.rays c → ℝ)) (M.1 : Set (K.rays c → ℝ)) :=
    fun x hx => ((Fan.mem_ofCone_cones _ _).1 (φ.leastCone_mem σ.2)).le (φ.mapsTo_leastCone σ.2 hx)
  let ψ : affineCoordinateRing hi M.1 →+* affineCoordinateRing hi σ.1 :=
    (affineCoordinateRingMap hi hi φ.latticeMap φ.realMap φ.map_lattice hmaps).toRingHom
  have h1 : (Δ.fan c).affineToricChartι σ ≫ (Δ.toricMap c).left =
      Spec.map (CommRingCat.ofHom ψ) ≫
        (O.affineToricChartι M ≫ (Fan.affineSpaceAlgebraicIso b hi).hom) := by
    have h2 : (Δ.fan c).affineToricChartι σ ≫ φ.algebraicMap =
        Spec.map (CommRingCat.ofHom ψ) ≫ O.affineToricChartι M :=
      (φ.affineToricChartι_comp_algebraicMap_of_mapsTo σ M hmaps).trans
        (congrArg (· ≫ O.affineToricChartι M) (affineToricSchemeMap_def hi hi _ _ _ hmaps))
    rw [ConeComplex.Subdivision.toricMap_left]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (Fan.affineSpaceAlgebraicIso b hi).hom) h2).trans (Category.assoc _ _ _))
  refine AffineSpace.hom_ext ?_ fun r => ?_
  · have h2 : (Δ.toricMap c).left ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒) =
      (Δ.fan c).algebraicRealizationStructureMap := Over.w (Δ.toricMap c)
    have h3 : (Δ.fan c).affineToricChartι σ ≫ (Δ.fan c).algebraicRealizationStructureMap =
        Spec.map (CommRingCat.ofHom (monomialHom ℂ g :
          MvPolynomial (K.rays c) ℂ →+* affineCoordinateRing (Δ.fan c).lattice σ.1)) ≫
            Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
      rw [Fan.affineToricChartι_comp_algebraicRealizationStructureMap, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      refine congrArg (fun k => Spec.map (CommRingCat.ofHom k)) (RingHom.ext fun z => ?_)
      exact ((monomialHom ℂ g).commutes z).symm
    refine (Category.assoc _ _ _).trans ((congrArg ((Δ.fan c).affineToricChartι σ ≫ ·) h2).trans
      (h3.trans ?_))
    rw [Category.assoc, AffineSpace.SpecIso_inv_over]
  · have h2 := Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_appTop_coord b hi r
    have h3 : ((Δ.fan c).affineToricChartι σ ≫ (Δ.toricMap c).left).appTop
        (AffineSpace.coord 𝐒 r) = (Scheme.ΓSpecIso _).inv (ψ (MonoidAlgebra.single
          (Multiplicative.ofAdd ⟨(b.coord r).toAddMonoidHom,
            Fan.coord_mem_dualSemigroup_affineSpace b hi r M⟩) 1)) :=
      (congrArg (fun k : affineToricScheme (Δ.fan c).lattice σ.1 ⟶ 𝔸(K.rays c; 𝐒) =>
        k.appTop (AffineSpace.coord 𝐒 r)) h1).trans (appTop_specMap_comp ψ _ _ _ h2)
    refine h3.trans (Eq.trans ?_ (appTop_specMap_comp _ _ _ _
      (AffineSpace.SpecIso_inv_appTop_coord (n := K.rays c) (.of ℂ) r)).symm)
    refine congrArg (Scheme.ΓSpecIso _).inv ?_
    refine (affineCoordinateRingMap_single hi hi _ _ _ hmaps _ _).trans ?_
    refine Eq.trans ?_ (MvPolynomial.aeval_X _ r).symm
    refine congrArg (fun m => MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) ?_
    refine Subtype.ext ((coe_dualSemigroupMap hi hi _ _ _ hmaps _).trans
      ((AddMonoidHom.ext fun x => ?_).trans (hg r).symm))
    have h4 : φ.latticeMap x = x :=
      congrArg (fun k => k x) (Fan.IsSubdivision.toFanHom_latticeMap (Δ.isSubdivision_affineSpace c))
    exact congrArg (b.coord r) h4

end HodgeAtoms
