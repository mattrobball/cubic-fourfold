module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum.api
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.orbit_closure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
public import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.FlatBaseChange
import Hironaka.Scheme.BlowUp.Glue.RestrictOpen
import Hironaka.Scheme.BlowUp.ProductCenter
import Hironaka.Resolution.Algebraic.Smooth.GeometricallyReduced
import Hironaka.Resolution.Algebraic.Hir64.OpenPieceTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.stratum_chart

/-!
# The center of a star blow-up in a coordinate chart
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Let `I` be an ideal sheaf on `V` whose restriction to the open `O` is the pullback of an ideal
sheaf `J` along a flat morphism `q : O ⟶ X`. Over `O` the blow-up of `I` is the pullback along `q` of
every blow-up of `J`. -/
theorem exists_isPullback_blowUp_restrict {V X X' : Scheme.{0}} (I : V.IdealSheafData) (O : V.Opens)
    (q : O.toScheme ⟶ X) [Flat q] {J : X.IdealSheafData} (hJ : J.comap q = I.comap O.ι)
    {π : X' ⟶ X} (hπ : IsBlowUp J π) :
    ∃ q' : (I.blowUpπ ⁻¹ᵁ O).toScheme ⟶ X', IsPullback (I.blowUpπ ∣_ O) q' q π := by
  have h1 : IsBlowUp (J.comap q) (Scheme.IdealSheafData.blowUpπ (I.comap O.ι)) := by
    rw [hJ]
    exact Scheme.IdealSheafData.blowUp.isBlowUp _
  obtain ⟨φ, hφ⟩ := hπ.exists_isPullback_of_flat q h1
  have hA := Scheme.IdealSheafData.blowUp.isPullback_restrictHom I O
  have hB := (isPullback_morphismRestrict I.blowUpπ O).flip
  let e := hA.isoIsPullback _ _ hB
  have he : e.hom ≫ (I.blowUpπ ∣_ O) = Scheme.IdealSheafData.blowUpπ (I.comap O.ι) :=
    hA.isoIsPullback_hom_snd _ _ hB
  exact ⟨e.inv ≫ φ, hφ.flip.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans he.symm)
    ((Category.comp_id _).trans (e.hom_inv_id_assoc φ).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)⟩

variable {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)

/-- Over an open set which meets no stratum containing `c₀` in its closure, the closure of the
stratum of a cone over `c₀` is empty. -/
theorem RealizesSubdivision.notMem_closure_stratum {c c₀ : (ConeComplex.mk _ hK).Cell}
    {τ : (Δ.fan c₀).cones}
    (hτ : ∃ v ∈ τ.1, ∀ r : (ConeComplex.mk _ hK).rays c₀, 0 < v r)
    (hle : ¬ (ConeComplex.mk _ hK).faceLE c₀ c) {O : W.left.Opens}
    (hO : ∀ z ∈ O, ∀ d : (ConeComplex.mk _ hK).Cell, z ∈ toroidalBoundaryComplex.carrier d →
      (ConeComplex.mk _ hK).faceLE d c)
    (x : (f.left ⁻¹ᵁ O).toScheme) : (f.left ⁻¹ᵁ O).ι x ∉ closure (hf.stratum c₀ τ hτ) := by
  intro hx
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hx _ (f.left ⁻¹ᵁ O).isOpen x.2
  exact hle (hO _ hyO c₀ ((hf.mem_stratum_iff c₀ τ hτ y).1 hy).1)

variable [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)]

/-- Over an open set with a coordinate map for a cell `c`, all of whose points lie in faces of `c`,
the closure of the stratum of a cone `τ` over a face `c₀` of `c` is the preimage of the closed set of
the extension `σ` of `τ` to `c`. -/
theorem RealizesSubdivision.mem_closure_stratum_iff (hΔ : ∀ c, (Δ.fan c).IsRegular)
    {c c₀ : (ConeComplex.mk _ hK).Cell} {τ : (Δ.fan c₀).cones}
    (hτ : ∃ v ∈ τ.1, ∀ r : (ConeComplex.mk _ hK).rays c₀, 0 < v r)
    (hle : (ConeComplex.mk _ hK).faceLE c₀ c)
    (hr : (ConeComplex.mk _ hK).rays c₀ ⊆ (ConeComplex.mk _ hK).rays c)
    {O : W.left.Opens} (hO : ∀ z ∈ O, ∀ d : (ConeComplex.mk _ hK).Cell,
      z ∈ toroidalBoundaryComplex.carrier d → (ConeComplex.mk _ hK).faceLE d c)
    (b : O.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒)) [Smooth b]
    (hb : b ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) = O.ι ≫ W.hom)
    (hcoord : ∀ (r : (ConeComplex.mk _ hK).rays c) (x : O.toScheme),
      b x ∈ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        O.ι x ∈ toroidalBoundaryComplex.component r.1)
    {q : (f.left ⁻¹ᵁ O).toScheme ⟶ (Δ.fan c).algebraicRealization}
    (hq : IsPullback (f.left ∣_ O) q b (Δ.toricMap c).left)
    {σ : (Δ.fan c).cones} (hσ : σ.1 = τ.1.map (ConeComplex.faceExtend hr))
    (x : (f.left ⁻¹ᵁ O).toScheme) :
    (f.left ⁻¹ᵁ O).ι x ∈ closure (hf.stratum c₀ τ hτ) ↔ q x ∈ coneClosedSet (Δ.fan c) σ := by
  have hqs : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hq inferInstance
  have h1 : (f.left ⁻¹ᵁ O).ι ⁻¹' (hf.stratum c₀ τ hτ) = q ⁻¹' (Set.range ((Δ.fan c).affineToricChartι σ) \
      ⋃ (ρ : (Δ.fan c).cones) (_ : ρ.1.IsFaceOf σ.1 ∧ ρ ≠ σ),
        Set.range ((Δ.fan c).affineToricChartι ρ)) :=
    Set.ext fun y => hf.mem_stratum_iff_of_coordinates hτ hle hr hO b hb hcoord hq hσ y
  have h2 := (f.left ⁻¹ᵁ O).ι.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    (f.left ⁻¹ᵁ O).ι.continuous (hf.stratum c₀ τ hτ)
  have h3 := q.isOpenMap.preimage_closure_eq_closure_preimage q.continuous
    (Set.range ((Δ.fan c).affineToricChartι σ) \
      ⋃ (ρ : (Δ.fan c).cones) (_ : ρ.1.IsFaceOf σ.1 ∧ ρ ≠ σ),
        Set.range ((Δ.fan c).affineToricChartι ρ))
  rw [closure_coneOrbit (Δ.fan c) (hΔ c) σ] at h3
  exact iff_of_eq (congrArg (x ∈ ·) (h2.trans ((congrArg closure h1).trans h3.symm)))

end HodgeAtoms
