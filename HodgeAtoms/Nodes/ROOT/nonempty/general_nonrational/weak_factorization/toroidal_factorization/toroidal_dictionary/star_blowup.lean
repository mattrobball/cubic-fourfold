module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
public import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_dense_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_eq_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.realizes_of_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.star_square

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The reduced closure of the stratum of a smooth star center is an irreducible
smooth center in the boundary. Its ordinary blowup is toroidal and realizes the
specified star subdivision over the original variety. The case of a ray is included.
The realization supplies nonsingularity and the smooth reduced boundary components
of the original embedding. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup"]
theorem RealizesSubdivision.star_blowup
    {W V : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens}
    {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ Δ' : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W}
    (hf : RealizesSubdivision W V U hK Δ f) (hV : Smooth V.hom)
    (hΔ : ∀ c, (Δ.fan c).IsRegular)
    (c₀ : (ConeComplex.mk _ hK).Cell) (τ : (Δ.fan c₀).cones)
    (hne : τ.1 ≠ ⊥) (hpos : ∃ v ∈ τ.1, ∀ r, 0 < v r)
    (hstar : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ.1 τ.2 hne hpos) :
    let S := hf.stratum c₀ τ hpos
    let Z : TopologicalSpace.Closeds V.left := ⟨closure S, isClosed_closure⟩
    let I := Scheme.IdealSheafData.vanishingIdeal Z
    let Bl := Over.mk (I.blowUpπ ≫ V.hom)
    let b : Bl ⟶ V := Over.homMk I.blowUpπ
    let Uv := f.left ⁻¹ᵁ U
    Smooth (reducedClosedSubschemeι Z ≫ V.hom) ∧
      IrreducibleSpace (reducedClosedSubscheme Z) ∧
      Disjoint (Z : Set V.left) (Uv : Set V.left) ∧
      ∃ (hI : IsIntegral Bl.left) (hS : IsSeparated Bl.hom)
        (hL : LocallyOfFiniteType Bl.hom) (hQ : QuasiCompact Bl.hom),
        letI : IsIntegral Bl.left := hI
        letI : IsSeparated Bl.hom := hS
        letI : LocallyOfFiniteType Bl.hom := hL
        letI : QuasiCompact Bl.hom := hQ
        IsToroidalMorphism (b.left ⁻¹ᵁ Uv) Uv b ∧
        RealizesSubdivision W Bl U hK Δ' (b ≫ f) := by
  have := hK.finite_ray
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  intro S Z I Bl b Uv
  have hΔ' (c : (ConeComplex.mk _ hK).Cell) : (Δ'.fan c).IsRegular := hstar.isRegular c
  refine ⟨hf.smooth_closure_stratum hΔ c₀ τ hpos, hf.irreducibleSpace_closure_stratum hΔ c₀ τ hpos,
    hf.disjoint_closure_stratum c₀ τ hne hpos, ?_⟩
  obtain ⟨-, hI, hS, hL, hQ, hreal⟩ := hf.of_coordinate_squares Δ' hΔ' (b ≫ f)
    fun c O hO a ha hover hcoord ⟨q, hq⟩ =>
      hf.exists_isPullback_blowUp_star hΔ c₀ τ hne hpos hstar hO a hover hcoord hq
  refine ⟨hI, hS, hL, hQ, ?_, hreal⟩
  obtain ⟨g, ⟨hg, hgt, -⟩, -⟩ := realizationUnique U hK Δ' Δ (b ≫ f) f hreal hf hstar.isSubdivision
  have hgb : g = b := realizationUnique_eq_of_comp U hK Δ f hf (b ≫ f)
    (realizationUnique_dense_preimage U hK Δ' (b ≫ f) hreal) g b hg rfl
  exact hgb ▸ hgt

end HodgeAtoms
