module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.IntegralPerfectComplex
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent

/-!
# Density of the inverse image of `U` under a realization

For `f` realizing a subdivision of the boundary complex of a nonsingular toroidal embedding
`U ⊆ W`, the inverse image `f⁻¹(U)` is dense in the source: `U` is dense in `W` (a toroidal
chart meets the dense torus), `f` is dominant (birational), and a nonempty open of an
irreducible scheme is dense.
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The inverse image of `U` under a realization morphism is dense in the source. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_dense_preimage"]
theorem realizationUnique_dense_preimage {W W' : Over 𝐒}
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [AlgebraicGeometry.IsIntegral W'.left] [IsSeparated W'.hom] [LocallyOfFiniteType W'.hom] [QuasiCompact W'.hom]
    (U : W.left.Opens)
    (hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular)
    (Δ : (ConeComplex.mk _ hK).Subdivision)
    (f : W' ⟶ W) (hf : RealizesSubdivision W W' U hK Δ f) :
    Dense ((f.left ⁻¹ᵁ U : W'.left.Opens) : Set W'.left) := by
  -- A toroidal chart at a closed point meets `U`, since the étale chart image is a nonempty
  -- open meeting the dense torus.
  haveI : IsLocallyNoetherian W.left :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian W.hom
  obtain ⟨x₀⟩ : Nonempty W.left := inferInstance
  obtain ⟨p, hp, -⟩ := Stacks.AlgebraicGeometry.exists_specializes_closedPoint W.left x₀
  obtain ⟨η⟩ := hf.nonsingular.1 p hp
  have heta_open : IsOpenMap η.chart.eta :=
    Stacks.AlgebraicGeometry.isOpenMap_of_etale _ η.chart.eta_etale
  have himg_open : IsOpen (Set.range η.chart.eta.base) := by
    rw [← Set.image_univ]
    exact heta_open Set.univ isOpen_univ
  have hne : (Set.range η.chart.eta.base).Nonempty :=
    ⟨η.chart.eta.base ⟨p, η.chart.p_mem_V⟩, ⟨⟨p, η.chart.p_mem_V⟩, rfl⟩⟩
  obtain ⟨y, hyeta, hyemb⟩ :=
    η.chart.X.embedding_dense.inter_open_nonempty _ himg_open hne
  obtain ⟨v, hv⟩ := hyeta
  obtain ⟨w, hw⟩ := hyemb
  have hU_ne : (U : Set W.left).Nonempty :=
    ⟨η.chart.V.ι.base v, (η.torus_preimage v).mpr ⟨w, hw.trans hv.symm⟩⟩
  -- The preimage is nonempty because `f` is an isomorphism over `U`.
  haveI : IsIso (f.left ∣_ U) := hf.isIso_restrict
  obtain ⟨u, hu⟩ := hU_ne
  set z : (f.left ⁻¹ᵁ U).toScheme := (inv (f.left ∣_ U)).base ⟨u, hu⟩ with hz_def
  have hpre_ne : ((f.left ⁻¹ᵁ U : W'.left.Opens) : Set W'.left).Nonempty :=
    ⟨z.val, z.2⟩
  exact Stacks.AlgebraicGeometry.dense_of_nonempty_of_isIntegral hpre_ne

end HodgeAtoms
