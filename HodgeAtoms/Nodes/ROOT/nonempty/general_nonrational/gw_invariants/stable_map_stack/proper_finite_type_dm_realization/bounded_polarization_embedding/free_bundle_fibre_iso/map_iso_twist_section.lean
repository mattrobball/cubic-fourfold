module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.affine_o1_section

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The composite of the pullback congruence along `t.inv = Proj.map f` with the
pullback-twisting isomorphism sends the pullback of the twisting section of `x` along
`t.inv` to the twisting section of `y` when `f x = y`. -/
theorem pullbackMapIsoTwistSection {A B σ τ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜))
    (t : Proj 𝒜 ≅ Proj ℬ) (ht : t.inv = Proj.map f hf)
    {ι : Type*} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤)
    {x : 𝒜 1} {y : ℬ 1} (hxy : f x.val = y.val) :
    (((Scheme.Modules.pullbackCongr ht).app _ ≪≫
      Proj.pullbackTwistingSheafIso f hf a ha hcover 1).hom).app ⊤
        (t.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf 𝒜 rfl ⊤ x)) =
      Proj.toTwistingSheaf ℬ rfl ⊤ y := by
  have h1 := Scheme.Hom.pullbackSectionsLE_congr t.inv (Proj.twistingSheaf 𝒜 1) ⊤ ⊤
    (by simp) ht (Proj.toTwistingSheaf 𝒜 rfl ⊤ x)
  exact (congrArg (fun z ↦ (Proj.pullbackTwistingSheafIso f hf a ha hcover 1).hom.app ⊤ z)
    h1).trans
    ((pullbackTwistingSheafIso_hom_app_toTwistingSheaf_top f hf a ha hcover x).trans
      (congrArg (Proj.toTwistingSheaf ℬ rfl ⊤) (Subtype.ext hxy)))

end HodgeAtoms
