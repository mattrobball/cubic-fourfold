module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- A map to a module in degree zero transports across a comparison which
is an isomorphism on top homology, including an identity pullback. -/
theorem affineObstruction_initial_difference
    {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]
    {L X Y K : DerivedCategory M} {F : DerivedCategory M ⥤ DerivedCategory M}
    (η : F ≅ 𝟭 _) (j : X ≅ L) (a : X ≅ F.obj Y) (y : Y ⟶ K)
    (hL : L.IsLE 0) (hK : K.IsLE 0) (hy : IsIso ((DerivedCategory.homologyFunctor M 0).map y))
    {J : M} (δ : L ⟶ (DerivedCategory.singleFunctor M 0).obj J) :
    ∃ b : F.obj K ⟶ (DerivedCategory.singleFunctor M 0).obj J,
      j.hom ≫ δ = a.hom ≫ F.map y ≫ b := by
  let H := DerivedCategory.homologyFunctor M 0
  let u : L ⟶ K := j.inv ≫ a.hom ≫ η.hom.app Y ≫ y
  haveI : IsIso (H.map u) := by
    dsimp only [u]
    rw [H.map_comp, H.map_comp, H.map_comp]
    change IsIso (H.map y) at hy
    infer_instance
  let k := (homologyToSingleAddEquiv K 0 hK J).symm
    (inv (H.map u) ≫ homologyToSingleAddEquiv L 0 hL J δ)
  have hk : u ≫ k = δ := by
    apply (homologyToSingleAddEquiv L 0 hL J).injective
    rw [homologyToSingleAddEquiv_comp hK hL, show homologyToSingleAddEquiv K 0 hK J k =
      inv (H.map u) ≫ homologyToSingleAddEquiv L 0 hL J δ from AddEquiv.apply_symm_apply _ _]
    exact IsIso.hom_inv_id_assoc (H.map u) _
  refine ⟨η.hom.app K ≫ k, ?_⟩
  rw [← hk, reassoc_of% η.hom.naturality y]
  simp only [u, Category.assoc, Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
