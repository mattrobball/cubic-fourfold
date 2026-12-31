module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_functor

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The lift identifications assemble into an isomorphism natural in the étale object. -/
theorem relativeCechLiftIdentification_natIso
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X) :
    Nonempty (relativeCechEtalePullbackFunctor hS f hf a hX ≅
      yoneda ⋙ presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
        (relativeCotangentAugmentation hS f hf a hX).geometric.L) := by
  let ε := (relativeCotangentAugmentation hS f hf a hX).geometric
  let A := presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))
  let F := relativeCechEtalePullbackFunctor hS f hf a hX
  let e : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      ε.L.obj (A.obj (yoneda.obj V)) ≅ F.obj V :=
    fun V => (fullyFaithfulSheafToPresheaf _ (Type (u + 1))).preimageIso
      (relativeCechLiftIdentification hS f hf a hX V)
  refine ⟨NatIso.ofComponents (fun V => (e V).symm) ?_⟩
  intro V W k
  have h : (e V).inv ≫ ε.L.map (A.map (yoneda.map k)) ≫ (e W).hom = F.map k := by
    apply Sheaf.hom_ext
    ext U p
    exact (relativeCechLiftIdentification_spec hS f hf a hX).1 k U.unop p
  exact (Iso.comp_inv_eq (e W)).mpr
    ((Category.assoc (e V).inv (ε.L.map (A.map (yoneda.map k))) (e W).hom).trans h).symm

end HodgeAtoms.Stack
