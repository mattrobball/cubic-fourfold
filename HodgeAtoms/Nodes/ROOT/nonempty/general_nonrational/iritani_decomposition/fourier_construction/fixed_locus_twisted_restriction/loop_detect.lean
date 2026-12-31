module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.detect_paste
public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor


/-- An étale source comparison over a smooth base comparison detects
degree minus one homology of the pulled-back relative cotangent. -/
theorem bigJFixed_loop_detect {Q T S R : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hT : IsDeligneMumford T)
    (hS : IsAlgebraicStack S) (hR : IsAlgebraicStack R)
    (t : St T ⟶ St Q) (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (p : St Q ⟶ St S) (s : St T ⟶ St R) (b : St R ⟶ St S)
    (hb : IsRepresentableWith (HoldsViaSome @Smooth) b) (e : t ≫ p ≅ s ≫ b)
    (P : RelativeDmCotangentPresentation p) (J : RelativeDmCotangentPresentation s) :
    Mono ((DerivedCategory.homologyFunctor _ (-1)).map
      (RelativeDmCotangentDescent hQ hT hS hR p s t b e P J).val) := by
  obtain ⟨U,v,hv,hs⟩ := hT.exists_etale_atlas
  let I : RelativeDmCotangentPresentation (t.vcomp p) :=
    RelativeDmCotangentPresentation.ofEtaleAtlas hS P.base v hv hs
  let e₀ := (ρ_ (t ≫ p)).symm
  let e₁ := (λ_ (t ≫ p)) ≪≫ e
  have he := relativeDmCotangent_etale_isIso hQ hT hS p t ht P I
  have hm := verticalRelativeCotangentMono hT hS hR b e₁ I J hb
  have hc := relativeDmCotangentDescent_comp_rightId hQ hT hS hS hR
    (e := e₀) (e' := e₁) (A := P) (B := I) (C := J)
  have heq := relativeDmCotangentDescent_val_transport (A := P) (A' := J) hQ hT hS hR
    (λ_ t) (ρ_ b) (bigJFixed_detect_paste t p s b e)
  rw [heq,← hc,Functor.map_comp]
  infer_instance

end HodgeAtoms.Stack
