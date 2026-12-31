module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite

public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_cotangent_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_trace_duality_comparison

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- Given a monoidal identification of the successive pullbacks with the
pullback along the third map, the trace pairing for a tangent coefficient
and the unit on that coefficient give the isomorphism of universal
obstruction arrows for its dual. -/
theorem universalCotangentMorphismComposite_of_traceDuality
    {P Q M : StackInGroupoids.{u}} (p : StackInGroupoids.Hom P M)
    (q : StackInGroupoids.Hom Q M) (ρ : StackInGroupoids.Hom P Q)
    (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q) (hM : IsDeligneMumford M)
    (A H W X : D[Q]) (A' K W' : D[P]) (B : D[M])
    (d : A ⟶ W) (d' : A' ⟶ W')
    (c : (dmStackDerivedPullback q hM hQ).obj B ⟶ W)
    (c' : (dmStackDerivedPullback p hM hP).obj B ⟶ W')
    [IsIso c] [IsIso c']
    (t : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hM hQ)).obj H ⟶ 𝟙_ D[M])
    (s : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hP)).obj K ⟶ 𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[Q])
      (inducedEtaleRingedToposMorphism q hM hQ)).1 H B)]
    [hγ' : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[P])
      (inducedEtaleRingedToposMorphism p hM hP)).1 K B)] :
    let F := dmStackDerivedPullback ρ hQ hP
    let Lq := dmStackDerivedPullback q hM hQ
    let Lp := dmStackDerivedPullback p hM hP
    let Rq := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hM hQ)
    let Rp := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hP)
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism ρ hQ hP)
    let adj : F ⊣ R := (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism ρ hQ hP)).derivedAdj
    let aq : Lq ⊣ Rq := (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism q hM hQ)).derivedAdj
    let ap : Lp ⊣ Rp := (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism p hM hP)).derivedAdj
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI := derivedSheafMonoidalClosedData (Ret[Q])
    letI := derivedSheafMonoidalClosedData (Ret[P])
    letI : F.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism ρ hQ hP)
    letI : Lq.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism q hM hQ)
    letI : Lp.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism p hM hP)
    ∀ (m : Lq ⋙ F ≅ Lp), m.hom.IsMonoidal →
    let r := Adjunction.rightAdjointUniq ((aq.comp adj).ofNatIsoLeft m) ap
    ∀ (i : A' ≅ F.obj A) (l : F.obj W ⟶ W'),
      i.hom ≫ F.map d ≫ l = d' → F.map c ≫ l = m.hom.app B ≫ c' →
      ∀ (b : H ⟶ R.obj K), Rq.map b ≫ r.hom.app K ≫ s = t →
      IsIso (Rq.map (adj.unit.app X)) → IsIso ((F.ihomComparison X).app (𝟙_ D[Q])) →
      IsIso (traceDualityMorphism aq (traceEvalPair X H) t) →
      IsIso (traceDualityMorphism ap (traceEvalPair (F.obj X) K) s) →
      (A ≅ (ihom X).obj (𝟙_ D[Q])) →
      ∃ j : Rq.obj (A ⊗ H) ≅ Rp.obj (A' ⊗ K),
        j.hom ≫ universalCotangentMorphismComposite p hP hM A' K W' B d' c' s =
          universalCotangentMorphismComposite q hQ hM A H W B d c t := by
  intro F Lq Lp Rq Rp R adj aq ap
  let := derivedSheafMonoidalClosedData (Ret[M])
  let := derivedSheafMonoidalClosedData (Ret[Q])
  let := derivedSheafMonoidalClosedData (Ret[P])
  let : F.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism ρ hQ hP)
  let : Lq.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism q hM hQ)
  let : Lp.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism p hM hP)
  intro m hm r i l hd hc b ht hu hx hq hp u
  let π := fun (Z : D[Q]) => adj.homEquiv (R.obj K ⊗ Z) (K ⊗ F.obj Z)
    (Functor.OplaxMonoidal.δ F (R.obj K) Z ≫ (adj.counit.app K ⊗ₘ 𝟙 (F.obj Z)))
  let δ := fun (Z : D[Q]) => Rq.map (b ▷ Z) ≫ Rq.map (π Z) ≫ r.hom.app (K ⊗ F.obj Z)
  obtain ⟨hn, hg, hi⟩ := contractionTensorComparison aq adj ap m b B X t s hu hq hp ht
  have hδ : IsIso (δ A) := by
    have hi' : IsIso (δ ((ihom X).obj (𝟙_ D[Q]))) := hi
    have he : Rq.map (H ◁ u.hom) ≫ δ ((ihom X).obj (𝟙_ D[Q])) =
        δ A ≫ Rp.map (K ◁ F.map u.hom) := hn u.hom
    have hh : IsIso (δ A ≫ Rp.map (K ◁ F.map u.hom)) := by
      rw [← he]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (Rp.map (K ◁ F.map u.hom))
  refine universalCotangentMorphismComposite_contraction p q ρ hP hQ hM A H W A' K W' B
    d d' c c' t s i l (m.hom.app B) hd hc (Rq.map b ≫ r.hom.app K)
    ((Category.assoc _ _ _).trans ht) δ hn ?_ hδ
  rw [(canonicalProjectionMorphism (Ret[M]) (Ret[Q])
      (inducedEtaleRingedToposMorphism q hM hQ)).2.1,
    (canonicalProjectionMorphism (Ret[M]) (Ret[P])
      (inducedEtaleRingedToposMorphism p hM hP)).2.1]
  exact hg

end HodgeAtoms.Stack
