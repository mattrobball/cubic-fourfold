module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_base_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.slice_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_lift_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

public section
open Opposite CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry CategoryTheory.Sheaf
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A geometric chart lift over the base gives a ring lift on the slice.
On every subchart it carries a pulled function to a lifted function
if they agree after restriction to the lifted subchart. -/
theorem traceKernel_chart_slice_lift
    {S : Scheme.{u}} {X : StackInGroupoids.{u}} {Y₀ X₁ : Spaces.AlgSpace.{u}}
    (hB : IsDeligneMumford (schemeStack S))
    (hX : IsDeligneMumford X)
    (p : StackInGroupoids.Hom (ofAlgSpace Y₀) (schemeStack S)) (F : StackInGroupoids.Hom X (ofAlgSpace Y₀))
    (j : StackInGroupoids.Hom X (ofAlgSpace X₁)) (h : StackInGroupoids.Hom (ofAlgSpace X₁) (schemeStack S))
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
    (c : U.V ⟶ W.V) (l : StackInGroupoids.Hom (ofAlgSpace W.V) (ofAlgSpace Y₀))
    (E : @Iso (X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) _
      (F.vcomp p) (j.vcomp h))
    (γ : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ (ofAlgSpace X₁).toSchPseudofunctor) _
      (U.v.vcomp j) ((algebraicSpaceStackMap c).vcomp W.v))
    (τ : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ (ofAlgSpace Y₀).toSchPseudofunctor) _
      (U.v.vcomp F) ((algebraicSpaceStackMap c).vcomp l))
    (θ : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) _
      (l.vcomp p) (W.v.vcomp h)) :
    let hY := algebraicSpace_isDeligneMumford Y₀
    let hX' := algebraicSpace_isDeligneMumford X₁
    let hU := algebraicSpace_isDeligneMumford U.V
    let hW := algebraicSpace_isDeligneMumford W.V
    let V' := inducedEtaleRingedToposMorphism W.v hX' hW
    let J := inducedEtaleRingedToposMorphism j hX' hX
    let G := inducedEtaleRingedToposMorphism F hY hX
    let P := inducedEtaleRingedToposMorphism p hB hY
    let Q := inducedEtaleRingedToposMorphism h hB hX'
    let L := inducedEtaleRingedToposMorphism l hY hW
    let e := etaleRingedToposSquareIso hY hB hX hX' p h F j E
    let D := (etaleTopology X.toSchPseudofunctor).overPullback CommRingCat.{u+1} U
    ∃ t, t ≫ D.map J.structureMap = D.map G.structureMap ∧
      D.map ((ringedInverseImage G.geometric).map P.structureMap) ≫ t =
        D.map (RingedToposMorphism.squareBaseRingMap P J Q G e).val ∧
    ∀ (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (m : A ⟶ U)
      (B : AlgebraicSpaceEtaleObject (ofAlgSpace W.V).toSchPseudofunctor)
      (Z : AlgebraicSpaceEtaleObject (ofAlgSpace Y₀).toSchPseudofunctor)
      (R : AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (u : (sectionPairPresheaf (algebraicSpaceStackMap c) B hW hU).obj
        (op ((sliceForgetFunctor hX U).obj (Over.mk m))))
      (p₀ : (sectionPairPresheaf F Z hY hX).obj (op A))
      (p' : (sectionPairPresheaf l Z hY hW).obj (op B))
      (q : (sectionPairPresheaf j R hX' hX).obj (op A))
      (q' : (sectionPairPresheaf W.v R hX' hW).obj (op B)),
      p₀.1 = u.1 ≫ p'.1 → q.1 = u.1 ≫ q'.1 →
      ∀ (z : (structureSheafCommRing (ofAlgSpace Y₀).toSchPseudofunctor).obj.obj (op Z))
        (r : (structureSheafCommRing (ofAlgSpace X₁).toSchPseudofunctor).obj.obj (op R)),
      cotangentPulledBackRingSections L.geometric L.structureMap
        ((sectionPairsToEtaleInverseImage hY hW l Z).hom.app (op B) p') z =
      cotangentPulledBackRingSections V'.geometric V'.structureMap
        ((sectionPairsToEtaleInverseImage hX' hW W.v R).hom.app (op B) q') r →
      t.hom.app (op (Over.mk m))
        (cotangentPulledBackRingSections G.geometric (𝟙 _)
          ((sectionPairsToEtaleInverseImage hY hX F Z).hom.app (op A) p₀) z) =
        cotangentPulledBackRingSections J.geometric (𝟙 _)
          ((sectionPairsToEtaleInverseImage hX' hX j R).hom.app (op A) q) r := by
  intro hY hX' hU hW V' J G P Q L e D
  obtain ⟨ha,s,hs,hr,hb⟩ := traceKernel_chart_base_lift hB hX hY hX' p F j h U W c l E γ τ θ
  obtain ⟨t,ht,hb',he⟩ := traceKernel_slice_values hX U
    ((ringedInverseImage G.geometric).map P.structureMap)
    (RingedToposMorphism.squareBaseRingMap P J Q G e).val G.structureMap J.structureMap s hr
  refine ⟨t,ht,hb'.mpr hb,?_⟩
  intro A m B Z R u p₀ p' q q' hp hq z r hz
  obtain ⟨v,hv,hval⟩ := he A m
  refine hval _ _ (traceKernel_chart_lift_value hX hY hX' hU hW F j U.v W.v
    (algebraicSpaceStackMap c) l γ τ ha s hs A B _ Z R v u p₀ p' q q' ?_ ?_ z r hz)
  · apply spSectionPair_ext (A := U.V) (B := Y₀)
    dsimp only
    rw [etaleCompositeSectionPair_fst, etaleCompositeSectionPair_fst, hv]
    exact (Category.id_comp p₀.1).trans hp
  · apply spSectionPair_ext (A := U.V) (B := X₁)
    dsimp only
    rw [etaleCompositeSectionPair_fst, etaleCompositeSectionPair_fst, hv]
    exact (Category.id_comp q.1).trans hq

end HodgeAtoms.Stack
