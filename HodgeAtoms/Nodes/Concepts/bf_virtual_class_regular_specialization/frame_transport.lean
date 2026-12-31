module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_frame_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
theorem NormalSheafChartChange.framePointMap {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {C W : RelativeConeEmbeddingChart p}
    (q : NormalSheafChartChange p coneSchemeMapComp C W) :
    letI := W.isClosedImmersion
    letI := C.isClosedImmersion
    ∃ sq : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      ((λ_ p) ≪≫ (ρ_ p).symm) W C,
      (∀ w, sq.conormalSection w = Scheme.Modules.Hom.app (conormalSquareMap q.ambient.commutingSquare) ⊤
        (q.ambient.chartMap.pullbackSections W.i.conormal.obj ⊤ w)) ∧
      sq.pointMap = (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor C.U).map
          ((q.sourceCell.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩) ≫
          (Pseudofunctor.CoGrothendieck.map W.toSource).map
            (schemeStackHomT C.U (𝟙 C.U ≫ q.ambient.chartMap)) := by
  obtain ⟨sq, hh, hr, hc⟩ := q.frameSquare
  refine ⟨sq, ?_, ?_⟩
  · intro w
    rw [sq.conormalSection_def]
    cases sq
    dsimp only at hh hr
    subst_vars
    rfl
  · obtain ⟨β, hβ⟩ := sq.pointMap_as_pair
    rw [hβ]
    clear hβ
    cases sq
    dsimp only at hh hr hc
    subst_vars
    rw [(nonempty_isTerminal_schemeStack_id W.U).some.hom_ext β
      (schemeStackHomT C.U (𝟙 C.U ≫ q.ambient.chartMap))]
    dsimp
    simp
    exact (congrArg (· ≫ _) ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor C.U).map_id _)).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
theorem NormalSheafChartChange.frameOnRefinement {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {C W : RelativeConeEmbeddingChart p}
    (q : NormalSheafChartChange p coneSchemeMapComp C W)
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (P : GlobalTwoTermPresentation X hX K) (m : K ⟶ A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (b : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual)
    {n : ℕ} (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op W.point))
    (h : IsConormalFrame hX hS A P.differential (P.iso.hom ≫ m) N b W w s) :
    letI := W.isClosedImmersion
    letI := C.isClosedImmersion
    let g := 𝟙 X.toSchPseudofunctor
    let pt : C.point ⟶ W.point := (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor C.U).map
          ((q.sourceCell.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩) ≫
          (Pseudofunctor.CoGrothendieck.map W.toSource).map
            (schemeStackHomT C.U (𝟙 C.U ≫ q.ambient.chartMap))
    IsConormalFrame hX hS A ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX)).map P.differential)
      ((pullbackPresentationIso g hX hX P).hom ≫ (dmStackDerivedPullback g hX hX).map m ≫
        (RelativeDmCotangentDescent hX hX hS hS p p g (𝟙 S.toSchPseudofunctor)
          ((λ_ p) ≪≫ (ρ_ p).symm) A A).val)
      (stackFiniteLocallyFree_pullback g N) (dualTermIso hX hX g N P.neg P.neg_locallyFree b) C
      (fun k => Scheme.Modules.Hom.app (conormalSquareMap q.ambient.commutingSquare) ⊤
        (q.ambient.chartMap.pullbackSections W.i.conormal.obj ⊤ (w k)))
      (fun k => N.carrier.val.map pt.op (s k)) := by
  obtain ⟨sq, hw, hs⟩ := q.framePointMap
  have H := IsConormalFrame.map_morphism hX hX hS hS A A P m N b sq w s h
  simp only [hw] at H
  erw [hs] at H
  exact H

end HodgeAtoms.Stack
