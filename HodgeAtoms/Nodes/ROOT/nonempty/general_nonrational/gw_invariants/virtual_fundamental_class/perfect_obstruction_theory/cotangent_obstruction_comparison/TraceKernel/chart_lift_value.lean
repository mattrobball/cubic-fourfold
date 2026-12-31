module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.square_ring_map_section_pairs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp

public section
open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A lift sends a function to the chosen lifted function if their pullbacks
agree on the thickened chart along compatible section pairs. -/
theorem traceKernel_chart_lift_value {X Y X' U W : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hU : IsDeligneMumford U) (hW : IsDeligneMumford W)
    (f : StackInGroupoids.Hom X Y) (j : StackInGroupoids.Hom X X')
    (v : StackInGroupoids.Hom U X) (w : StackInGroupoids.Hom W X')
    (c : StackInGroupoids.Hom U W) (l : StackInGroupoids.Hom W Y)
    (γ : @Iso (U.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _ (v.vcomp j) (c.vcomp w))
    (δ : @Iso (U.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) _ (v.vcomp f) (c.vcomp l)) :
    let V := inducedEtaleRingedToposMorphism v hX hU
    let W' := inducedEtaleRingedToposMorphism w hX' hW
    let J := inducedEtaleRingedToposMorphism j hX' hX
    let F := inducedEtaleRingedToposMorphism f hY hX
    let K := inducedEtaleRingedToposMorphism c hW hU
    let L := inducedEtaleRingedToposMorphism l hY hW
    let a := RingedToposMorphism.squareBaseRingMap J K W' V
      (etaleRingedToposSquareIso hX hX' hU hW j w v c γ)
    let b := RingedToposMorphism.squareBaseRingMap F K L V
      (etaleRingedToposSquareIso hX hY hU hW f l v c δ)
    IsIso a.val → ∀ s, s ≫ a.val = b.val →
    ∀ (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (B : AlgebraicSpaceEtaleObject W.toSchPseudofunctor)
      (D : AlgebraicSpaceEtaleObject U.toSchPseudofunctor)
      (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (R : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (t : (sectionPairPresheaf v A hX hU).obj (op D))
      (t' : (sectionPairPresheaf c B hW hU).obj (op D))
      (p : (sectionPairPresheaf f Z hY hX).obj (op A))
      (p' : (sectionPairPresheaf l Z hY hW).obj (op B))
      (q : (sectionPairPresheaf j R hX' hX).obj (op A))
      (q' : (sectionPairPresheaf w R hX' hW).obj (op B)),
      (⟨(etaleCompositeSectionPair f v hY hX hU Z A D p t).1,
        (etaleCompositeSectionPair f v hY hX hU Z A D p t).2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) D.v δ⟩ :
          (sectionPairPresheaf (c.vcomp l) Z hY hU).obj (op D)) =
        etaleCompositeSectionPair l c hY hW hU Z B D p' t' →
      (⟨(etaleCompositeSectionPair j v hX' hX hU R A D q t).1,
        (etaleCompositeSectionPair j v hX' hX hU R A D q t).2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) D.v γ⟩ :
          (sectionPairPresheaf (c.vcomp w) R hX' hU).obj (op D)) =
        etaleCompositeSectionPair w c hX' hW hU R B D q' t' →
      ∀ (z : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op Z))
        (r : (structureSheafCommRing X'.toSchPseudofunctor).obj.obj (op R)),
      cotangentPulledBackRingSections L.geometric L.structureMap
        ((sectionPairsToEtaleInverseImage hY hW l Z).hom.app (op B) p') z =
      cotangentPulledBackRingSections W'.geometric W'.structureMap
        ((sectionPairsToEtaleInverseImage hX' hW w R).hom.app (op B) q') r →
      let x := (sectionPairsToEtaleInverseImage hX hU v A).hom.app (op D) t
      s.hom.app (op D) (cotangentPulledBackRingSections V.geometric (𝟙 _) x
        (cotangentPulledBackRingSections F.geometric (𝟙 _)
          ((sectionPairsToEtaleInverseImage hY hX f Z).hom.app (op A) p) z)) =
      cotangentPulledBackRingSections V.geometric (𝟙 _) x
        (cotangentPulledBackRingSections J.geometric (𝟙 _)
          ((sectionPairsToEtaleInverseImage hX' hX j R).hom.app (op A) q) r) := by
  intro V W' J F K L a b ha s hs A B D Z R t t' p p' q q' hp hq z r he x
  let m := cotangentPulledBackRingSections F.geometric (𝟙 _)
    ((sectionPairsToEtaleInverseImage hY hX f Z).hom.app (op A) p) z
  let n := cotangentPulledBackRingSections J.geometric (𝟙 _)
    ((sectionPairsToEtaleInverseImage hX' hX j R).hom.app (op A) q) r
  have inj : Function.Injective (a.val.hom.app (op D)) := by
    refine Function.LeftInverse.injective (g := (inv a.val).hom.app (op D)) ?_
    intro y
    exact congr($(IsIso.hom_inv_id a.val).hom.app (op D) y)
  apply inj
  have hb := squareBaseRingMap_sectionPairs hX hY hU hW f v c l δ Z A B D p t p' t' hp z
  have ha' := squareBaseRingMap_sectionPairs hX hX' hU hW j v c w γ R A B D q t q' t' hq r
  have h₁ := cotangentPulledBackRingSections_comp V.geometric (𝟙 _) (s ≫ a.val) A D x m
  have h₂ := cotangentPulledBackRingSections_comp V.geometric (𝟙 _) a.val A D x n
  rw [Category.id_comp] at h₁
  nth_rw 1 [hs] at h₁
  rw [Category.id_comp] at h₂
  exact h₁.symm.trans (hb.trans ((congrArg (cotangentPulledBackRingSections K.geometric (𝟙 _)
    ((sectionPairsToEtaleInverseImage hW hU c B).hom.app (op D) t')) he).trans
    (ha'.symm.trans h₂)))

end HodgeAtoms.Stack
