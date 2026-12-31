module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The marked trivial torsor section and any section classifying a torsor
with a specified point agree up to isomorphism. -/
theorem markedNeutralTrivialization {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (e t : (schemeStack S).toSchPseudofunctor ⟶
      (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
    (N : QuotientStackObj G.X (Over.mk (𝟙 S)) (Over.mk (𝟙 S)))
    (s : Over.mk (𝟙 S) ⟶ N.E) (hs : s ≫ N.π = 𝟙 _)
    (he : Nonempty ((e.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅
      (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op S⟩ from
        SliceExtension.mk (𝟙 S) N)))
    (ht : ∃ i : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
        ⟨S, (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk (𝟙 S)),
      ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map i.hom = eqToHom h) :
    Nonempty (e ≅ t) := by
  obtain ⟨i, h, hi⟩ := ht
  obtain ⟨j, hj, hj'⟩ := trivialTorsorFunctor_iso_of_section G N s hs
  refine ⟨strongTrans_iso_of_schemeStack (Over.mk (𝟙 S)) e t (he.some ≪≫ Iso.symm ?_)⟩
  let F := quotientSlice G.X (Over.mk (𝟙 S))
  let y : (totalProj F).Fiber S := (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩
  let z : (totalProj F).Fiber S := SliceExtension.mk (𝟙 S) N
  refine sliceExtension_iso_of_total_iso (F := F) (yL := y) (yR := z) (i ≪≫ j) ?_
  change (totalProj F).map (i.hom ≫ j.hom) = _
  have hj'' : (totalProj F).map j.hom = eqToHom (congrArg Over.left hj) :=
    (congrArg (Over.forget S).map hj').trans (eqToHom_map (Over.forget S) hj)
  rw [Functor.map_comp, hj'']
  exact (congrArg (· ≫ _) hi).trans (eqToHom_trans _ _)

end HodgeAtoms.Stack
