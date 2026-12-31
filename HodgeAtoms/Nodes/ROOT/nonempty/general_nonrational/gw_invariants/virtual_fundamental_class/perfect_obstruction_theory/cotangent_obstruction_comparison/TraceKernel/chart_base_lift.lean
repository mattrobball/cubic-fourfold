module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.cell_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.base_of_cell

public section
open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry CategoryTheory.Sheaf
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The ring section induced by a geometric lift on an étale chart is over the base. -/
theorem traceKernel_chart_base_lift
    {S : Scheme.{u}} {X Y X' : StackInGroupoids.{u}}
    (hB : IsDeligneMumford (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X')
    (p : StackInGroupoids.Hom Y (schemeStack S)) (F : StackInGroupoids.Hom X Y)
    (j : StackInGroupoids.Hom X X') (h : StackInGroupoids.Hom X' (schemeStack S))
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (c : U.V ⟶ W.V) (l : StackInGroupoids.Hom (ofAlgSpace W.V) Y)
    (E : @Iso (X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) _
      (F.vcomp p) (j.vcomp h))
    (γ : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _
      (U.v.vcomp j) ((algebraicSpaceStackMap c).vcomp W.v))
    (τ : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) _
      (U.v.vcomp F) ((algebraicSpaceStackMap c).vcomp l))
    (θ : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) _
      (l.vcomp p) (W.v.vcomp h)) :
    let hU := algebraicSpace_isDeligneMumford U.V
    let hW := algebraicSpace_isDeligneMumford W.V
    let V := inducedEtaleRingedToposMorphism U.v hX hU
    let V' := inducedEtaleRingedToposMorphism W.v hX' hW
    let J := inducedEtaleRingedToposMorphism j hX' hX
    let G := inducedEtaleRingedToposMorphism F hY hX
    let P := inducedEtaleRingedToposMorphism p hB hY
    let Q := inducedEtaleRingedToposMorphism h hB hX'
    let K := inducedEtaleRingedToposMorphism (algebraicSpaceStackMap c) hW hU
    let L := inducedEtaleRingedToposMorphism l hY hW
    let e := etaleRingedToposSquareIso hY hB hX hX' p h F j E
    let σ := etaleRingedToposSquareIso hX hX' hU hW j W.v U.v (algebraicSpaceStackMap c) γ
    let δ := etaleRingedToposSquareIso hX hY hU hW F l U.v (algebraicSpaceStackMap c) τ
    let a := RingedToposMorphism.squareBaseRingMap J K V' V σ
    let b := RingedToposMorphism.squareBaseRingMap G K L V δ
    let H := ringedInverseImage V.geometric
    IsIso a.val ∧ ∃ s, s ≫ a.val = b.val ∧ s ≫ H.map J.structureMap = H.map G.structureMap ∧
      H.map ((ringedInverseImage G.geometric).map P.structureMap) ≫ s =
        H.map (RingedToposMorphism.squareBaseRingMap P J Q G e).val := by
  intro hU hW V V' J G P Q K L e σ δ a b H
  obtain ⟨ha, s, hs, hr⟩ := chartLift_ringSection hX hX' hY j F U W c l γ τ
  refine ⟨ha, s, hs, hr, ?_⟩
  have : IsIso a.val := ha
  apply (cancel_mono a.val).mp
  rw [Category.assoc, show s ≫ a.val = b.val from hs]
  exact traceKernel_base_of_cell P G J Q V V' K L e σ δ
    (etaleRingedToposSquareIso hY hB hW hX' p h l W.v θ)
    (traceKernel_cell_cube hB hU hX hY hX' hW p F j h U.v W.v
      (algebraicSpaceStackMap c) l E γ τ θ _)

end HodgeAtoms.Stack
