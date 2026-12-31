module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "as₀" => Bicategory.associator (B := SchPseudofunctor.{0})
local notation "wl" => Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
local notation "wr" => Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})

set_option backward.isDefEq.respectTransparency false in
/-- A map to an action product whose group coordinate is a fixed point of the group, pulled
back from a second stack, factors through the section of that point; and its second
coordinate followed by the section of another point has that point as group coordinate. -/
theorem bigJFixed_point_lift {S : Scheme.{0}} {G G' : Over S} {Y Q : StackOver S}
    {U : StackInGroupoids.{0}} (z : Over.mk (𝟙 S) ⟶ G) (z' : Over.mk (𝟙 S) ⟶ G')
    (r : StackInGroupoids.Hom U Q.X) (F : StackInGroupoids.Hom U Y.X)
    (i : StackInGroupoids.Hom U (groupSchemeActionProduct G Y).X)
    (w : StackInGroupoids.Hom Y.X (groupSchemeActionProduct G Y).X)
    (w' : StackInGroupoids.Hom Y.X (groupSchemeActionProduct G' Y).X)
    (hi : Cell(U,schemeStack G.left; i.vcomp (actFst (G := G) Y.toBase),
      r.vcomp (Q.toBase.vcomp (schemeStackMap z.left))))
    (u : Cell(U,Y.X; i.vcomp (groupSchemeActionProjectionPseudofunctor G Y),F))
    (hw : w.vcomp (actFst (G := G) Y.toBase) = Y.toBase.vcomp (schemeStackMap z.left))
    (hp : Cell(Y.X,Y.X; w.vcomp (groupSchemeActionProjectionPseudofunctor G Y),
      Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor))
    (hw' : w'.vcomp (actFst (G := G') Y.toBase) = Y.toBase.vcomp (schemeStackMap z'.left)) :
    Nonempty (Cell(U,(groupSchemeActionProduct G Y).X; i,F.vcomp w)) ∧
    Nonempty (Cell(U,schemeStack G'.left; (F.vcomp w').vcomp (actFst (G := G') Y.toBase),
      r.vcomp (Q.toBase.vcomp (schemeStackMap z'.left)))) := by
  have hb : (schemeOverStack G).toBase = schemeStackMap G.hom := by
    change HodgeAtoms.Stack.ofPresheafHom (Spaces.AlgSpace.ofScheme.map G.hom).hom = _
    rw [schemeStackMap_def, TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
  have ht : (schemeStackMap z.left).vcomp (schemeOverStack G).toBase =
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor := by
    rw [hb, ← schemeStackMap_comp_eq, show z.left ≫ G.hom = 𝟙 S from z.w]
    exact HodgeAtoms.schemeStackMap_id_eq S
  let gb := (schemeOverStack G).toBase
  let pr := groupSchemeActionProjectionPseudofunctor G Y
  let fs := actFst (G := G) Y.toBase
  let sz := schemeStackMap z.left
  let sz' := schemeStackMap z'.left
  let κ : Cell(U,schemeStack S; F.vcomp Y.toBase,r.vcomp Q.toBase) :=
    wr u.symm Y.toBase ≪≫ as₀ i pr Y.toBase ≪≫
    wl i (TauCeti.Stack.twoFiberProduct.iso (schemeOverStack G).toBase Y.toBase).symm ≪≫
    (as₀ i fs gb).symm ≪≫ wr hi gb ≪≫ as₀ r (Q.toBase.vcomp sz) gb ≪≫
    wl r (as₀ Q.toBase sz gb ≪≫ wl Q.toBase (eqToIso ht) ≪≫
      Bicategory.rightUnitor (B := SchPseudofunctor.{0}) Q.toBase)
  let a : Cell(U,schemeStack G.left; i.vcomp fs,(F.vcomp w).vcomp fs) :=
    hi ≪≫ (as₀ r Q.toBase sz).symm ≪≫ wr κ.symm sz ≪≫ as₀ F Y.toBase sz ≪≫
    wl F (eqToIso hw.symm) ≪≫ (as₀ F w fs).symm
  let b : Cell(U,Y.X; i.vcomp pr,(F.vcomp w).vcomp pr) :=
    u ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) F).symm ≪≫ wl F hp.symm ≪≫
    (as₀ F w pr).symm
  refine ⟨⟨TauCeti.Stack.twoFiberProduct.isoMk (schemeOverStack G).toBase Y.toBase a b ?_⟩,
    ⟨as₀ F w' (actFst (G := G') Y.toBase) ≪≫ wl F (eqToIso hw') ≪≫
      (as₀ F Y.toBase sz').symm ≪≫ wr κ sz' ≪≫ as₀ r Q.toBase sz'⟩⟩
  ext V x
  exact HodgeAtoms.schemeStack_hom_subsingleton (S := S) V _ _

end HodgeAtoms.Stack
