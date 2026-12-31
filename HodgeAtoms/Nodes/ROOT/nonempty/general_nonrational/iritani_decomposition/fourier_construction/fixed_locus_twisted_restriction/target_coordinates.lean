module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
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

/-- Two target action maps agree along a restriction if they evaluate
at the same group point and their second coordinates agree there. -/
theorem bigJFixed_target_coordinates {S : Scheme.{0}} {G : Over S} {Y Q : StackOver S}
    {U P : StackInGroupoids.{0}} (t : Over.mk (𝟙 S) ⟶ G)
    (r : StackInGroupoids.Hom U Q.X) (r' : StackInGroupoids.Hom P Q.X)
    (l : StackInGroupoids.Hom P U)
    (i : StackInGroupoids.Hom U (groupSchemeActionProduct G Y).X)
    (j : StackInGroupoids.Hom P (groupSchemeActionProduct G Y).X)
    (c : Cell(P,Q.X; r',l.vcomp r))
    (hi : Cell(U,schemeStack G.left; i.vcomp (actFst (G := G) Y.toBase),
      r.vcomp (Q.toBase.vcomp (schemeStackMap t.left))))
    (hj : Cell(P,schemeStack G.left; j.vcomp (actFst (G := G) Y.toBase),
      r'.vcomp (Q.toBase.vcomp (schemeStackMap t.left))))
    {F : StackInGroupoids.Hom U Y.X} {F' : StackInGroupoids.Hom P Y.X}
    (ui : Cell(U,Y.X; i.vcomp (groupSchemeActionProjectionPseudofunctor G Y),F))
    (uj : Cell(P,Y.X; j.vcomp (groupSchemeActionProjectionPseudofunctor G Y),F'))
    (η : Cell(P,Y.X; l.vcomp F,F')) :
    Nonempty (Cell(P,(groupSchemeActionProduct G Y).X; j,l.vcomp i)) := by
  let w := Q.toBase.vcomp (schemeStackMap t.left)
  let a := hj ≪≫ wr c w ≪≫ as₀ l r w ≪≫ wl l hi.symm ≪≫ (as₀ l i (actFst (G := G) Y.toBase)).symm
  let b := uj ≪≫ η.symm ≪≫ wl l ui.symm ≪≫ (as₀ l i (groupSchemeActionProjectionPseudofunctor G Y)).symm
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk (schemeOverStack G).toBase Y.toBase a b ?_⟩
  ext V x
  exact HodgeAtoms.schemeStack_hom_subsingleton (S := S) V _ _

end HodgeAtoms.Stack
