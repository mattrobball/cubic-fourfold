module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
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

/-- Recover the group point, projection and action cells from a lift
to the translated universal curve. -/
theorem bigJFixed_actual_coordinates {S : Scheme.{0}} {G : Over S} {Y M Q : StackOver S}
    {Z U X : StackInGroupoids.{0}} (t : Over.mk (𝟙 S) ⟶ G)
    (m : StackInGroupoids.Hom U (groupSchemeActionProduct G M).X)
    (i : StackInGroupoids.Hom Z U)
    (H : StackInGroupoids.Hom U (groupSchemeActionProduct G Y).X)
    (j : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G M).X)
    (r : StackInGroupoids.Hom Z Q.X)
    (ζ : Cell(Z,(groupSchemeActionProduct G M).X; i.vcomp m,r.vcomp j))
    (hj : j.vcomp (actFst (G := G) M.toBase) = Q.toBase.vcomp (schemeStackMap t.left))
    (hH : H.vcomp (actFst (G := G) Y.toBase) = m.vcomp (actFst (G := G) M.toBase))
    (l k : StackInGroupoids.Hom U X) (θ θ' : StackInGroupoids.Hom Z X)
    (F : StackInGroupoids.Hom X Y.X)
    (a : StackInGroupoids.Hom (groupSchemeActionProduct G Y).X Y.X)
    (e : Cell(Z,X; i.vcomp l,θ)) (e' : Cell(Z,X; i.vcomp k,θ'))
    (v : Cell(U,Y.X; l.vcomp F,H.vcomp (groupSchemeActionProjectionPseudofunctor G Y)))
    (v' : Cell(U,Y.X; k.vcomp F,H.vcomp a)) :
    Nonempty (Cell(Z,schemeStack G.left; (i.vcomp H).vcomp (actFst (G := G) Y.toBase),
      r.vcomp (Q.toBase.vcomp (schemeStackMap t.left)))) ∧
    Nonempty (Cell(Z,Y.X; (i.vcomp H).vcomp (groupSchemeActionProjectionPseudofunctor G Y),θ.vcomp F)) ∧
    Nonempty (Cell(Z,Y.X; (i.vcomp H).vcomp a,θ'.vcomp F)) := by
  let p := actFst (G := G) M.toBase
  refine ⟨⟨as₀ i H _ ≪≫ wl i (eqToIso hH) ≪≫ (as₀ i m p).symm ≪≫
    wr ζ p ≪≫ as₀ r j p ≪≫ wl r (eqToIso hj)⟩, ?_, ?_⟩
  · exact ⟨as₀ i H _ ≪≫ wl i v.symm ≪≫ (as₀ i l F).symm ≪≫ wr e F⟩
  · exact ⟨as₀ i H a ≪≫ wl i v'.symm ≪≫ (as₀ i k F).symm ≪≫ wr e' F⟩

end HodgeAtoms.Stack
