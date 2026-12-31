module
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A group point defines compatible sections of the action products over a stack and its base. -/
theorem bigJFixed_torus_section {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackOver S}
    {action : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
    {b : DmStackGroupAction (S := S) (G := G) (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)}
    (m : EquivariantDmStackMorphism X.X (schemeStack S) X.toBase
      (𝟙 (schemeStack S).toSchPseudofunctor) X.toBase action b)
    (t : 𝟙_ (Over S) ⟶ G) :
    let Y : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    ∃ (τ : StackInGroupoids.Hom X.X (groupSchemeActionProduct G X).X)
      (w : StackInGroupoids.Hom (schemeStack S) (groupSchemeActionProduct G Y).X),
      τ.vcomp (actFst (G := G) X.toBase) = X.toBase.vcomp (schemeStackMap t.left) ∧
      Nonempty (Cell(X.X,X.X; τ.vcomp (groupSchemeActionProjectionPseudofunctor G X),
        𝟙 X.X.toSchPseudofunctor)) ∧
      Nonempty (Cell(X.X,(groupSchemeActionProduct G Y).X; τ.vcomp m.onProduct,X.toBase.vcomp w)) ∧
      Nonempty (Cell(schemeStack S,schemeStack S;
        w.vcomp (groupSchemeActionProjectionPseudofunctor G Y),𝟙 (schemeStack S).toSchPseudofunctor)) ∧
      Nonempty (Cell(schemeStack S,schemeStack S; w.vcomp b.smul,𝟙 (schemeStack S).toSchPseudofunctor)) := by
  intro Y
  let a : StackInGroupoids.Hom (schemeStack S) (schemeStack G.left) := schemeStackMap t.left
  have assoc {A B C D : StackInGroupoids.{0}} (u : StackInGroupoids.Hom A B)
      (v : StackInGroupoids.Hom B C) (z : StackInGroupoids.Hom C D) :
      (u.vcomp v).vcomp z = u.vcomp (v.vcomp z) :=
    Category.assoc (obj := StackInGroupoids.{0}) u v z
  obtain ⟨τ,hp,ht⟩ := bigJFixed_point_section X G t
  obtain ⟨w,hq,hw⟩ := bigJFixed_point_section Y G t
  have hi {Z : StackInGroupoids.{0}} (u : StackInGroupoids.Hom Z (schemeStack S)) :
      u.vcomp (𝟙 (schemeStack S).toSchPseudofunctor) = u :=
    Category.comp_id (obj := StackInGroupoids.{0}) u
  have hs : b.smul = groupSchemeActionProjectionPseudofunctor G Y :=
    (hi b.smul).symm.trans (b.smul_over.trans (hi (Z := (groupSchemeActionProduct G Y).X) (groupSchemeActionProjectionPseudofunctor G Y)))
  refine ⟨τ,w,ht,⟨eqToIso hp⟩,⟨eqToIso ?_⟩,⟨eqToIso hq⟩,⟨eqToIso ?_⟩⟩
  · apply equivariantLinearization_hbq_action_product_hom_ext (G := G) (toBase := Y.toBase)
    · refine (assoc τ m.onProduct (actFst (G := G) Y.toBase)).trans ((congrArg (fun z => τ.vcomp z) m.onProduct_fst).trans ?_)
      refine ht.trans (Eq.trans ?_ ((assoc X.toBase w (actFst (G := G) Y.toBase)).trans
        (congrArg (fun z => X.toBase.vcomp z) hw)).symm)
      exact (congrArg (fun z => z.vcomp a) m.overBase.symm).trans (assoc X.toBase Y.toBase a)
    · refine (assoc τ m.onProduct (groupSchemeActionProjectionPseudofunctor G Y)).trans ((congrArg (fun z => τ.vcomp z) m.onProduct_snd).trans ?_)
      refine (assoc τ (groupSchemeActionProjectionPseudofunctor G X) X.toBase).symm.trans
        ((congrArg (fun z => z.vcomp X.toBase) hp).trans ?_)
      refine Eq.trans ?_ ((assoc X.toBase w (groupSchemeActionProjectionPseudofunctor G Y)).trans (congrArg (fun z => X.toBase.vcomp z) hq)).symm
      exact (Category.id_comp (obj := StackInGroupoids.{0}) X.toBase).trans
        (Category.comp_id (obj := StackInGroupoids.{0}) X.toBase).symm
  · exact (congrArg (fun z => w.vcomp z) hs).trans hq

end HodgeAtoms.Stack
