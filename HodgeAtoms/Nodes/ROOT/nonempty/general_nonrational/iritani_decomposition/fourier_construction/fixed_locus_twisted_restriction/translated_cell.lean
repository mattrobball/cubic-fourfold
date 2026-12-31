module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_section
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack MonoidalCategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The section of the action product for a point of the acting group
translates the scheme by its image under the change of group. -/
theorem bigJFixed_translated_cell {S : Scheme.{0}} (T G : Grp (Over S)) (ρ : G ⟶ T)
    (D : Over S) [ModObj T.X D] (t : 𝟙_ (Over S) ⟶ G.X) :
    let X : StackOver S := ⟨schemeStack D.left, schemeStackMap D.hom⟩
    let a := (SemiCartesianMonoidalCategory.toUnit D ≫ (t ≫ ρ.hom.hom)) • (𝟙 D)
    let u := schemeStackMap a.left
    letI : ModObj G.X D := Mod.scalarRestriction ρ.hom.hom D
    ∀ (action : DmStackGroupAction (S := S) (G := G.X) X.X X.toBase)
      (_ : ∀ (V : Scheme.{0}) (z : (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨op V⟩)
        {k : V ⟶ S} (g : Over.mk k ⟶ G.X) (y : Over.mk k ⟶ D),
        z.fst.down.as = g.left → z.snd.down.as = y.left →
        ((action.smul.app ⟨op V⟩).toFunctor.obj z).down.as = (g • y).left)
      (b : DmStackGroupAction (S := S) (G := G.X) (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor))
      (m : EquivariantDmStackMorphism X.X (schemeStack S) X.toBase
        (𝟙 (schemeStack S).toSchPseudofunctor) X.toBase action b),
    let Y : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    ∃ (τ : StackInGroupoids.Hom X.X (groupSchemeActionProduct G.X X).X)
      (w : StackInGroupoids.Hom (schemeStack S) (groupSchemeActionProduct G.X Y).X),
      τ.vcomp (actFst (G := G.X) X.toBase) = X.toBase.vcomp (schemeStackMap t.left) ∧
      Nonempty (Cell(X.X,X.X; τ.vcomp (groupSchemeActionProjectionPseudofunctor G.X X),
        𝟙 X.X.toSchPseudofunctor)) ∧
      Nonempty (Cell(X.X,(groupSchemeActionProduct G.X Y).X; τ.vcomp m.onProduct,X.toBase.vcomp w)) ∧
      Nonempty (Cell(schemeStack S,schemeStack S;
        w.vcomp (groupSchemeActionProjectionPseudofunctor G.X Y),𝟙 (schemeStack S).toSchPseudofunctor)) ∧
      Nonempty (Cell(schemeStack S,schemeStack S; w.vcomp b.smul,𝟙 (schemeStack S).toSchPseudofunctor)) ∧
      Nonempty (Cell(X.X,X.X; τ.vcomp action.smul,u)) ∧
      Nonempty (Cell(X.X,schemeStack S; u.vcomp X.toBase,
        X.toBase.vcomp (𝟙 (schemeStack S).toSchPseudofunctor))) := by
  intro X a u action hact b m Y
  obtain ⟨τ,w,ht,⟨ep⟩,sq,wp,wa⟩ := bigJFixed_torus_section (X := X) m t
  have hp := hom_schemeStack_eq_of_iso (X := schemeStack D.left) (S := D.left) ep
  refine ⟨τ,w,ht,⟨ep⟩,sq,wp,wa,⟨eqToIso ?_⟩,⟨eqToIso ?_⟩⟩
  · apply strongTrans_eq_of_pt (P := yoneda.obj D.left)
    intro V x
    let z := (τ.app ⟨op V⟩).toFunctor.obj x
    let y : Over.mk (x.down.as ≫ D.hom) ⟶ D := Over.homMk x.down.as rfl
    let q := SemiCartesianMonoidalCategory.toUnit D
    have h₁ : z.fst.down.as = (y ≫ q ≫ t).left := by
      have h := congrArg (fun f : StackInGroupoids.Hom X.X (schemeStack G.X.left) =>
        ((f.app ⟨op V⟩).toFunctor.obj x).down.as) ht
      refine h.trans ?_
      change (x.down.as ≫ D.hom) ≫ t.left = x.down.as ≫ D.hom ≫ t.left
      exact Category.assoc _ _ _
    have h₂ : z.snd.down.as = y.left := congrArg
      (fun f : StackInGroupoids.Hom X.X X.X => ((f.app ⟨op V⟩).toFunctor.obj x).down.as) hp
    refine (hact V z (y ≫ q ≫ t) y h₁ h₂).trans ?_
    change _ = (y ≫ a).left
    apply congrArg Over.Hom.left
    dsimp only [a]
    rw [ModObj.comp_smul, Category.comp_id]
    simp only [Hom.smul_def, Mod.scalarRestriction_smul]
    rw [← Category.assoc]
    congr 1
    ext
    simp [y, q]
  · apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    change (x.down.as ≫ a.left) ≫ D.hom = x.down.as ≫ D.hom
    rw [Category.assoc, Over.w]

end HodgeAtoms.Stack
