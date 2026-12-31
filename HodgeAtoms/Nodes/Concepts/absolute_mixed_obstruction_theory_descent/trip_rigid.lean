module

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_point.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.triple_rigidity
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api

import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality

public section
open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck (map ι map_id_map)
attribute [local instance] CategoryTheory.uliftCategory
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A vertical automorphism of the stack projection on the action triple is determined by its restriction to the two units. -/
theorem mixedTripRigid
    {k : Type} [Field k] {M : StackOver (Spec (CommRingCat.of k))}
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    [GeometricallyConnected G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (hDM : IsDeligneMumford M.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack M) :
    let p := TauCeti.Stack.twoFiberProduct.snd.{1,0} (gSqToS (G := G)) M.toBase
    ∀ (σ : (p : (tripDom (G := G) M.toBase).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅ p),
    (∀
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : (tripDom (G := G) M.toBase).toSchPseudofunctor.obj V),
    let u := ((M.toBase.app V).toFunctor.obj y.snd).down.as ≫ (η[G]).left
    y.fst.fst.down.as = u → y.fst.snd.down.as = u → cellAt σ.hom V y = 𝟙 _) →
    ∀ V y, cellAt σ.hom V y = 𝟙 _ := by
  intro p σ hunit
  let b := fun x : M.X.toSchPseudofunctor.CoGrothendieck =>
    ((map M.toBase).obj x).fiber.down.as
  let v := fun x => b x ≫ (η[G]).left
  have ev (x) : v x ≫ G.hom = b x := by
    dsimp only [v]
    rw [Category.assoc, Over.w]
    exact Category.comp_id _
  have hv {x y : M.X.toSchPseudofunctor.CoGrothendieck} (l : x ⟶ y) :
      l.base ≫ v y = v x := by
    have e : l.base ≫ b y = b x := (Discrete.eq_of_hom ((map M.toBase).map l).fiber).symm
    dsimp only [v]
    rw [← Category.assoc, e]
  let T := (tripDom (G := G) M.toBase).toSchPseudofunctor
  let pt (x : M.X.toSchPseudofunctor.CoGrothendieck) (f g : x.base ⟶ G.left)
      (h : f ≫ G.hom = v x ≫ G.hom) (i : g ≫ G.hom = v x ≫ G.hom) :
      T.CoGrothendieck :=
    ⟨x.base, ⟨⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩, eqToIso (ULift.ext (Discrete.ext (h.trans i.symm)))⟩,
      x.fiber, eqToIso (ULift.ext (Discrete.ext (h.trans (ev x))))⟩⟩
  have rig := totalVerticalOfDiagonal hDM hSep (P := M.X)
    (𝟙 M.X.toSchPseudofunctor) G.hom v hv
    (fun x f g h i => (totalModificationComponent σ (pt x f g h i)).hom)
    (by intros; rfl) (by
      intro x y l f g h i h' i'
      let a := pt x (l.base ≫ f) (l.base ≫ g) h' i'
      let d := pt y f g h i
      let m : a ⟶ d := ⟨l.base, ⟨⟨𝟙 _, 𝟙 _, Discrete.hom_eq⟩, l.fiber, Discrete.hom_eq⟩⟩
      have em : (map p).map m = l := by
        ext1
        · rfl
        · rfl
      rw [map_id_map]
      have nat := totalModificationComponent_naturality σ m
      rw [em] at nat
      exact nat) (by
      intro x
      let z := pt x (v x) (v x) rfl rfl
      rw [totalModificationComponent_hom]
      change (CategoryTheory.Pseudofunctor.CoGrothendieck.ι M.X.toSchPseudofunctor x.base).map (cellAt σ.hom ⟨op x.base⟩ z.fiber) = _
      rw [hunit _ _ rfl rfl]
      exact (CategoryTheory.Pseudofunctor.CoGrothendieck.ι M.X.toSchPseudofunctor x.base).map_id x.fiber)
  intro V y
  let x : M.X.toSchPseudofunctor.CoGrothendieck := ⟨V.as.unop,y.snd⟩
  have h : y.fst.fst.down.as ≫ G.hom = v x ≫ G.hom :=
    (Discrete.eq_of_hom y.iso.hom).trans (ev x).symm
  have i : y.fst.snd.down.as ≫ G.hom = v x ≫ G.hom :=
    (Discrete.eq_of_hom y.fst.iso.inv).trans h
  have e : (pt x _ _ h i).fiber = y := by
    dsimp only [pt,x]
    cases y with
    | mk w z c =>
      cases w
      congr 1
      · congr 1
        exact Iso.ext Discrete.hom_eq
      · exact Iso.ext Discrete.hom_eq
  let j := CategoryTheory.Pseudofunctor.CoGrothendieck.ι M.X.toSchPseudofunctor V.as.unop
  have : j.Faithful := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful _
  have aux (w : T.obj V) (hw : j.map (cellAt σ.hom V w) = 𝟙 _) : cellAt σ.hom V w = 𝟙 _ :=
    j.map_injective (hw.trans (j.map_id _).symm)
  rw [← e]
  have r := rig x _ _ h i
  rw [totalModificationComponent_hom] at r
  exact aux _ r

end HodgeAtoms
