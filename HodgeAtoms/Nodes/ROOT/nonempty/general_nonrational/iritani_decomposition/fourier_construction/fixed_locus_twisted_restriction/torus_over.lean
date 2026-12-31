module
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


set_option quotPrecheck false
local notation "P[" G "," A "]" => (groupSchemeActionProduct G A).X
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X

/-- Evaluation of the marked lift over a group point is the corresponding
section on the scheme target, by comparison of the two projections. -/
theorem bigJFixed_torus_over {S : Scheme.{0}} {G : Over S} [GrpObj G]
    (U M : StackOver S) (Y : Over S)
    (π : StackInGroupoids.Hom U.X M.X) (F : StackInGroupoids.Hom U.X (schemeStack Y.left))
    {a : DmStackGroupAction (G := G) U.X U.toBase}
    {b : DmStackGroupAction (G := G) M.X M.toBase}
    {c : DmStackGroupAction (G := G) (schemeStack Y.left) (schemeStackMap Y.hom)}
    (mπ : EquivariantDmStackMorphism U.X M.X U.toBase M.toBase π a b)
    (mF : EquivariantDmStackMorphism U.X (schemeStack Y.left) U.toBase (schemeStackMap Y.hom) F a c)
    (t : 𝟙_ (Over S) ⟶ G) {Z W V : StackInGroupoids.{0}}
    (i : StackInGroupoids.Hom Z P[G,U]) (j : StackInGroupoids.Hom W P[G,M])
    (θ : StackInGroupoids.Hom Z U.X) (r : StackInGroupoids.Hom Z W)
    (τ : StackInGroupoids.Hom W M.X) (D : StackInGroupoids.Hom Z V)
    (g : StackInGroupoids.Hom V (schemeStack Y.left))
    (w : StackInGroupoids.Hom (schemeStack Y.left) P[G,(⟨schemeStack Y.left, schemeStackMap Y.hom⟩ : StackOver S)])
    (sq : Cell(Z,P[G,M];i.vcomp mπ.onProduct,r.vcomp j))
    (outer : Cell(Z,M.X;θ.vcomp π,r.vcomp τ))
    (e : Cell(Z,U.X;i.vcomp pr[G,U],θ))
    (H : Cell(Z,schemeStack Y.left;θ.vcomp F,D.vcomp g))
    (hj : j.vcomp (actFst (G := G) M.toBase) = (τ.vcomp M.toBase).vcomp (schemeStackMap t.left))
    (hw : w.vcomp (actFst (G := G) (schemeStackMap Y.hom)) = (schemeStackMap Y.hom).vcomp (schemeStackMap t.left))
    (ep : Cell(schemeStack Y.left,schemeStack Y.left;w.vcomp pr[G,(⟨schemeStack Y.left, schemeStackMap Y.hom⟩ : StackOver S)],𝟙 (schemeStack Y.left).toSchPseudofunctor)) :
    Nonempty (Cell(Z,P[G,(⟨schemeStack Y.left, schemeStackMap Y.hom⟩ : StackOver S)];i.vcomp mF.onProduct,D.vcomp (g.vcomp w))) := by
  have assoc {A B C L : StackInGroupoids.{0}} (u : StackInGroupoids.Hom A B)
      (v : StackInGroupoids.Hom B C) (z : StackInGroupoids.Hom C L) :
      (u.vcomp v).vcomp z = u.vcomp (v.vcomp z) :=
    Category.assoc (obj := StackInGroupoids.{0}) u v z
  have wh {A B : StackInGroupoids.{0}} {T : Scheme.{0}} {u v : StackInGroupoids.Hom A B}
      (h : Cell(A,B;u,v)) (z : StackInGroupoids.Hom B (schemeStack T)) : u.vcomp z = v.vcomp z :=
    hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h z)
  have h₁ := wh sq (actFst (G := G) M.toBase)
  have h₂ := wh outer M.toBase
  have h₃ := wh H (schemeStackMap Y.hom)
  rw [assoc, mπ.onProduct_fst, assoc, hj, ← assoc r, ← assoc r τ] at h₁
  rw [assoc, mπ.overBase] at h₂
  rw [assoc, mF.overBase] at h₃
  refine ⟨eqToIso ?_⟩
  apply equivariantLinearization_hbq_action_product_hom_ext (G := G) (toBase := schemeStackMap Y.hom)
  · rw [assoc, mF.onProduct_fst, h₁, ← h₂, h₃, ← assoc D g, assoc (D.vcomp g) w, hw, assoc]
  · rw [assoc i mF.onProduct (pr[G,(⟨schemeStack Y.left, schemeStackMap Y.hom⟩ : StackOver S)]), mF.onProduct_snd, ← assoc D g w, assoc (D.vcomp g) w (pr[G,(⟨schemeStack Y.left, schemeStackMap Y.hom⟩ : StackOver S)]), hom_schemeStack_eq_of_iso ep]
    exact (assoc i pr[G,U] F).symm.trans ((wh e F).trans ((hom_schemeStack_eq_of_iso H).trans
      (Category.comp_id (obj := StackInGroupoids.{0}) (D.vcomp g)).symm))

end HodgeAtoms.Stack
