module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

theorem conjugateHom_commSq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P A : C ⥤ D) (U : D ⥤ E) {I J : C ⥤ E}
    (α : P ⋙ U ≅ I) (β : A ⋙ U ≅ J)
    {N L : C} (p : N ⟶ L) (n : P.obj N ⟶ A.obj N) (l : P.obj L ⟶ A.obj L)
    (h : CommSq (P.map p) n l (A.map p)) :
    CommSq (I.map p) (α.inv.app N ≫ U.map n ≫ β.hom.app N)
      (α.inv.app L ≫ U.map l ≫ β.hom.app L) (J.map p) := by
  have s : CommSq (I.map p) (α.inv.app N) (α.inv.app L) ((P ⋙ U).map p) := ⟨α.inv.naturality p⟩
  have t : CommSq ((A ⋙ U).map p) (β.hom.app N) (β.hom.app L) (J.map p) := ⟨β.hom.naturality p⟩
  exact s.vert_comp ((h.map U).vert_comp t)

/-- Pulling back an intertwining square and conjugating by the composition comparisons
gives an intertwining square for the composites. -/
theorem dmModulePullbackHom_naturality {T D X : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom T D) (hT : IsDeligneMumford T)
    (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {q a : StackInGroupoids.Hom D X}
    {N L : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (p : N ⟶ L)
    (n : (dmModulePullback q hX hD).obj N ⟶ (dmModulePullback a hX hD).obj N)
    (l : (dmModulePullback q hX hD).obj L ⟶ (dmModulePullback a hX hD).obj L)
    (h : CommSq ((dmModulePullback q hX hD).map p) n l ((dmModulePullback a hX hD).map p)) :
    CommSq ((dmModulePullback (k.vcomp q) hX hT).map p)
      (dmModulePullbackHom k hT hD hX n) (dmModulePullbackHom k hT hD hX l)
      ((dmModulePullback (k.vcomp a) hX hT).map p) := by
  rw [dmModulePullbackHom_def, dmModulePullbackHom_def]
  exact conjugateHom_commSq (dmModulePullback q hX hD) (dmModulePullback a hX hD)
    (dmModulePullback k hD hT) (dmModulePullbackComp k q hT hD hX)
    (dmModulePullbackComp k a hT hD hX) p n l h

end HodgeAtoms
