module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_differential
public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Comparison of the two evaluation differentials with the very same
coefficient isomorphisms used to pull back target transitivity. -/
theorem verticalSmoothDifferentialSquare
    {Y U B C T : StackInGroupoids.{u}} {S : Scheme.{u}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (hS : IsAlgebraicStack (schemeStack S)) (hB : IsAlgebraicStack B)
    (hC : IsAlgebraicStack C) (hT : IsAlgebraicStack T)
    {f : St[Y] ⟶ St[schemeStack S]} {p : St[Y] ⟶ St[B]}
    {ρ : St[U] ⟶ St[C]} {σ : St[U] ⟶ St[T]} {F : St[U] ⟶ St[Y]}
    {b : St[B] ⟶ St[schemeStack S]} {a : St[C] ⟶ St[schemeStack S]}
    {l : St[T] ⟶ St[B]} {j : St[T] ⟶ St[C]}
    (e : (𝟙 St[Y] : St[Y] ⟶ St[Y]) ≫ f ≅ p ≫ b)
    (e' : F ≫ p ≅ σ ≫ l) (d : F ≫ f ≅ ρ ≫ a)
    (d' : (𝟙 St[U] : St[U] ⟶ St[U]) ≫ ρ ≅ σ ≫ j) (β : l ≫ b ≅ j ≫ a)
    (A : RelativeDmCotangentPresentation f) (P : RelativeDmCotangentPresentation p)
    (G : RelativeDmCotangentPresentation ρ) (H : RelativeDmCotangentPresentation σ)
    {E E' : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing St[U])))}
    (D : E ⟶ G.cotangentObject hU hC) (D' : E' ⟶ H.cotangentObject hU hT)
    (hD : ∃ i : E ≅ (dmStackDerivedPullback F hY hU).obj (A.cotangentObject hY hS),
      i.hom ≫ (RelativeDmCotangentDescent hY hU hS hC f ρ F a d A G).val = D)
    (hD' : ∃ z : E' ≅ (dmStackDerivedPullback F hY hU).obj (P.cotangentObject hY hB),
      z.hom ≫ (RelativeDmCotangentDescent hY hU hB hT p σ F l e' P H).val = D') :
    let q := (dmDerivedPullbackIdentityIso Y hY).inv.app (A.cotangentObject hY hS) ≫
      (RelativeDmCotangentDescent hY hY hS hB f p (𝟙 _) b e A P).val
    let L := dmStackDerivedPullback F hY hU
    ∃ (i : E ≅ L.obj (A.cotangentObject hY hS)) (z : E' ≅ L.obj (P.cotangentObject hY hB)),
      (i.hom ≫ L.map q ≫ z.inv) ≫ D' =
        D ≫ (dmDerivedPullbackIdentityIso U hU).inv.app (G.cotangentObject hU hC) ≫
        (RelativeDmCotangentDescent hU hU hC hT ρ σ (𝟙 _) j d' G H).val := by
  intro q L
  obtain ⟨i, rfl⟩ := hD
  obtain ⟨z, rfl⟩ := hD'
  refine ⟨i, z, ?_⟩
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
  exact congrArg (i.hom ≫ ·) (verticalDifferentialSquare hY hU hS hB hC hT e e' d d' β A P G H)

end HodgeAtoms.Stack
