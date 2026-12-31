module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.model

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {p : A ⥤ B} {g : A ⥤ C} {π : C ⥤ D} {u : B ⥤ D}
    (α : g ⋙ π ≅ p ⋙ u) {X Y : A}

/-- Move an arrow on the cover around a square of pullback functors. -/
def coveredArrowOnSquare (w : p.obj X ⟶ p.obj Y) :
    π.obj (g.obj X) ⟶ π.obj (g.obj Y) :=
  α.hom.app X ≫ u.map w ≫ α.inv.app Y

/-- For an arrow coming from downstairs, the transport is double pullback. -/
theorem coveredArrowOnSquare_map (ψ : X ⟶ Y) :
    coveredArrowOnSquare α (p.map ψ) = π.map (g.map ψ) := by
  change α.hom.app X ≫ (p ⋙ u).map ψ ≫ α.inv.app Y = (g ⋙ π).map ψ
  rw [← Category.assoc, ← α.hom.naturality, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end HodgeAtoms.Stack

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {X Y Z B C D : StackOver S}
    {p : StackOver.Hom X B} {q : StackOver.Hom Y C} {t : StackOver.Hom Z D}
    {hX : IsDeligneMumford X.X} {hY : IsDeligneMumford Y.X}
    {hB : IsAlgebraicStack B.X} {hC : IsAlgebraicStack C.X}
    {U V W : StackInGroupoids.{0}} {s : StackInGroupoids.Hom U X.X}
    {r : StackInGroupoids.Hom V Y.X}
    (N : AbsoluteMixedStageModel p.left hX hB s)
    (M : AbsoluteMixedStageModel q.left hY hC r)
    (hZ : IsDeligneMumford Z.X) (hD : IsAlgebraicStack D.X)
    (g : StackOver.Hom Z X) (i : StackOver.Hom D B)
    (f : StackOver.Hom Z Y) (l : StackOver.Hom D C)
    (e : (g.left ≫ p.left : Z.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      t.left ≫ i.left)
    (d : (f.left ≫ q.left : Z.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅
      t.left ≫ l.left)
    (π : StackInGroupoids.Hom W Z.X) (hW : IsDeligneMumford W)

/-- A presented identification of the stage complexes with agreement of their
prescribed upstairs arrows after transport to one common cover. -/
def AbsoluteMixedStageModel.onCommonCover : Prop :=
  let H := dmStackDerivedPullback π hZ hW
  let G := dmStackDerivedPullback g.left hX hZ
  let F := dmStackDerivedPullback f.left hY hZ
  ∃ (P : RelativeDmCotangentPresentation t.left)
    (j : F.obj (DerivedCategory.Q.obj M.R) ≅ G.obj (DerivedCategory.Q.obj N.R))
    (u : StackInGroupoids.Hom W U) (v : StackInGroupoids.Hom W V)
    (α : G ⋙ H ≅ dmStackDerivedPullback s hX N.hP ⋙ dmStackDerivedPullback u N.hP hW)
    (β : F ⋙ H ≅ dmStackDerivedPullback r hY M.hP ⋙ dmStackDerivedPullback v M.hP hW),
    Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism f.left hY hZ)
      (inducedEtaleRingedToposMorphism g.left hX hZ) M.R N.R j ∧
    H.map j.hom ≫ coveredArrowOnSquare α N.w ≫
      H.map (RelativeDmCotangentDescent hX hZ hB hD p.left t.left g.left i.left e N.A P).val =
      coveredArrowOnSquare β M.w ≫
      H.map (RelativeDmCotangentDescent hY hZ hC hD q.left t.left f.left l.left d M.A P).val

end HodgeAtoms
