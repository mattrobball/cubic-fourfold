module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Pulling back a truncated equivariant morphism and then applying an
equivariant augmentation to degree zero preserves the descent square. -/
theorem dmTruncatedPullback_augmentation_square
    {X Y : StackInGroupoids.{u}} (p a : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E L : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L)
    {M : DifferentialStackModules X}
    (aug : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ⟶ dmDegreeZero M)
    {N : DifferentialStackModules Y} :
    let P := dmStackDerivedPullback p hX hY
    let A := dmStackDerivedPullback a hX hY
    let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app L
    ∀ (α : P.obj E ⟶ A.obj E) (β : P.obj L ⟶ A.obj L)
      (d : P.obj (dmDegreeZero M) ⟶ dmDegreeZero N)
      (e : A.obj (dmDegreeZero M) ⟶ dmDegreeZero N),
      dmTruncatedPullback p hX hY φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map β =
        α ≫ dmTruncatedPullback a hX hY φ →
      P.map (π ≫ aug) ≫ d = β ≫ A.map (π ≫ aug) ≫ e →
      P.map (φ ≫ aug) ≫ d = α ≫ A.map (φ ≫ aug) ≫ e := by
  intro P A π α β d e hφ hβ
  have : DerivedCategory.TStructure.t.IsGE (dmDegreeZero N) (-1) :=
    DerivedCategory.TStructure.t.isGE_of_ge (dmDegreeZero N) (-1) 0 (by decide)
  have step (g : StackInGroupoids.Hom Y X)
      (k : (dmStackDerivedPullback g hX hY).obj (dmDegreeZero M) ⟶ dmDegreeZero N) :
      dmTruncatedPullback g hX hY φ ≫
        DerivedCategory.TStructure.t.descTruncGE
          ((dmStackDerivedPullback g hX hY).map (π ≫ aug) ≫ k) (-1) =
      (dmStackDerivedPullback g hX hY).map (φ ≫ aug) ≫ k := by
    let pull := dmStackDerivedPullback g hX hY
    let πL : L ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L :=
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app L
    let cmp := ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
      (pull.map πL)
    let u := DerivedCategory.TStructure.t.descTruncGE (pull.map (πL ≫ aug) ≫ k) (-1)
    let v := DerivedCategory.TStructure.t.descTruncGE (pull.map aug ≫ k) (-1)
    have hu : u = cmp ≫ v := by
      apply DerivedCategory.TStructure.t.from_truncGE_obj_ext
      have hNat : (DerivedCategory.TStructure.t.truncGEπ (-1)).app (pull.obj L) ≫ cmp =
          pull.map πL ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (pull.obj ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)) :=
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality (pull.map πL)).symm
      dsimp only [u, v]
      rw [DerivedCategory.TStructure.t.π_descTruncGE, ← Category.assoc, hNat, Category.assoc,
        DerivedCategory.TStructure.t.π_descTruncGE, Functor.map_comp, Category.assoc]
    have hT : dmTruncatedPullback g hX hY φ ≫ cmp =
        pull.map φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ :=
      dmTruncatedPullback_comp_map_truncGEπ g hX hY φ
    change dmTruncatedPullback g hX hY φ ≫ u = pull.map (φ ≫ aug) ≫ k
    rw [hu, ← Category.assoc, hT, Category.assoc]
    dsimp only [v]
    rw [DerivedCategory.TStructure.t.π_descTruncGE, Functor.map_comp, Category.assoc]
  let up := DerivedCategory.TStructure.t.descTruncGE (P.map (π ≫ aug) ≫ d) (-1)
  let ua := DerivedCategory.TStructure.t.descTruncGE (A.map (π ≫ aug) ≫ e) (-1)
  have hu : up = (DerivedCategory.TStructure.t.truncGE (-1)).map β ≫ ua := by
    apply DerivedCategory.TStructure.t.from_truncGE_obj_ext
    have hn : (DerivedCategory.TStructure.t.truncGEπ (-1)).app (P.obj L) ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map β =
        β ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app (A.obj L) :=
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality β).symm
    unfold up ua
    erw [DerivedCategory.TStructure.t.π_descTruncGE, ← Category.assoc, hn, Category.assoc,
      DerivedCategory.TStructure.t.π_descTruncGE, hβ]
  exact (step p d).symm.trans (by
    change dmTruncatedPullback p hX hY φ ≫ up = _
    rw [hu, ← Category.assoc, hφ, Category.assoc]
    exact congrArg (fun z => α ≫ z) (step a e))

end HodgeAtoms
