module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import HodgeAtoms.Nodes.Concepts.presheaf_polynomial_tower_resolution
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Monoidal.Mon
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule

@[expose] public noncomputable section

open CategoryTheory PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

section Presheaf

variable {D : Type u} [SmallCategory D] {A P C : Dᵒᵖ ⥤ CommRingCat.{u}}

/-- The two-stage algebra `A → P → C`, as an arrow of algebras under `A`. -/
abbrev towerTarget (a : A ⟶ P) (b : P ⟶ C) : Arrow (Under A) :=
  Arrow.mk (Under.homMk (U := Under.mk a) (V := Under.mk (a ≫ b)) b rfl)

/-- The stages of the tower resolution, as arrows over the resolved two-stage algebra. -/
def towerStages (a : A ⟶ P) (b : P ⟶ C) : SimplicialObject (Over (towerTarget a b)) :=
  let T := (PresheafPolynomial.towerResolution A).obj (towerTarget a b)
  let aug : T.left ⟶ (Functor.const _).obj (towerTarget a b) := T.hom
  T.left.toOver _ aug.app (fun f => (aug.naturality f).trans (Category.comp_id _))

/-- The first resolved algebra of a stage, augmented to `C`. -/
def towerLeftAug (a : A ⟶ P) (b : P ⟶ C) :
    Over (towerTarget a b) ⥤ Over (Under.mk (a ≫ b)) :=
  Over.post Arrow.leftFunc ⋙ Over.map (towerTarget a b).hom

/-- The second resolved algebra of a stage, augmented to `C`. -/
def towerRightAug (a : A ⟶ P) (b : P ⟶ C) :
    Over (towerTarget a b) ⥤ Over (Under.mk (a ≫ b)) :=
  Over.post Arrow.rightFunc

/-- The inclusion of the first resolved algebra in the second. -/
def towerAugMap (a : A ⟶ P) (b : P ⟶ C) : towerLeftAug a b ⟶ towerRightAug a b :=
  Over.postMap Arrow.leftToRight

/-- The simplicial map `Ω_{P_•/A} ⊗ C → Ω_{Q_•/A} ⊗ C` of the tower resolution. -/
def towerDifferentialsMap (a : A ⟶ P) (b : P ⟶ C) :
    towerStages a b ⋙ towerLeftAug a b ⋙ PresheafCotangent.augmentedDifferentials (a ≫ b) ⟶
      towerStages a b ⋙ towerRightAug a b ⋙ PresheafCotangent.augmentedDifferentials (a ≫ b) :=
  Functor.whiskerLeft _ (Functor.whiskerRight (towerAugMap a b) _)

end Presheaf

section Sheaf

variable {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {A P R : Sheaf J CommRingCat.{u}}

/-- Sheafify a simplicial presheaf of modules and take its alternating face complex,
with simplicial degree `n` in cohomological degree `-n`. -/
def towerCochainFunctor (R : Sheaf J CommRingCat.{u}) :
    SimplicialObject (PresheafOfModulesOfCommRing.{u} R.obj) ⥤
      CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ :=
  by
    let F := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
    exact (Functor.whiskeringRight _ _ _).obj F ⋙
      AlgebraicTopology.alternatingFaceMapComplex _ ⋙
      ComplexShape.embeddingDownNat.extendFunctor _

/-- The row `Ω_{P_•/A} ⊗ R → Ω_{Q_•/A} ⊗ R → coker` of the tower resolution of `A → P → R`. -/
@[blueprint "cotangent_tower_row"]
def cotangentTowerRow (a : A ⟶ P) (b : P ⟶ R) :
    ShortComplex (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :=
  let f := (towerCochainFunctor R).map (towerDifferentialsMap a.hom b.hom)
  ShortComplex.mk f (Limits.cokernel.π f) (Limits.cokernel.condition f)

end Sheaf

end HodgeAtoms.Stack
