module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality.api

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

local notation "BaseChanged" p:max h:max => twoFibreProductStack p h

set_option hygiene false in
set_option quotPrecheck false in
local notation "Projection" p:max h:max T:max =>
  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h :
    StackInGroupoids.Hom (BaseChanged p h) (schemeStack T))

set_option hygiene false in
set_option quotPrecheck false in
local notation "DiagonalBase" p:max h:max T:max =>
  twoFibreProductStack (X := BaseChanged p h) (Y := schemeStack T) (Z := BaseChanged p h)
    (Projection p h T) (Projection p h T)

set_option backward.isDefEq.respectTransparency false in
/-- The same trace-kernel recovery computes both pulled BF classes before currying. -/
theorem bfSquareZeroPulledClasses_traceKernel
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T') (hi : Thickening i)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (Projection p h' T'))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (AΔ : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := DiagonalBase p h' T')
      (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) (Projection p h' T')))
    [HasDerivedCategory.{u + 1} (Modules X)]
    [HasDerivedCategory.{u + 1} (Modules (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
    {E : DerivedCategory (Modules X)} (φ : E ⟶ A.cotangentObject hX hS)
    {D Q : Type*} [Category* D] [Category* Q]
    (L : DerivedCategory (Modules X) ⥤ D) (R : D ⥤ Q)
    (W : DerivedCategory (Modules (schemeStack T)) ⥤ Q)
    {N : D} (k : N ⟶ L.obj E) (s : N ⟶ L.obj (A.cotangentObject hX hS))
    (hk : k ≫ L.map φ = s) :
    let G := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
    let K := A.cotangentObject hX hS
    let ops := bfSquareZeroPulledClasses hX hS i hi p hp g h' γ A C B AΔ φ
    let raw := bfSquareZeroPulledClasses hX hS i hi p hp g h' γ A C B AΔ (𝟙 K)
    ∀ e : L ⋙ R ⟶ G ⋙ W,
      ((R.map k ≫ e.app E) ≫ W.map ops.1 = (R.map s ≫ e.app K) ≫ W.map raw.1) ∧
      ∀ x y, (R.map k ≫ e.app E) ≫ W.map (ops.2 x y) =
        (R.map s ≫ e.app K) ≫ W.map (raw.2 x y) := by
  intro G K ops raw e
  have hnat : R.map (L.map φ) ≫ e.app K = e.app E ≫ W.map (G.map φ) :=
    e.naturality φ
  have hcalc : ∀ {J : DerivedCategory (Modules (schemeStack T))} (m : G.obj K ⟶ J),
      (R.map k ≫ e.app E) ≫ W.map (G.map φ ≫ m) =
        (R.map s ≫ e.app K) ≫ W.map m := by
    intro J m
    rw [W.map_comp, Category.assoc, ← Category.assoc (e.app E), ← hnat,
      ← hk, R.map_comp]
    simp only [Category.assoc]
  have hop : ops.1 = G.map φ ≫ raw.1 := by
    dsimp only [ops, raw]
    rw [bfSquareZeroPulledClasses_def, bfSquareZeroPulledClasses_def]
    simp only [G, K, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  have hdiff : ∀ x y, ops.2 x y = G.map φ ≫ raw.2 x y := by
    intro x y
    dsimp only [ops, raw]
    rw [bfSquareZeroPulledClasses_def, bfSquareZeroPulledClasses_def]
    simp only [G, K, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  constructor
  · rw [hop]
    exact hcalc raw.1
  · intro x y
    rw [hdiff]
    exact hcalc (raw.2 x y)

end HodgeAtoms
