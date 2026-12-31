module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (Pseudofunctor.StrongTrans.app g (.mk (op T))).toFunctor.obj
    (ULift.up (Discrete.mk (𝟙 T)))

/-- The direct test obstruction of the lifting square vanishes if and only if
the lifting square admits a lift. -/
@[blueprint "HodgeAtoms.Stack.affineObstruction_test_zero_iff"]
theorem affineObstruction_test_zero_iff
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : IsSquareZeroThickening i)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    (C₀ : RelativeDmCotangentPresentation
      (X := schemeStack T) (S := S) (g ≫ p))
    (B : RelativeDmCotangentPresentation
      (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (twoFibreProductStack p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    squareZeroObstructionClass hX.isAlgebraicStack hS i hi p g h' γ A C₀ B = 0 ↔
      Nonempty (squareZeroLiftCategory i p (TestPoint g T) (TestPoint h' T')
        (squareZeroFibreComparison i p g h' γ)) := by
  obtain ⟨e, he⟩ := squareZeroBaseChangedObstruction_paste_dm
    (X := X) (S := S) hX hS (T := T) (T' := T') i hi p hp g h' γ A C C₀ B
  have hcanon :
      squareZeroObstructionClass hX.isAlgebraicStack hS i hi p g h' γ A C₀ B = 0 ↔
        squareZeroBaseChangedObstruction hX.isAlgebraicStack hS i hi p hp g h' γ A C B = 0 := by
    constructor
    · intro h0
      rw [he, h0, Limits.comp_zero]
    · intro h0
      have h1 := congrArg (fun z => e.inv ≫ z) h0
      rw [he] at h1
      simpa only [← Category.assoc, e.inv_hom_id, Category.id_comp, Limits.comp_zero] using h1
  have hbase :
      squareZeroBaseChangedObstruction hX.isAlgebraicStack hS i hi p hp g h' γ A C B = 0 ↔
        Nonempty (isomorphismClasses.obj
          (squareZeroLiftCategory i p (TestPoint g T) (TestPoint h' T')
            (squareZeroFibreComparison i p g h' γ))) := by
    exact squareZeroBaseChangedObstruction_eq_zero_iff
      (hX := hX.isAlgebraicStack) (hS := hS) (i := i) (hi := hi)
      (p := p) (hp := hp) (g := g) (h' := h') (γ := γ)
      (A := A) (C := C) (B := B)
  rw [hcanon, hbase]
  constructor
  · rintro ⟨q⟩
    exact ⟨Quotient.out q⟩
  · rintro ⟨x⟩
    exact ⟨Quotient.mk (isIsomorphicSetoid _) x⟩

end HodgeAtoms.Stack
