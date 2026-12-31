module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_cell_equations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_triangles_functor
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "A(" q ", " p ", " γ ", " T ", " s ")" =>
  (scalarSectionOnTest q p T s ⋙ ((γ).app ⟨op T⟩).toFunctor)

set_option backward.isDefEq.respectTransparency false in
/-- Faithful linear models satisfying the unit and multiplication comparison equations obey the outer unit triangle. -/
theorem normalSmallOuterTriangle_of_eq
    {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom N X} {b : StackInGroupoids.Hom X (schemeStack Base)}
    {α : actionDomain X N π b ⟶ N.toSchPseudofunctor}
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (nM : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (hNM : nM.Faithful)
    (r : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (nM.obj z).base))
    (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := nM.obj z
      nM.obj ⟨z.base, (A(π, b, α, z.base, s)).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (r z s)).obj y.fiber⟩)
    (u : ∀ T : Scheme.{0}, 𝟭 (N.toSchPseudofunctor.obj ⟨op T⟩) ≅ A(π, b, α, T, 1))
    (hu : normalSmallUnitEquation (π := π) (b := b) (α := α) L nM r c u)
    (a : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)),
      A(π, b, α, T, s * t) ≅ A(π, b, α, T, t) ⋙ A(π, b, α, T, s))
    (ha : normalSmallMulEquation (π := π) (b := b) (α := α) L nM r c a) :
    coherentUnitTriangleOuter X N π b α u a := by
  intro T s z
  have hIN : (ι N.toSchPseudofunctor T).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful T
  have hF : (ι N.toSchPseudofunctor T ⋙ nM).Faithful :=
    @Functor.Faithful.comp _ _ _ _ _ _ (ι N.toSchPseudofunctor T) nM hIN hNM
  obtain ⟨h1, _⟩ := hu.formula ⟨T, z⟩
  exact normalPicard_outerUnitTriangle_of_functor L
    (fun q => A(π, b, α, T, q)) (ι N.toSchPseudofunctor T ⋙ nM) hF
    (fun w q => r ⟨T, w⟩ q) (fun w q => c ⟨T, w⟩ q)
    (u T) (a T) s z h1
    (hu.formula ⟨T, (A(π, b, α, T, s)).obj z⟩)
    (ha.formula ⟨T, z⟩ 1 s)

set_option backward.isDefEq.respectTransparency false in
/-- Faithful linear models satisfying the unit, multiplication, and vertical naturality comparison equations obey the inner unit triangle. -/
theorem normalSmallInnerTriangle_of_eq
    {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom N X} {b : StackInGroupoids.Hom X (schemeStack Base)}
    {α : actionDomain X N π b ⟶ N.toSchPseudofunctor}
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (nM : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (hNM : nM.Faithful)
    (r : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (nM.obj z).base))
    (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := nM.obj z
      nM.obj ⟨z.base, (A(π, b, α, z.base, s)).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (r z s)).obj y.fiber⟩)
    (u : ∀ T : Scheme.{0}, 𝟭 (N.toSchPseudofunctor.obj ⟨op T⟩) ≅ A(π, b, α, T, 1))
    (hu : normalSmallUnitEquation (π := π) (b := b) (α := α) L nM r c u)
    (a : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)),
      A(π, b, α, T, s * t) ≅ A(π, b, α, T, t) ⋙ A(π, b, α, T, s))
    (ha : normalSmallMulEquation (π := π) (b := b) (α := α) L nM r c a)
    (hnat : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
      let uinv : (A(π, b, α, T, 1)).obj z ⟶ z := (u T).inv.app z
      let I := ι N.toSchPseudofunctor T
      ∃ hRes_u : r ⟨T, (A(π, b, α, T, 1)).obj z⟩ s =
          O.obj.map (nM.map (I.map uinv)).base.op (r ⟨T, z⟩ s),
        nM.map (I.map ((A(π, b, α, T, s)).map uinv)) ≫ (c ⟨T, z⟩ s).hom =
          (c ⟨T, (A(π, b, α, T, 1)).obj z⟩ s).hom ≫
            normalPicardScaledArrowFrom L (nM.map (I.map uinv))
              (r ⟨T, z⟩ s) (r ⟨T, (A(π, b, α, T, 1)).obj z⟩ s) hRes_u) :
    coherentUnitTriangleInner X N π b α u a := by
  intro T s z
  have hIN : (ι N.toSchPseudofunctor T).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful T
  have hF : (ι N.toSchPseudofunctor T ⋙ nM).Faithful :=
    @Functor.Faithful.comp _ _ _ _ _ _ (ι N.toSchPseudofunctor T) nM hIN hNM
  exact normalPicard_innerUnitTriangle_of_functor L
    (fun q => A(π, b, α, T, q)) (ι N.toSchPseudofunctor T ⋙ nM) hF
    (fun w q => r ⟨T, w⟩ q) (fun w q => c ⟨T, w⟩ q)
    (u T) (a T) s z
    (hu.formula ⟨T, z⟩)
    (ha.formula ⟨T, z⟩ s 1)
    (hnat T s z)

end HodgeAtoms.Stack
