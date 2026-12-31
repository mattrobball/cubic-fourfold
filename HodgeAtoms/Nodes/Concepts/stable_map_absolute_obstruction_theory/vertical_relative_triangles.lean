module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_cotangent_base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_cotangent_triangle
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le

public section
namespace HodgeAtoms.Stack
open CategoryTheory Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
set_option backward.isDefEq.respectTransparency false

/-- The vector bundle triangle of relative obstruction theories induces
the matching cotangent triangle for a smooth representable base map. -/
theorem verticalRelativeTriangles {M B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {p : St[M] ⟶ St[B]} {q : St[M] ⟶ St[C]} (i : St[C] ⟶ St[B])
    (e : 𝟙 St[M] ≫ p ≅ q ≫ i)
    (E : RelativePerfectObstructionTheory p hM hB)
    (F : RelativePerfectObstructionTheory q hM hC)
    (hi : IsRepresentableWith (HoldsViaSome @Smooth) i)
    (V : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing St[M]))) :
    let K := (DerivedCategory.singleFunctor _ 0).obj V
    let m := (dmDerivedPullbackIdentityIso M hM).inv.app (E.presentation.cotangentObject hM hB) ≫
      (RelativeDmCotangentDescent hM hM hB hC p q (𝟙 _) i e E.presentation F.presentation).val
    ∀ (k : K ⟶ DerivedCategory.Q.obj E.resolution)
      (u : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj F.resolution)
      (w : DerivedCategory.Q.obj F.resolution ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk k u w ∈ distTriang _ →
      IsIso ((DerivedCategory.homologyFunctor _ (-1)).map u) →
      u ≫ F.morphism = E.morphism ≫ m →
      ∃ d : F.presentation.cotangentObject hM hC ⟶ K⟦(1 : ℤ)⟧,
        Triangle.mk (k ≫ E.morphism) m d ∈ distTriang _ ∧ F.morphism ≫ d = w := by
  intro K m k u w ht hu sq
  obtain ⟨Z,hZ,a,b,hb⟩ := verticalRelativeCotangentTriangle hM hB hC i e
    E.presentation F.presentation hi
  have iso {Y : StackInGroupoids.{0}} {r : St[M] ⟶ St[Y]} {hY : IsAlgebraicStack Y}
      (P : RelativePerfectObstructionTheory r hM hY) :
      ∀ n ≥ 0, IsIso ((DerivedCategory.homologyFunctor _ n).map P.morphism) := by
    intro n hn
    rcases hn.eq_or_lt with rfl | hn
    · exact P.isoH0
    have := P.boundedAbove
    have := relativeDmCotangent_isLE P.presentation hM hY
    exact (DerivedCategory.isZero_of_isLE (DerivedCategory.Q.obj P.resolution) 0 n hn).isIso
      (DerivedCategory.isZero_of_isLE (P.presentation.cotangentObject hM hY) 0 n hn) _
  exact verticalCotangentTriangleOfSquare ht hb sq (by unfold K; infer_instance)
    (by unfold K; infer_instance) hZ (iso E) (iso F) F.epiHMinus1 inferInstance

end HodgeAtoms.Stack
