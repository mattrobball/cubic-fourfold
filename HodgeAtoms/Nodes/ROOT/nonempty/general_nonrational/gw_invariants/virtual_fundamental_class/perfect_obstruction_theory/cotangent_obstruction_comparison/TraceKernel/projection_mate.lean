module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_components

public section
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
namespace HodgeAtoms.Stack

/-- The projection map for the transported counit factors through base change. -/
theorem traceKernel_projection_mate
    {C D T L : Type*} [Category* C] [Category* D] [Category* T] [Category* L]
    [MonoidalCategory T] [MonoidalCategory L]
    {F : C ⥤ D} {G : C ⥤ T} {P : D ⥤ L} {Q : T ⥤ L} [Q.Monoidal]
    {R : D ⥤ C} {S : L ⥤ T} (a : F ⊣ R) (c : Q ⊣ S)
    (e : TwoSquare G F Q P) (V : D) (K : T) :
    c.homEquiv (G.obj (R.obj V) ⊗ K) (P.obj V ⊗ Q.obj K)
        (δ Q (G.obj (R.obj V)) K ≫ (e.app (R.obj V) ≫ P.map (a.counit.app V)) ▷ Q.obj K) =
      (mateEquiv a c e).app V ▷ K ≫
        c.homEquiv (S.obj (P.obj V) ⊗ K) (P.obj V ⊗ Q.obj K)
          (δ Q (S.obj (P.obj V)) K ≫ c.counit.app (P.obj V) ▷ Q.obj K) := by
  rw [← map_mateEquiv_app_counit a c e V, comp_whiskerRight,
    ← Category.assoc, δ_natural_left, Category.assoc, c.homEquiv_naturality_left]
  rfl

end HodgeAtoms.Stack
