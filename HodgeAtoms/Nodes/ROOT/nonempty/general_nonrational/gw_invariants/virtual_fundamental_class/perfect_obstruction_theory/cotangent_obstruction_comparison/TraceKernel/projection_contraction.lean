module

public import Mathlib.CategoryTheory.Monoidal.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.map_contraction

public section
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "proj(" a "," F "," R "," X "," K ")" =>
  ((a).homEquiv ((R).obj X ⊗ K) (X ⊗ (F).obj K)
    (δ F ((R).obj X) K ≫ tensorHom ((a).counit.app X) (𝟙 ((F).obj K))))

theorem traceKernel_projection_contraction
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
    {T V H : D} {K : C} (e : T ⊗ V ⟶ H) (t : 𝟙_ C ⟶ R.obj V ⊗ K) :
    letI := a.rightAdjointLaxMonoidal
    let u := ε F ≫ F.map t ≫ δ F (R.obj V) K ≫ a.counit.app V ▷ F.obj K
    ((ρ_ (R.obj T)).inv ≫ R.obj T ◁ t ≫ (α_ (R.obj T) (R.obj V) K).inv ≫
      (μ R T V ≫ R.map e) ▷ K) ≫ proj(a,F,R,H,K) =
      R.map ((ρ_ T).inv ≫ T ◁ u ≫ (α_ T V (F.obj K)).inv ≫ e ▷ F.obj K) := by
  let lax := a.rightAdjointLaxMonoidal
  have he : F.map (μ R T V ≫ R.map e) ≫ a.counit.app H =
      δ F (R.obj T) (R.obj V) ≫ F.obj (R.obj T) ◁ a.counit.app V ≫
        a.counit.app T ▷ V ≫ e := by
    change (a.homEquiv _ H).symm (μ R T V ≫ R.map e) = _
    rw [a.rightAdjointLaxMonoidal_μ, ← a.homEquiv_naturality_right,
      Equiv.symm_apply_apply, tensorHom_def']
    simp only [Category.assoc]
  have hm := traceKernel_map_contraction F t (μ R T V ≫ R.map e) (a.counit.app V)
    (a.counit.app H) (a.counit.app T ▷ V ≫ e) he
  dsimp only
  apply (a.homEquiv _ _).symm.injective
  rw [← a.homEquiv_naturality_left, Equiv.symm_apply_apply, tensorHom_id, hm,
    a.homEquiv_counit]
  have hn (Z : D) (f : T ⟶ Z) :
      F.map (R.map f) ≫ a.counit.app Z = a.counit.app T ≫ f := a.counit.naturality f
  rw [hn]
  let c : F.obj (R.obj T) ⟶ T := a.counit.app T
  erw [rightUnitor_inv_naturality_assoc c, ← whisker_exchange_assoc c,
    associator_inv_naturality_left_assoc c, comp_whiskerRight]
  rfl

end HodgeAtoms.Stack
