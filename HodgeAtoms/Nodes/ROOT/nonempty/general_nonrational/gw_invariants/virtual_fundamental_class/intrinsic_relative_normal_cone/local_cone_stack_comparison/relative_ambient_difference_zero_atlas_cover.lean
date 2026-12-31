module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add12_atlas_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift.square

public section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

@[blueprint "relative_ambient_difference_zero_atlas_cover"]
theorem relativeAmbientDifferenceZeroAtlasCover
    {S : StackInGroupoids.{0}} {P P' U U' : Scheme.{0}}
    {p : SS P ⟶ S.toSchPseudofunctor} {p' : SS P' ⟶ S.toSchPseudofunctor}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    (a : SmoothAtlas S.toSchPseudofunctor)
    (q : P' ⟶ P)
    (cell : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q).vcomp p) ≅ p')
    (sq : i' ≫ q = h ≫ i) :
    HasRelativeAmbientAtlasCover a i i' h q q cell cell := by
  let hc := relativeAmbientDifferenceAdd12AtlasCover
    (i := 𝟙 P) (i' := 𝟙 P') (h := q) a q q cell cell
      (by simp) (by simp)
      (⟨fun T t => by
        refine ⟨rfl, ?_⟩
        rw [CategoryTheory.eqToHom_refl]
        rw [(p.app (LocallyDiscrete.mk (op T))).toFunctor.map_id]
        exact (Category.id_comp
          ((cell.hom.as.app (LocallyDiscrete.mk (op T))).toNatTrans.app
            (⟨⟨t ≫ 𝟙 P'⟩⟩ : ULift (Discrete (T ⟶ P'))))).symm⟩)
  constructor
  intro z
  obtain ⟨R, V, eV, k, hk, v, ev, hv, W, W', hW, hW', x, x', hx, hx', r, s,
      er, es, r', er', f₀, f₁, hf₀, hf₁, hV, hj, hsquare, hz⟩ := hc.exists_chart (i' z)
  let j := pullback.fst r' i'
  let g := pullback.snd r' i'
  refine ⟨R, V, eV, k, hk, v, ev, hv, W, W', hW, hW', x, x', hx, hx', r, s,
    er, es, r', er', f₁, f₁, hf₁, hf₁, rfl, rfl, ?_, ?_⟩
  · have hfr := relativeAmbientAtlasLift_fst_eq p p' v q cell x x' r s er r' er' f₁ hf₁
    calc
      (g ≫ h) ≫ i = g ≫ (h ≫ i) := by simp only [Category.assoc]
      _ = g ≫ (i' ≫ q) := by rw [← sq]
      _ = (g ≫ i') ≫ q := by simp only [Category.assoc]
      _ = (j ≫ r') ≫ q := by rw [pullback.condition]
      _ = j ≫ (r' ≫ q) := by simp only [Category.assoc]
      _ = j ≫ (f₁ ≫ r) := by rw [← hfr]
      _ = (j ≫ f₁) ≫ r := by simp only [Category.assoc]
  · rw [Scheme.Pullback.range_snd]
    rw [Scheme.Pullback.range_snd] at hz
    simpa using hz

end HodgeAtoms.Stack
