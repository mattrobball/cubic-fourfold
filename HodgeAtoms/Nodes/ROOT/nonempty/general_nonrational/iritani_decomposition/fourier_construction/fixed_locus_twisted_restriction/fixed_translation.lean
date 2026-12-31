module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.output_fixed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_point

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms

open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

/-- A fixed test map remains unchanged under the stable map target translation. -/
theorem bigJFixed_fixed_translation {S : Scheme.{0}} (T : Grp (Over S)) (Y Q : Over S)
    [ModObj T.X Y] (g : Over.mk (𝟙 S) ⟶ T.X) (f : Q ⟶ Y)
    (hf : f ∈ (fixedPointFunctor T.X Y).obj (op Q))
    (m : Q.left ⟶ pullback Y.hom (𝟙 S)) (h₁ : m ≫ pullback.fst _ _ = f.left)
    (h₂ : m ≫ pullback.snd _ _ = Q.hom) :
    m ≫ ((TargetPresheafAction.ofModObj T Y).act (Over.mk (𝟙 S)) g).hom = m := by
  let v : Q ⟶ Over.mk (𝟙 S) := Over.homMk Q.hom (Category.comp_id _)
  have hpoint := schemeTargetAction_point T Y (Over.mk (𝟙 S)) g m v f h₂ h₁
  have hsmul : (v ≫ g) • f = f := by
    change MonoidalCategory.whiskerLeft T.X f ≫ ModObj.smul (M := T.X) (X := Y) =
      snd T.X Q ≫ f at hf
    have h := congrArg
      (fun a => CartesianMonoidalCategory.lift (v ≫ g) (𝟙 Q) ≫ a) hf
    rw [CartesianMonoidalCategory.lift_whiskerLeft_assoc,
      CartesianMonoidalCategory.lift_snd_assoc] at h
    simp only [Category.id_comp] at h
    rw [CategoryTheory.Hom.smul_def]
    exact h
  refine (cancel_mono (pullback.fst Y.hom (𝟙 S))).mp ?_
  rw [Category.assoc,
    show m ≫ ((TargetPresheafAction.ofModObj T Y).act (Over.mk (𝟙 S)) g).hom ≫
        pullback.fst Y.hom (𝟙 S) = ((v ≫ g) • f).left from hpoint, hsmul]
  exact h₁.symm

end HodgeAtoms
