module
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child1
import all HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child1
import TauCeti.Geometry.Manifold.Sheaf.Smooth.Restrict
public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The inclusion sends the sheafification image of an integer on an open set to the corresponding
constant smooth function. -/
theorem smoothIntegerInclusion_hom_app_toSheafify (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (U : Opens M) (k : ℤ) :
    ((smoothIntegerInclusion d M).hom.app (op U))
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of ℤ))).app (op U) k) =
        Additive.ofMul (ContMDiffMap.const (k : ℂ)) := by
  let J := Opens.grothendieckTopology (TopCat.of M)
  let P := (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
  let F := smoothSheafAddCommGroup (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ
  let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of M))) := Limits.terminalIsTerminal
  let adj := constantSheafAdj J AddCommGrpCat hT
  let g : AddCommGrpCat.of ℤ ⟶
      ((CategoryTheory.sheafSections J AddCommGrpCat).obj
        (op (⊤_ (Opens (TopCat.of M))))).obj F :=
    AddCommGrpCat.ofHom
      { toFun := fun k => Additive.ofMul (ContMDiffMap.const (k : ℂ))
        map_zero' := ContMDiffMap.ext fun _ => by
          change ((0 : ℤ) : ℂ) = 0
          exact Int.cast_zero
        map_add' := fun a b => ContMDiffMap.ext fun _ => by
          change ((a + b : ℤ) : ℂ) = (a : ℂ) + (b : ℂ)
          exact Int.cast_add a b }
  let Q := (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj
    (((CategoryTheory.sheafSections J AddCommGrpCat).obj
      (op (⊤_ (Opens (TopCat.of M))))).obj F)
  let η : P ⟶ Q := (Functor.const (Opens (TopCat.of M))ᵒᵖ).map g
  let δ : Q ⟶ F.obj := (CategoryTheory.constantPresheafAdj AddCommGrpCat hT).counit.app F.obj
  change ((adj.homEquiv (AddCommGrpCat.of ℤ) F).symm g).hom.app (op U)
      ((CategoryTheory.toSheafify J P).app (op U) k) =
    Additive.ofMul (ContMDiffMap.const (k : ℂ))
  rw [CategoryTheory.Adjunction.homEquiv_counit]
  rw [CategoryTheory.constantSheafAdj_counit_app]
  change ((CategoryTheory.sheafifyMap J η ≫
      CategoryTheory.sheafifyLift J δ F.property).app (op U))
      ((CategoryTheory.toSheafify J P).app (op U) k) = _
  change ((CategoryTheory.toSheafify J P ≫ CategoryTheory.sheafifyMap J η ≫
      CategoryTheory.sheafifyLift J δ F.property).app (op U)) k = _
  rw [← CategoryTheory.toSheafify_naturality_assoc]
  rw [CategoryTheory.toSheafify_sheafifyLift]
  simp [η, δ, CategoryTheory.constantPresheafAdj, g]
  change ConcreteCategory.hom
      ((smoothSheafAddCommGroup (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ).obj.map
        (hT.from U).op)
      (Additive.ofMul (ContMDiffMap.const (k : ℂ))) = _
  rfl

end HodgeAtoms
