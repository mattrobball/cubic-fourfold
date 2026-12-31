module

public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutching_triangle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_comparison

public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Complete the two source triangles with their middle square while retaining the prescribed clutching comparison. -/
theorem bigJFixed_prescribed_triangle_middle
    {B : Scheme.{0}} {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (hB : IsAlgebraicStack (schemeStack B))
    (q : St X ⟶ St D) (γ : St D ⟶ St C)
    (s : St C ⟶ St (schemeStack B)) (t : St D ⟶ St (schemeStack B))
    (E : (q ≫ γ) ≫ s = q ≫ t)
    (F : RelativeDmCotangentPresentation ((q ≫ γ) ≫ s))
    (G : RelativeDmCotangentPresentation (q ≫ γ))
    (U : StackCotangentTransitivityForComposite (q ≫ γ) s hX hC hB G F)
    (R' : RelativeDmCotangentPresentation q)
    (W : StackCotangentTransitivityForComposite q γ hX hD hC R' G)
    (hF : F.base = schemeStackSmoothAtlas B) (hγ : γ ≫ s ≅ t) :
    ∃ (V : StackCotangentTransitivityForComposite q t hX hD hB R'
      (E ▸ F : RelativeDmCotangentPresentation (q ≫ t))),
      let d := relativeDmCotangentChangeBaseMap γ _ W.chartComparison hX hD hC
      ∃ (eF : F.cotangentObject hX hB = (E ▸ F : RelativeDmCotangentPresentation (q ≫ t)).cotangentObject hX hB)
      (r : U.pullback⟦(1 : ℤ)⟧ ⟶ V.pullback⟦(1 : ℤ)⟧)
        (δ : V.pullback⟦(1 : ℤ)⟧ ⟶ W.pullback⟦(1 : ℤ)⟧),
        U.transitivity ≫ r = d ≫ V.transitivity ∧
      r ≫ V.middle = U.middle ≫ (eqToHom eF)⟦(1 : ℤ)⟧' ∧ V.transitivity ≫ δ = W.transitivity ∧
        Triangle.mk (W.first ≫ U.transitivity) r δ ∈ distTriang _ := by
  let l := W.chartComparison.sourceMap
  let m := U.chartComparison.sourceMap
  have z : ofPresheafHom (yoneda.map (l ≫ m)) ≫ F.source.map ≅ R'.source.map := by
    rw [Functor.map_comp]
    let d : ofPresheafHom (yoneda.map l ≫ yoneda.map m) ≅
        ofPresheafHom (yoneda.map l) ≫ ofPresheafHom (yoneda.map m) :=
      Pseudofunctor.ofPresheafMapComp (yoneda.map l) (yoneda.map m)
    exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d F.source.map ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _
        (U.chartComparison.sourceComm ≪≫ Bicategory.rightUnitor _) ≪≫
      W.chartComparison.sourceComm ≪≫ Bicategory.rightUnitor _
  let A := (E ▸ F : RelativeDmCotangentPresentation (q ≫ t))
  have ha : A.base = schemeStackSmoothAtlas B := by
    exact (show ∀ (f : St X ⟶ St (schemeStack B)) (e : (q ≫ γ) ≫ s = f),
      (e ▸ F : RelativeDmCotangentPresentation f).base = schemeStackSmoothAtlas B from
        by rintro _ rfl; exact hF) _ E
  have hz : ∃ l : R'.source.U ⟶ A.source.U,
      Nonempty (ofPresheafHom (yoneda.map l) ≫ A.source.map ≅ R'.source.map) := by
    suffices ∀ (f : St X ⟶ St (schemeStack B)) (e : (q ≫ γ) ≫ s = f),
        let A' := (e ▸ F : RelativeDmCotangentPresentation f)
        ∃ l : R'.source.U ⟶ A'.source.U,
          Nonempty (ofPresheafHom (yoneda.map l) ≫ A'.source.map ≅ R'.source.map) from this _ E
    rintro _ rfl
    exact ⟨_,⟨z⟩⟩
  obtain ⟨l',⟨z'⟩⟩ := hz
  obtain ⟨V⟩ := exists_presentationMap_to_scheme q t R' A ha l' z'
  obtain ⟨T⟩ := stackCotangentTransitivity_of_lift hX hD hB R' A V
    (isSmoothAtlasLift_schemeStack t A.base R'.base ha V.baseMap V.baseComm)
  exact ⟨T, bigJFixed_clutching_triangle_middle hX hC hD hB q γ s t hγ E F G R' U T W⟩

/-- Complete the two source triangles while retaining the prescribed clutching comparison. -/
theorem bigJFixed_prescribed_triangle
    {B : Scheme.{0}} {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (hB : IsAlgebraicStack (schemeStack B))
    (q : St X ⟶ St D) (γ : St D ⟶ St C)
    (s : St C ⟶ St (schemeStack B)) (t : St D ⟶ St (schemeStack B))
    (E : (q ≫ γ) ≫ s = q ≫ t)
    (F : RelativeDmCotangentPresentation ((q ≫ γ) ≫ s))
    (G : RelativeDmCotangentPresentation (q ≫ γ))
    (U : StackCotangentTransitivityForComposite (q ≫ γ) s hX hC hB G F)
    (R' : RelativeDmCotangentPresentation q)
    (W : StackCotangentTransitivityForComposite q γ hX hD hC R' G)
    (hF : F.base = schemeStackSmoothAtlas B) (hγ : γ ≫ s ≅ t) :
    ∃ (V : StackCotangentTransitivityForComposite q t hX hD hB R'
      (E ▸ F : RelativeDmCotangentPresentation (q ≫ t))),
      let d := relativeDmCotangentChangeBaseMap γ _ W.chartComparison hX hD hC
      ∃ (r : U.pullback⟦(1 : ℤ)⟧ ⟶ V.pullback⟦(1 : ℤ)⟧)
        (δ : V.pullback⟦(1 : ℤ)⟧ ⟶ W.pullback⟦(1 : ℤ)⟧),
        U.transitivity ≫ r = d ≫ V.transitivity ∧ V.transitivity ≫ δ = W.transitivity ∧
        Triangle.mk (W.first ≫ U.transitivity) r δ ∈ distTriang _ := by
  obtain ⟨V, _, r, δ, hr, _, hj, hh⟩ := bigJFixed_prescribed_triangle_middle hX hC hD hB q γ s t E F G U R' W hF hγ
  exact ⟨V, r, δ, hr, hj, hh⟩

end HodgeAtoms.Stack
