module

public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutching_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_octahedron
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api

public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Retaining the middle square, on the matching family the fibre of restriction between shifted source
terms is the pulled-back relative cotangent complex of clutching. -/
theorem bigJFixed_clutching_triangle_middle
    {B : Scheme.{0}} {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (hB : IsAlgebraicStack (schemeStack B))
    (q : St X ⟶ St D) (γ : St D ⟶ St C)
    (s : St C ⟶ St (schemeStack B)) (t : St D ⟶ St (schemeStack B))
    (hγ : γ ≫ s ≅ t) (E : (q ≫ γ) ≫ s = q ≫ t)
    (F : RelativeDmCotangentPresentation ((q ≫ γ) ≫ s))
    (G : RelativeDmCotangentPresentation (q ≫ γ)) (R : RelativeDmCotangentPresentation q)
    (U : StackCotangentTransitivityForComposite (q ≫ γ) s hX hC hB G F)
    (V : StackCotangentTransitivityForComposite q t hX hD hB R (E ▸ F : RelativeDmCotangentPresentation (q ≫ t)))
    (W : StackCotangentTransitivityForComposite q γ hX hD hC R G) :
    let d := relativeDmCotangentChangeBaseMap γ _ W.chartComparison hX hD hC
    ∃ (eF : F.cotangentObject hX hB = (E ▸ F : RelativeDmCotangentPresentation (q ≫ t)).cotangentObject hX hB)
      (r : U.pullback⟦(1 : ℤ)⟧ ⟶ V.pullback⟦(1 : ℤ)⟧)
      (δ : V.pullback⟦(1 : ℤ)⟧ ⟶ W.pullback⟦(1 : ℤ)⟧),
      U.transitivity ≫ r = d ≫ V.transitivity ∧
      r ≫ V.middle = U.middle ≫ (eqToHom eF)⟦(1 : ℤ)⟧' ∧ V.transitivity ≫ δ = W.transitivity ∧
      Triangle.mk (W.first ≫ U.transitivity) r δ ∈ distTriang _ := by
  intro d
  have hw : Triangle.mk W.first d W.transitivity ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    have hw := W.distinguished
    rw [W.middle_eq, W.boundary_eq] at hw
    exact hw
  have hu := U.distinguished
  have hv := V.distinguished
  rw [U.boundary_eq] at hu
  rw [V.boundary_eq] at hv
  let u := U.chartComparison
  let v := V.chartComparison
  let b := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (q ≫ t)
  suffices ∀ (f : St X ⟶ St (schemeStack B)) (e : (q ≫ γ) ≫ s = f)
      (b' : 𝟙 (St X) ≫ f ≅ q ≫ t)
      (v' : RelativeDmCotangentPresentationMap (e ▸ F : RelativeDmCotangentPresentation f) R (𝟙 (St X)) t b')
      (n : V.pullback⟦(1 : ℤ)⟧ ⟶ ((e ▸ F : RelativeDmCotangentPresentation f).cotangentObject hX hB)⟦(1 : ℤ)⟧),
      Triangle.mk V.transitivity n (-(relativeDmCotangentChangeBaseMap t _ v' hX hD hB)⟦(1 : ℤ)⟧') ∈ distTriang _ →
      ∃ (eF : F.cotangentObject hX hB = (e ▸ F : RelativeDmCotangentPresentation f).cotangentObject hX hB)
      (r : U.pullback⟦(1 : ℤ)⟧ ⟶ V.pullback⟦(1 : ℤ)⟧)
        (δ : V.pullback⟦(1 : ℤ)⟧ ⟶ W.pullback⟦(1 : ℤ)⟧),
        U.transitivity ≫ r = d ≫ V.transitivity ∧
        r ≫ n = U.middle ≫ (eqToHom eF)⟦(1 : ℤ)⟧' ∧ V.transitivity ≫ δ = W.transitivity ∧
        Triangle.mk (W.first ≫ U.transitivity) r δ ∈ distTriang _ from
    this _ E b v V.middle hv
  intro f e
  subst f
  intro b' v' n hn
  have hg := bigJFixed_clutching_change hX hC hD hB γ hγ
    (Bicategory.leftUnitor (q ≫ γ)) u v'
  have hd := relativeDmCotangentChangeBaseMap_eq_descent γ _ W.chartComparison hX hD hC
  have eq := (congrArg (relativeDmCotangentChangeBaseMap s _ u hX hC hB ≫ ·) hd).trans hg
  obtain ⟨r, δ, hr, hm, hj, hh⟩ := bigJFixed_source_octahedron eq hu hn hw
  exact ⟨rfl, r, δ, hr, by simpa using hm, hj, hh⟩

/-- On the matching family the fibre of restriction between shifted source
terms is the pulled-back relative cotangent complex of clutching. -/
theorem bigJFixed_clutching_triangle
    {B : Scheme.{0}} {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (hB : IsAlgebraicStack (schemeStack B))
    (q : St X ⟶ St D) (γ : St D ⟶ St C)
    (s : St C ⟶ St (schemeStack B)) (t : St D ⟶ St (schemeStack B))
    (hγ : γ ≫ s ≅ t) (E : (q ≫ γ) ≫ s = q ≫ t)
    (F : RelativeDmCotangentPresentation ((q ≫ γ) ≫ s))
    (G : RelativeDmCotangentPresentation (q ≫ γ)) (R : RelativeDmCotangentPresentation q)
    (U : StackCotangentTransitivityForComposite (q ≫ γ) s hX hC hB G F)
    (V : StackCotangentTransitivityForComposite q t hX hD hB R (E ▸ F : RelativeDmCotangentPresentation (q ≫ t)))
    (W : StackCotangentTransitivityForComposite q γ hX hD hC R G) :
    let d := relativeDmCotangentChangeBaseMap γ _ W.chartComparison hX hD hC
    ∃ (r : U.pullback⟦(1 : ℤ)⟧ ⟶ V.pullback⟦(1 : ℤ)⟧)
      (δ : V.pullback⟦(1 : ℤ)⟧ ⟶ W.pullback⟦(1 : ℤ)⟧),
      U.transitivity ≫ r = d ≫ V.transitivity ∧ V.transitivity ≫ δ = W.transitivity ∧
      Triangle.mk (W.first ≫ U.transitivity) r δ ∈ distTriang _ := by
  obtain ⟨_, r, δ, hr, _, hj, hh⟩ := bigJFixed_clutching_triangle_middle hX hC hD hB q γ s t hγ E F G R U V W
  exact ⟨r, δ, hr, hj, hh⟩

end HodgeAtoms.Stack
