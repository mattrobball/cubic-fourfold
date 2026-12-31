module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fibre_divisor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.support_height

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open scoped Classical
open _root_.AlgebraicGeometry IntegralSubstack Order HodgeAtoms.Chow.FirstChernCapCommute

/-- At consecutive stack heights, compute the coefficient everywhere
on the atlas as the sum over the fibre, including off the support. -/
theorem regularSpecialization_atlasCoefficient {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    (ξ : StackPoints X.X) {U : Scheme.{0}} [IsNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t) (d : ℕ)
    (hξ : @height _ (specializationPreorder (StackPoints X.X)) ξ = d + 1) :
    let E := {x : U // StackPoints.ofScheme t x = ξ}
    let V := reducedClosedSubscheme (ordAtlasSupport ξ t)
    let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ t)
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
    letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
    letI : ∀ y : U, IsLocallyNoetherian (cycleComponent U y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U y)
    ∀ s : ∀ y : E, (U.residueField y.val)ˣ,
      ∀ D : U → ℤ, (∀ z : V, coheight z = 1 → D (i z) = ∑ᶠ y : genericPoints V,
        let u := if h : StackPoints.ofScheme t (i y.val) = ξ then s ⟨i y.val, h⟩ else 1
        let r := Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
          (i.residueFieldMap y.val).hom.toMonoidHom) u
        AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
          (AlgebraicCycle.div r) (i z)) →
      (∀ x : U, D x ≠ 0 → ∃ z : V, i z = x ∧ coheight z = 1) →
      ∀ x : U, @height _ (specializationPreorder (StackPoints X.X))
        (StackPoints.ofScheme t x) = d → D x =
      ∑ᶠ y : E, AlgebraicCycle.map (cycleComponentι U y.val) height height
        (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv y.val).toMonoidHom (s y))) x := by
  intro E V i s D hD hS x hx
  rw [← regularSpecialization_fibreDivisor X hX ξ t ht hts x s]
  by_cases h : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := h
    exact hD z (regularSpecialization_supportHeight X hX ξ t ht hts d hξ z hx)
  · have hd : D x = 0 := by
      by_contra hn
      obtain ⟨z, hz, _⟩ := hS x hn
      exact h ⟨z, hz⟩
    rw [hd]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro y
    apply AlgebraicCycle.map_apply_eq_zero_of_notMem_range
    rintro ⟨w, hw⟩
    exact h ⟨cycleComponentι V y.val w, hw⟩

end HodgeAtoms.Stack
