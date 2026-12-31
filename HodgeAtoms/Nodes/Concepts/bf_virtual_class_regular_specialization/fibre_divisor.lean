module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generic_fibre
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.residue_divisor

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open scoped Classical
open _root_.AlgebraicGeometry IntegralSubstack Order HodgeAtoms.Chow.FirstChernCapCommute

/-- Rewrite the contribution on a reduced atlas support as a sum of
principal cycles of the point closures in the atlas itself. -/
theorem regularSpecialization_fibreDivisor {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    (ξ : StackPoints X.X) {U : Scheme.{0}} [IsNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t) (x : U) :
    let E := {x : U // StackPoints.ofScheme t x = ξ}
    let V := reducedClosedSubscheme (ordAtlasSupport ξ t)
    let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ t)
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
    letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
    letI : ∀ y : U, IsLocallyNoetherian (cycleComponent U y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U y)
    ∀ s : ∀ y : E, (U.residueField y.val)ˣ,
      (∑ᶠ y : genericPoints V,
        let u := if h : StackPoints.ofScheme t (i y.val) = ξ then s ⟨i y.val, h⟩ else 1
        let r := Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
          (i.residueFieldMap y.val).hom.toMonoidHom) u
        AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
          (AlgebraicCycle.div r) x) =
      ∑ᶠ y : E, AlgebraicCycle.map (cycleComponentι U y.val) height height
        (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv y.val).toMonoidHom (s y))) x := by
  intro E V i s
  let _ : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨e, he⟩ := regularSpecialization_genericFibre X hX ξ t ht hts
  rw [← finsum_comp_equiv e]
  apply finsum_congr
  intro y
  have hy := regularSpecialization_genericSupport X hX ξ t ht hts y
  have eq : e y = (⟨i y.val, hy⟩ : E) := Subtype.ext (he y)
  rw [eq, dite_eq_left hy]
  have h := regularSpecialization_residueDivisor (𝟙 U) i y.val
    (cycleComponentι U ((𝟙 U : U ⟶ U) (i y.val))) (Category.comp_id _) (s ⟨i y.val, hy⟩)
  simp only [Scheme.residueFieldMap_id] at h
  exact congrArg (fun c => c x) h.symm

end HodgeAtoms.Stack
