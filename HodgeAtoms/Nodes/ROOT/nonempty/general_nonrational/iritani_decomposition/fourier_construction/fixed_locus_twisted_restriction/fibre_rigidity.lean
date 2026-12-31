module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_germ
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Fiber
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.ModuleSpecialization.StalkLengths
import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.LocalUniqueness

public section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace HodgeAtoms

/-- A tame periodic endomorphism over the base fixing a scheme fibre
pointwise as a morphism is the identity near each point of the fibre,
including on a nonreduced total space. -/
theorem bigJFixed_fibre_rigidity {X S : Scheme.{0}} (p : X ⟶ S) [IsLocallyNoetherian X]
    (e : X ⟶ X) (he : e ≫ p = p) (s : S) (h : p.fiberι s ≫ e = p.fiberι s)
    (N : ℕ) (period : End.of e ^ N = 1) (y : p.fiber s)
    (unit : IsUnit (N : X.presheaf.stalk (p.fiberι s y))) :
    ∃ U : X.Opens, p.fiberι s y ∈ U ∧ U.ι ≫ e = U.ι := by
  let j := p.fiberι s
  let x := j y
  have hx : e x = x := congrArg (fun a : p.fiber s ⟶ X => a y) h
  let R := X.presheaf.stalk x
  let f : R ⟶ R := (X.presheaf.stalkCongr (Inseparable.of_eq hx.symm)).hom ≫ e.stalkMap x
  have fac : Spec.map f ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ e :=
    bigJFixed_germ_projection e x hx
  have base : p.stalkMap x ≫ f = p.stalkMap x := by
    apply Spec.map_injective
    apply (cancel_mono (S.fromSpecStalk (p x))).mp
    rw [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc,fac,Category.assoc,he]
  have fib : f ≫ j.stalkMap y = j.stalkMap y := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp,Category.assoc,fac,← Category.assoc]
    change (Spec.map (j.stalkMap y) ≫ X.fromSpecStalk (j y)) ≫ e =
      Spec.map (j.stalkMap y) ≫ X.fromSpecStalk (j y)
    rw [Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc,h]
  have idf : f = 𝟙 _ := by
    apply CommRingCat.hom_ext
    have hp : RingHom.ker (j.stalkMap y).hom =
        (maximalIdeal (S.presheaf.stalk (p x))).map (p.stalkMap x).hom :=
      Stacks.Chow.ModuleSpecialization.fiber_stalkMap_ker p s y
    refine bigJFixed_relative_germ (p.stalkMap x).hom (maximalIdeal _) ?_ f.hom
      (fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom base) a) ?_ N unit
      (bigJFixed_germ_iterate (End.of e) x (End.of f) fac N period)
    · rw [← hp]
      exact RingHom.ker_ne_top _
    · intro a
      rw [← hp,RingHom.mem_ker,map_sub,sub_eq_zero]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom fib) a
  obtain ⟨U,hu,eq⟩ := Stacks.AlgebraicGeometry.exists_open_eq_of_stalkMap_eq p p (𝟙 X) e
    (Category.id_comp _) he (p x) x x rfl rfl rfl hx (by
      rw [Scheme.Hom.stalkMap_id]
      exact idf.symm) (Or.inr (Or.inr (Or.inl inferInstance)))
  exact ⟨U,hu,eq.symm.trans (Category.comp_id _)⟩

end HodgeAtoms
