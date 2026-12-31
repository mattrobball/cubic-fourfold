module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_germ
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Fiber
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.SmoothPullback
import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.LocalUniqueness

public section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace HodgeAtoms
open CategoryTheory.Limits

/-- If a periodic symmetry acts trivially on one local germ after
closed base change, it is trivial near the corresponding point upstairs
when its period is invertible there. -/
theorem bigJFixed_fibre_near {X S T : Scheme.{0}} (p : X ⟶ S) [IsLocallyNoetherian X]
    (e : X ⟶ X) (he : e ≫ p = p) (v : T ⟶ S) [IsClosedImmersion v]
    (N : ℕ) (period : End.of e ^ N = 1) (y : (pullback p v).carrier)
    (unit : IsUnit (N : X.presheaf.stalk (pullback.fst p v y))) :
    let j := pullback.fst p v
    let l := (pullback p v).fromSpecStalk y
    l ≫ j ≫ e = l ≫ j →
    ∃ U : X.Opens, j y ∈ U ∧ U.ι ≫ e = U.ι := by
  intro j l h
  let x := j y
  have hx : e x = x := by
    have t := congrArg (fun a : Spec ((pullback p v).presheaf.stalk y) ⟶ X =>
      a (closedPoint ((pullback p v).presheaf.stalk y))) h
    change e (j (l (closedPoint _))) = j (l (closedPoint _)) at t
    unfold l at t
    rwa [Scheme.fromSpecStalk_closedPoint] at t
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
    rw [Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc]
    exact h
  have idf : f = 𝟙 _ := by
    apply CommRingCat.hom_ext
    obtain ⟨J,hJ⟩ : ∃ J : Ideal (S.presheaf.stalk (p x)),
        RingHom.ker (j.stalkMap y).hom = J.map (p.stalkMap x).hom :=
      ⟨_,Stacks.AlgebraicGeometry.ker_stalkMap_pullback_fst p v y⟩
    refine bigJFixed_relative_germ (p.stalkMap x).hom J ?_ f.hom
      (fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom base) a) ?_ N unit
      (bigJFixed_germ_iterate (End.of e) x (End.of f) fac N period)
    · rw [← hJ]
      exact RingHom.ker_ne_top _
    · intro a
      rw [← hJ,RingHom.mem_ker,map_sub,sub_eq_zero]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom fib) a
  obtain ⟨U,hu,eq⟩ := Stacks.AlgebraicGeometry.exists_open_eq_of_stalkMap_eq p p (𝟙 X) e
    (Category.id_comp _) he (p x) x x rfl rfl rfl hx (by
      rw [Scheme.Hom.stalkMap_id]
      exact idf.symm) (Or.inr (Or.inr (Or.inl inferInstance)))
  exact ⟨U,hu,eq.symm.trans (Category.comp_id _)⟩

end HodgeAtoms
