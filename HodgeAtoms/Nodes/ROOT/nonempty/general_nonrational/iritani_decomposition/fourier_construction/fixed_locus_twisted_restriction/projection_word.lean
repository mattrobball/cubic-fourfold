module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_extend
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "Poly(" X ")" => Polynomial (OrdinaryCohomologyRing X ℂ)
local notation "pb(" f ")" => (ordinaryCohomologyPullback ℂ f).toRingHom

/-- Restricting the power to the occupied slots identifies the diagonal
dual insertions with the central evaluation word, including the free slots. -/
theorem bigJFixed_projection_word (F : Over (Spec (CommRingCat.of ℂ)))
    {n s : ℕ} (u : Fin n ↪ Fin s)
    (b : schemePower F s ⟶ schemePower F n)
    (hb : ∀ i, b.left ≫ WidePullback.π (fun _ : Fin n => F.hom) i =
      WidePullback.π (fun _ : Fin s => F.hom) (u i))
    {Y : Type} [TopologicalSpace Y] (g : C(Y,ComplexPoint (schemePower F s)))
    {I : Type} (dual : I → OrdinaryCohomologyRing (ComplexPoint F) ℂ)
    (src : Fin s → Poly(ComplexPoint F)) (r : Fin n → I) :
    let π := fun k (i : Fin k) => (Over.homMk (WidePullback.π (fun _ : Fin k => F.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F k ⟶ F)
    let c := fun i => (schemePowerProjTop F s i).hom.comp g
    let free := fun i => (src i).map pb((schemePowerProjTop F s i).hom)
    let G := Polynomial.mapRingHom pb(g)
    let δ := fun i j => G (Polynomial.C (ordinaryCohomologyPullback ℂ
      (complexAnalytification.map b).hom (ordinaryCohomologyPullback ℂ
        (complexAnalytification.map (π n i)).hom (dual j))))
    Function.extend u
      (fun j : Fin n => Option.elim (getElem? (List.ofFn r) j.val) (0 : Poly(Y)) (fun i =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (c (u j)) (dual i))))
      (fun i => (src i).map pb(c i)) =
    Function.extend u (fun i => δ i (r i)) (fun j => G (free j)) := by
  intro π c free G δ
  funext i
  by_cases hi : ∃ j, u j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [u.injective.extend_apply, u.injective.extend_apply]
    have hj : (List.ofFn r)[j.val]? = some (r j) := by simp
    have e : b ≫ π n j = π s (u j) := Over.OverMorphism.ext (hb j)
    have ec : c (u j) = ((complexAnalytification.map (π n j)).hom.comp
        (complexAnalytification.map b).hom).comp g := by
      change (complexAnalytification.map (π s (u j))).hom.comp g = _
      rw [← e, Functor.map_comp]
      rfl
    rw [hj]
    change Polynomial.C (ordinaryCohomologyPullback ℂ (c (u j)) (dual (r j))) =
      Polynomial.map pb(g) (Polynomial.C _)
    refine Eq.trans ?_ (Polynomial.map_C pb(g)).symm
    apply congrArg Polynomial.C
    rw [ec]
    exact (ordinaryCohomologyPullback_comp g _ _).trans (congrArg
      (ordinaryCohomologyPullback ℂ g) (ordinaryCohomologyPullback_comp _ _ _))
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
    have e : pb(c i) = pb(g).comp pb((schemePowerProjTop F s i).hom) :=
      RingHom.ext fun a => ordinaryCohomologyPullback_comp g _ a
    change _ = Polynomial.map pb(g) (free i)
    unfold free
    rw [e,Polynomial.map_map]
end HodgeAtoms
