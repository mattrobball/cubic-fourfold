module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_dual_values
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_dual
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Classical
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A common vector over a field yields one evaluation map for all charts through
the common refinement. Its values on the transported dual sections are the coordinates
of the original affine point in the field. -/
theorem coneSpecialization_fieldValues {X : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule X)
    {K : Type} [Field K] (o : X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    {z : X.toSchPseudofunctor.CoGrothendieck}
    (n : (⟨Spec (.of K), o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ z)
    (y : L.carrier.val.obj (op (⟨Spec (.of K), o⟩ : X.toSchPseudofunctor.CoGrothendieck)))
    {A : Type} [CommRing A] (ρ : A →+* Γ(z.base, ⊤)) (a : A →+* K)
    (ha : ∀ t, (Scheme.ΓSpecIso (.of K)).hom (n.base.appTop (ρ t)) = a t)
    {D : Type*} [AddCommGroup D] [Module A D] (l : D →ₛₗ[ρ] Γ((L.pullback z).dual.obj, ⊤)) :
    ∃ v : D →ₛₗ[a] K,
      ∀ {u : X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ u)
        {ι : Type} [Fintype ι] (b : ι → L.carrier.val.obj (op u))
        {R : CommRingCat.{0}} (g : Spec (.of K) ⟶ Spec R) (r : ι → R),
        y = ∑ i, g.appTop ((Scheme.ΓSpecIso R).inv (r i)) •
          (show L.carrier.val.obj (op (⟨Spec (.of K), o⟩ : X.toSchPseudofunctor.CoGrothendieck)) from L.carrier.val.map (n ≫ f).op (b i)) →
        ∀ (i : ι) (θ : Γ((L.pullback u).dual.obj, ⊤)) (t : D),
          (∀ j,
            let s := ((Scheme.Modules.pullbackId u.base).hom.app (L.pullback u).obj).app ⊤
              ((L.pullbackIso u).hom.app (op (Over.mk (𝟙 u))) (b j))
            (verticalEvaluation (L.pullback u) s).app ⊤ θ =
              if i = j then (1 : Γ(u.base, ⊤)) else 0) →
          l t = (dualPullbackIsoOfIso f.base _ _ (stackFiniteLocallyFree_trans L f)).hom.app ⊤
            (f.base.pullbackSections (L.pullback u).dual.obj ⊤ θ) →
          v t = (Spec.preimage g).hom (r i) := by
  obtain ⟨v, hv⟩ := coneSpecialization_chartDualValues L n y
    (Scheme.ΓSpecIso (.of K)).hom.hom ρ a ha l
  refine ⟨v, ?_⟩
  intro u f ι _ b R g r hy i θ t hd ht
  refine (hv (fun j => L.carrier.val.map f.op (b j))
    (fun j => g.appTop ((Scheme.ΓSpecIso R).inv (r j))) ?_ i t ?_).trans ?_
  · rw [hy]
    apply Finset.sum_congr rfl
    intro j _
    rw [op_comp, L.carrier.val.map_comp]
    rfl
  · intro j s
    rw [ht]
    refine (coneSpecialization_axisDual L f θ (b j)).trans ?_
    rw [hd]
    split
    · exact map_one f.base.appTop.hom
    · exact map_zero f.base.appTop.hom
  · have h := Stacks.Hilbert.Chart.SpecMap_appTop_apply (Spec.preimage g) (r i)
    rw [Spec.map_preimage] at h
    change (Scheme.ΓSpecIso (.of K)).hom (g.appTop ((Scheme.ΓSpecIso R).inv (r i))) = _
    rw [h]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id _

end HodgeAtoms.Stack
