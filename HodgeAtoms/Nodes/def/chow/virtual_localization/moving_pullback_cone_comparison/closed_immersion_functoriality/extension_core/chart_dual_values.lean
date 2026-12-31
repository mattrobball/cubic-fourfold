module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_values
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_evaluation
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Classical
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The vector at a point gives a functional on the chart dual. It extracts the
coefficients for every dual frame after restriction and change of scalars. -/
theorem coneSpecialization_chartDualValues {X : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule X)
    {x u : X.toSchPseudofunctor.CoGrothendieck} (n : x ⟶ u)
    (y : L.carrier.val.obj (op x))
    {A K : Type} [CommRing A] [CommRing K] (k : Γ(x.base, ⊤) →+* K)
    (ρ : A →+* Γ(u.base, ⊤)) (a : A →+* K) (ha : ∀ z, k (n.base.appTop (ρ z)) = a z)
    {D : Type*} [AddCommGroup D] [Module A D]
    (l : D →ₛₗ[ρ] Γ((L.pullback u).dual.obj, ⊤)) :
    ∃ v : D →ₛₗ[a] K,
      ∀ {ι : Type} [Fintype ι] (b : ι → L.carrier.val.obj (op u)) (r : ι → Γ(x.base, ⊤)),
        y = ∑ i, r i • (show L.carrier.val.obj (op x) from L.carrier.val.map n.op (b i)) →
        ∀ (i : ι) (t : D),
          (∀ j,
            let s := ((Scheme.Modules.pullbackId u.base).hom.app (L.pullback u).obj).app ⊤
              ((L.pullbackIso u).hom.app (op (Over.mk (𝟙 u))) (b j))
            (verticalEvaluation (L.pullback u) s).app ⊤ (l t) =
              if i = j then (1 : Γ(u.base, ⊤)) else 0) →
          v t = k (r i) := by
  let V := L.pullback u
  let W := L.pullback x
  let e := stackFiniteLocallyFree_trans L n
  let p := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj n.base V).symm ≫ e.hom.hom
  let F : L.carrier.val.obj (op x) →ₗ[Γ(x.base, ⊤)] Γ(W.obj, ⊤) :=
    { toFun := fun z => p.app ⊤ (((L.pullbackIso u).hom.app (op (Over.mk n))).hom z)
      map_add' := fun z w => by rw [map_add, map_add]
      map_smul' := fun a z => by
        rw [map_smul, Scheme.Modules.Hom.app_smul]
        rfl }
  obtain ⟨w, hw⟩ := coneSpecialization_dualValues n.base V W e (F y)
  let v : D →ₛₗ[a] K :=
    { toFun := fun z => k (w (l z))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro z t
        rw [map_smulₛₗ, map_smulₛₗ, smul_eq_mul, map_mul, smul_eq_mul]
        exact congrArg (· * k (w (l t))) (ha z) }
  refine ⟨v, ?_⟩
  intro ι _ b r h i t ht
  let s := fun j => ((Scheme.Modules.pullbackId u.base).hom.app V.obj).app ⊤
    ((L.pullbackIso u).hom.app (op (Over.mk (𝟙 u))) (b j))
  refine congrArg k (hw s r ?_ i (l t) ht)
  rw [h, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact congrArg (fun z => r j • p.app ⊤ z) (coneSpecialization_axisRestriction L n (b j))

end HodgeAtoms.Stack
