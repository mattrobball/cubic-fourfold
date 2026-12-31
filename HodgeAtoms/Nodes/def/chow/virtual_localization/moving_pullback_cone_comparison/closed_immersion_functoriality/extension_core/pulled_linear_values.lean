module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.linear_values
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Classical
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Recover coordinates from a vector in a pulled-back bundle on the inner centre,
using linear forms on the outer chart and the comparison of the two centre maps. -/
theorem coneSpecialization_pulledLinearValues {X Z : StackInGroupoids.{0}}
    (w : StackInGroupoids.Hom Z X) (L : StackFiniteLocallyFreeModule X)
    {K : Type} [Field K] (o : Z.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    {z : X.toSchPseudofunctor.CoGrothendieck} {t : Z.toSchPseudofunctor.CoGrothendieck}
    (n : (⟨Spec (.of K), o⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ t)
    (c : (map w).obj t ⟶ z)
    [IsAffine z.base] {σ : Type} [Fintype σ]
    (basis : Module.Basis σ Γ(z.base, ⊤) (L.carrier.val.obj (op z)))
    {A : Type} [CommRing A] (ρ : A →+* Γ(z.base, ⊤)) (a : A →+* K)
    (ha : ∀ u, (Scheme.ΓSpecIso (.of K)).hom ((n.base ≫ c.base).appTop (ρ u)) = a u)
    {D : Type*} [AddCommGroup D] [Module A D] (l : D →ₛₗ[ρ] Module.Dual Γ(z.base, ⊤) (L.carrier.val.obj (op z))) :
    let Q := stackFiniteLocallyFree_pullback w L
    let x : Z.toSchPseudofunctor.CoGrothendieck := ⟨Spec (.of K), o⟩
    let E := eqToHom (stackFiniteLocallyFree_pullback_carrier_val w L)
    ∀ y : Q.carrier.val.obj (op x), ∃ v : D →ₛₗ[a] K,
      ∀ {u : X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ u)
        {t' : Z.toSchPseudofunctor.CoGrothendieck} (h : t ⟶ t') (c' : (map w).obj t' ⟶ u),
        c ≫ f = (map w).map h ≫ c' →
        ∀ {ι : Type} [Fintype ι] (b : ι → L.carrier.val.obj (op u)) (b' : ι → Q.carrier.val.obj (op t')),
        (∀ i, E.app (op t') (b' i) = L.carrier.val.map c'.op (b i)) →
        ∀ {R : CommRingCat.{0}} (g : Spec (.of K) ⟶ Spec R) (r : ι → R),
        y = ∑ i, g.appTop ((Scheme.ΓSpecIso R).inv (r i)) •
          (show Q.carrier.val.obj (op x) from Q.carrier.val.map (n ≫ h).op (b' i)) →
        ∀ (i : ι) (d : D),
          (∀ j, l d (L.carrier.val.map f.op (b j)) = if i = j then 1 else 0) →
          v d = (Spec.preimage g).hom (r i) := by
  intro Q x E y
  let m := (map w).map n ≫ c
  have ax : IsAffine ((map w).obj x).base := inferInstanceAs (IsAffine (Spec (.of K)))
  obtain ⟨v, hv⟩ := coneSpecialization_linearValues L m (E.app (op x) y) basis
  let k := (Scheme.ΓSpecIso (.of K)).hom.hom
  let v' : D →ₛₗ[a] K :=
    { toFun := fun d => k (v (l d))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro z d
        rw [map_smulₛₗ, map_smulₛₗ, smul_eq_mul, map_mul, smul_eq_mul]
        exact congrArg (· * k (v (l d))) (ha z) }
  refine ⟨v', ?_⟩
  intro u f t' h c' comm ι _ b b' hb R g r hy i d hd
  change k (v (l d)) = _
  rw [hv (fun j => L.carrier.val.map f.op (b j))
    (fun j => g.appTop ((Scheme.ΓSpecIso _).inv (r j))) _ (l d)]
  · simp only [hd, apply_ite, map_one, map_zero, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have he := Stacks.Hilbert.Chart.SpecMap_appTop_apply (Spec.preimage g) (r i)
    rw [Spec.map_preimage] at he
    change (Scheme.ΓSpecIso (.of K)).hom (g.appTop ((Scheme.ΓSpecIso R).inv (r i))) = _
    rw [he]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id _
  rw [hy, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hm : L.carrier.val.map m.op (L.carrier.val.map f.op (b i)) =
      L.carrier.val.map (m ≫ f).op (b i) := by
    rw [op_comp (f := m) (g := f), L.carrier.val.map_comp f.op m.op]
    rfl
  rw [hm]
  unfold m
  rw [map_smul, Category.assoc, comm, ← Category.assoc, ← Functor.map_comp,
    op_comp, op_comp, L.carrier.val.map_comp]
  have nat := congrArg (fun k => k.hom (b' i)) (E.naturality (n ≫ h).op)
  refine congrArg (g.appTop ((Scheme.ΓSpecIso R).inv (r i)) • ·) ?_
  refine nat.trans ?_
  exact congrArg (fun a => L.carrier.val.map ((map w).map (n ≫ h)).op a) (hb i)

end HodgeAtoms.Stack
