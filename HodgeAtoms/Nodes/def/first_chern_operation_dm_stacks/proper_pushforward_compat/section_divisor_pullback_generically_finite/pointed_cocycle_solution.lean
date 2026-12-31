module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
public import Mathlib.RingTheory.Valuation.ValuationRing
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import StacksFrontier.RingTheory.Valuation.DiscreteValueGroup
import Mathlib.Geometry.RingedSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_cocycle_solution
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.spread_cocycle_solution
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.chart_unit_on_open

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Kill the powered chart cocycle on an open containing the chosen valuation point. -/
@[blueprint "pointed_cocycle_solution"]
theorem pointedCocycleSolution
    {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {U : Scheme.{u}} [IsAffine U] [AlgebraicGeometry.IsIntegral U] [Nonempty U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (x : U) [ValuationRing (U.presheaf.stalk x)]
    [IsIso (toSheafify (etaleTopology X.X.toSchPseudofunctor)
      (structurePresheaf X.X.toSchPseudofunctor))] :
    let J := etaleTopology X.X.toSchPseudofunctor
    let F := structurePresheaf X.X.toSchPseudofunctor
    let R : Sheaf J CommRingCat.{u + 1} := (presheafToSheaf J CommRingCat.{u + 1}).obj F
    ∀ (d : ∀ {T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
        (_p _q : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
        (↑(R.obj.obj (op T)))ˣ),
      (∀ {S T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
        (φ : S ⟶ T)
        (p q : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
        Units.map (R.obj.map φ.op).hom (d p q) = d (φ ≫ p) (φ ≫ q)) →
      (∀ {T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
        (p q r : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
        d p q * d q r = d p r) →
        ∃ (k : ℕ) (B₁ : Scheme.{u}) (b : StackInGroupoids.Hom (schemeStack B₁) X.X)
          (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
          (jB : (⟨AlgSpace.ofScheme.obj B₁, b, hb⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))
          (u : B₁), dmFiniteTypeProperStacks.pointOfScheme X.X B₁ b u =
            dmFiniteTypeProperStacks.pointOfScheme X.X U t x ∧
          ∃ a : (↑(R.obj.obj (op (⟨AlgSpace.ofScheme.obj B₁, b, hb⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))))ˣ,
          ∀ {A : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
            (p q : A ⟶ (⟨AlgSpace.ofScheme.obj B₁, b, hb⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
            (R.obj.map q.op).hom a.val = (R.obj.map p.op).hom a.val *
              (d (p ≫ jB) (q ≫ jB)).val ^ (k + 1) := by
  intro J F R d hnatd hcocd
  let N := IntegralSubstack.genericStabilizerOrder X hX
  obtain ⟨h, hhne, hhid, hinv⟩ := genericCocycleSolution X hX _hall t ht d hnatd hcocd
  let v := ValuationRing.valuation (U.presheaf.stalk x) U.functionField
  obtain ⟨m, y, hm, hv, hy⟩ := hinv _ v
  have hval : v (h ^ m / y) = 1 := by
    rw [v.map_div, map_pow, ← hv]
    exact div_self (pow_ne_zero _ (v.ne_zero_iff.mpr hhne))
  obtain ⟨a, ha⟩ :=
    (Stacks.ValuationRing.valuation_eq_one_iff (U.presheaf.stalk x) U.functionField _).mp hval
  obtain ⟨O, hxO, s, hs⟩ := U.presheaf.exists_germ_eq a.val
  have hu : IsUnit (U.presheaf.germ O x hxO s) := by rw [hs]; exact a.isUnit
  obtain ⟨V, i, hxV, au, hau⟩ := U.toRingedSpace.isUnit_res_of_isUnit_germ O s x hxO hu
  let V₀ : U.Opens := V
  have hVne : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hgerm : U.germToFunctionField V au.val = h ^ m / y := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField U hxV, hau, U.presheaf.germ_res_apply, hs]
    exact ha
  obtain ⟨aΓ, -, hform2⟩ := chartUnitOnOpen V au hgerm
  have htV := openRestriction_isEtale X.X.toSchPseudofunctor U t ht V
  obtain ⟨j, b, hb⟩ := spreadCocycleSolution X hX _hall t ht (N * m) d hnatd (h ^ m / y)
      (by
        intro D _ _ _ tD htD p q f g _ _ hφp hφq
        have e := hhid tD htD p q f g hφp hφq
        have e' := hy tD htD p q f g hφp hφq
        rw [map_div₀, map_div₀, map_pow, map_pow, e, e', mul_pow, pow_mul,
          div_mul_eq_mul_div]
        let A : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj D, tD, htD⟩
        let ev : R.obj.obj (op A) →+* D.functionField :=
          (D.germToFunctionField ⊤).hom.comp
            ((representedGlobalSectionsEvaluation D).toRingHom.comp
              ((inv (toSheafify J F)).app (op A)).hom)
        exact congrArg (fun z : D.functionField =>
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) h ^ m * z /
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) y)
          (map_pow ev ((d p q).val ^ N) m).symm) V hVne htV aΓ hform2
  have hpos : 0 < N * m := Nat.mul_pos (IntegralSubstack.genericStabilizerOrder_pos X hX) hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨k, V₀.toScheme, (ofPresheafHom (yoneda.map V₀.ι)).vcomp t, htV, j, ⟨x, hxV⟩,
    StackPoints.ofScheme_precomp t V₀.ι ⟨x, hxV⟩, b, ?_⟩
  intro A p q
  exact (hb p q).trans (by rw [hk])

end HodgeAtoms.Stack
