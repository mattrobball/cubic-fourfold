module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat
public import Mathlib.CategoryTheory.Monoidal.Subcategory

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe w

/-- If every finite linear relation among sections of `N` factors through a matrix along an
arrow reached from each point of a conservative family, then `N` is a flat sheaf of modules. -/
@[blueprint "equationalFlat_of_pointwise_local_factorization"]
theorem equationalFlat_of_pointwise_local_factorization {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C}
    : letI : J.HasSheafCompose (forget₂ CommRingCat RingCat.{w}) := inferInstance
      letI : HasWeakSheafify J AddCommGrpCat.{w} := inferInstance
      letI : J.WEqualsLocallyBijective AddCommGrpCat.{w} := inferInstance
      ∀ (R : Sheaf J CommRingCat.{w})
        (N : SheafOfModules.{w} (ringCatSheaf R))
        {P : ObjectProperty (GrothendieckTopology.Point.{w} J)}
        (_hP : P.IsConservativeFamilyOfPoints)
        (_hlocal : ∀ {U : C} (n : ℕ) (a : Fin n → R.obj.obj (Opposite.op U))
          (s : Fin n → N.val.obj (Opposite.op U)),
          (∑ i, a i • s i = 0) →
          ∀ (p : GrothendieckTopology.Point.{w} J), P p →
            ∀ (x : p.fiber.obj U),
              ∃ (V : C) (g : V ⟶ U) (y : p.fiber.obj V) (m : ℕ)
                (b : Fin n → Fin m → R.obj.obj (Opposite.op V))
                (t : Fin m → N.val.obj (Opposite.op V)),
                p.fiber.map g y = x ∧
                  (∀ i, N.val.map g.op (s i) = ∑ k, b i k • t k) ∧
                  ∀ k, ∑ i, R.obj.map g.op (a i) * b i k = 0),
        Flat R N := by
  intro R N P hP hlocal
  apply CategoryTheory.Sheaf.flat_of_equationalFlat R N
  unfold CategoryTheory.Sheaf.EquationalFlat
  intro U n a s hsum
  let S : Sieve U :=
    { arrows := fun V g =>
        ∃ (m : ℕ) (b : Fin n → Fin m → R.obj.obj (Opposite.op V))
          (t : Fin m → N.val.obj (Opposite.op V)),
          (∀ i, N.val.map g.op (s i) = ∑ k, b i k • t k) ∧
          (∀ k, ∑ i, R.obj.map g.op (a i) * b i k = 0)
      downward_closed := by
        rintro V W g ⟨m, b, t, hs, ha⟩ h
        refine ⟨m, fun i k => R.obj.map h.op (b i k),
          fun k => N.val.map h.op (t k), ?_, ?_⟩
        · intro i
          rw [op_comp, PresheafOfModules.map_comp_apply, hs i, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          exact N.val.map_smul h.op (b i k) (t k)
        · intro k
          have hk := congrArg (R.obj.map h.op) (ha k)
          simpa [op_comp, Functor.map_comp, map_sum, map_mul] using hk }
  have hcover : S ∈ J U := by
    rw [← Sieve.ofArrows_category S]
    apply (hP.jointly_reflect_ofArrows_mem
      (fun f : S.arrows.category => f.obj.hom)).2
    intro Φ x
    obtain ⟨V, g, y, m, b, t, hxy, hs, ha⟩ :=
      hlocal n a s hsum Φ.obj Φ.property x
    refine ⟨⟨Over.mk g, ?_⟩, y, ?_⟩
    · exact ⟨m, b, t, hs, ha⟩
    · exact hxy
  change S ∈ J U
  exact hcover

end HodgeAtoms
