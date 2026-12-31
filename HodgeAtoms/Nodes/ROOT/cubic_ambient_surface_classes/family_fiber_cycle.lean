module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data_public.cubicFiberGeometry
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import Mathlib.GroupTheory.Complement
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.ENat
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

open scoped Classical in
/-- The actual fiber of a given membership witness has its canonical closed immersion into
 the cubic fiber, and its fundamental two-cycle pushes forward to the singleton cycle. -/
@[blueprint "cubic_family_fiber_cycle"]
theorem cubicFamilyFiberCycle (F : CubicSurfaceFamily)
    {b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))}
    (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2)
    (t : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht : t ≫ F.toB = b.left)
    (hD : (pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left) ⁻¹'
        Set.range (pullback.fst (C := Scheme.{0})
            (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ≫
          F.i ≫ pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2) = closure {D.1}) :
    let π := «def.parameter_space_of_cubics».2.2.2
    let a := F.i ≫ pullback.fst F.toB π
    let Wt := pullback a t
    letI : IsLocallyNoetherian (pullback π b.left) := (cubicFiberGeometry b).2.2.2.1
    ∃ (j : Wt ⟶ pullback π b.left) (_ : IsClosedImmersion j),
      j ≫ pullback.fst π b.left = pullback.fst a t ≫ F.i ≫ pullback.snd F.toB π ∧
      j ≫ pullback.snd π b.left = pullback.snd a t ∧
      HodgeAtoms.Chow.closedSubschemeCycle j 2 =
        ⟨Function.locallyFinsuppWithin.single D.1 1, HodgeAtoms.Chow.single_mem_cyclesOfDimension D.2⟩ := by
  intro π a Wt
  let g := pullback.fst F.toB π
  let s := pullback.snd F.toB π
  let q := pullback.fst π b.left
  let f := pullback.snd π b.left
  let pW := pullback.fst a t
  let vW := pullback.snd a t
  have hjCondition : (pW ≫ F.i ≫ s) ≫ π = vW ≫ b.left := by
    rw [Category.assoc, Category.assoc, ← pullback.condition]
    calc
      _ = (pW ≫ a) ≫ F.toB := by simp only [a, Category.assoc]
      _ = _ := by rw [show pW ≫ a = vW ≫ t from pullback.condition, Category.assoc, ht]
  let j := pullback.lift (pW ≫ F.i ≫ s) vW hjCondition
  have hjq : j ≫ q = pW ≫ F.i ≫ s := pullback.lift_fst ..
  have hjf : j ≫ f = vW := pullback.lift_snd ..
  let e : pullback g t ≅ pullback π b.left :=
    pullbackSymmetry g t ≪≫ pullbackRightPullbackFstIso F.toB π t ≪≫
      pullbackSymmetry (t ≫ F.toB) π ≪≫ pullback.congrHom rfl ht
  let k : Wt ⟶ pullback g t :=
    (pullbackRightPullbackFstIso g t F.i).inv ≫ pullback.snd F.i (pullback.fst g t)
  have hkj : k ≫ e.hom = j := by
    apply pullback.hom_ext
    · simp [k, e, hjq, q, pW, s, a, g, pullbackRightPullbackFstIso_inv_snd_fst_assoc]
    · simp [k, e, hjf, f, vW, a, g]
  let : IsClosedImmersion F.i := F.isClosedImmersion_i
  let : IsClosedImmersion k := by dsimp [k]; infer_instance
  let : IsClosedImmersion j := hkj ▸ (inferInstance : IsClosedImmersion (k ≫ e.hom))
  refine ⟨j, inferInstance, hjq, hjf, ?_⟩
  have hb : b.left ≫ «def.parameter_space_of_cubics».2.1.ι ≫
      «def.parameter_space_of_cubics».1.hom = 𝟙 _ := Over.w b
  let : Mono b.left := mono_of_mono_fac hb
  have hrange : Set.range j = closure {D.1} := by
    change q ⁻¹' Set.range ⇑(pW ≫ F.i ≫ s) = _ at hD
    rw [← hjq, show ⇑(j ≫ q) = q ∘ j from funext (Scheme.Hom.comp_apply j q),
      Set.range_comp, Set.preimage_image_eq _ q.injective] at hD
    exact hD
  have htC : t ≫ F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫
      «def.parameter_space_of_cubics».1.hom = 𝟙 _ := by
    rw [← Category.assoc, ht]
    exact hb
  obtain ⟨hIntegral, hDim⟩ := F.fiber_integral t htC
  let : IsIntegral Wt := hIntegral
  have hη : j (genericPoint Wt) = D.1 := by
    have hgen : IsGenericPoint (j (genericPoint Wt)) (Set.range j) := by
      change closure {j (genericPoint Wt)} = _
      rw [← Set.image_singleton, j.isClosedEmbedding.closure_image_eq, genericPoint_closure,
        Set.image_univ]
    rw [hrange] at hgen
    exact hgen.eq (show IsGenericPoint D.1 (closure {D.1}) from rfl)
  let : IsLocallyNoetherian (pullback π b.left) := (cubicFiberGeometry b).2.2.2.1
  let : IsLocallyNoetherian Wt := LocallyOfFiniteType.isLocallyNoetherian j
  let : Wt.Over (Spec (CommRingCat.of ℂ)) := ⟨j ≫ f⟩
  let : LocallyOfFiniteType f := (cubicFiberGeometry b).2.2.2.2.2.1
  let : LocallyOfFiniteType (Wt ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ f))
  have hpush : HodgeAtoms.Chow.closedSubschemeCycle j 2 =
      cyclesPushforward j (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Wt) 2) := by
    simpa only [Category.id_comp] using HodgeAtoms.Chow.closedSubschemeCycle_comp (𝟙 Wt) j 2
  have hFund := HodgeAtoms.BidegProj.hFundSingle (X := Wt) 2 hDim
  change HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Wt) 2 = _ at hFund
  rw [hpush, hFund]
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    rw [cyclesPushforward_apply]
    change Function.locallyFinsuppWithin.single (genericPoint Wt) (1 : ℤ) y =
      Function.locallyFinsuppWithin.single D.1 (1 : ℤ) (j y)
    simp only [Function.locallyFinsuppWithin.single_apply, ← hη,
      j.isClosedEmbedding.injective.eq_iff]
  · rw [cyclesPushforward_apply_of_notMem_range _ hx]
    change 0 = Function.locallyFinsuppWithin.single D.1 (1 : ℤ) x
    have hne : x ≠ D.1 := fun h => hx ⟨genericPoint Wt, hη.trans h.symm⟩
    simp [Function.locallyFinsuppWithin.single_apply, hne]

end HodgeAtoms
