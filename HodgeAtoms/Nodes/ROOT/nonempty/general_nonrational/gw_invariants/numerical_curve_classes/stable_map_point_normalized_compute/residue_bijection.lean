module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization.api
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Above each target point, the normalization parametrizations match the generic points
of one-dimensional source components with those of the projective lines and preserve
residue degrees. -/
@[blueprint "gw_normalized_component_residue_bijection"]
theorem normalizedComponent_residueBijection
    (K : Type u) [Field K] [IsAlgClosed K] (Y : Over (Spec (.of K))) {n : ℕ}
    (ξ : Stack.MarkedMapObject Y.hom (𝟙 (Spec (.of K))) n) {V : Type}
    (g : V → (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of K))) ⟶ Y))
    (h : stableMapPointNormalizedFactorization K Y n ξ V g) (y : Y.left) :
    let f := ξ.of.obj.map ≫ Limits.pullback.fst Y.hom (𝟙 (Spec (.of K)))
    let I {X : Scheme.{u}} (m : X ⟶ Y.left) : Set X :=
      {x | m x = y ∧ closure {x} ∈ irreducibleComponents X ∧ Order.height x = 1}
    ∃ e : I f ≃ (Σ v, I (g v).left),
      ∀ x, f.residueDegree x.val = (g (e x).1).left.residueDegree (e x).2.val := by
  classical
  intro f I
  let D := ξ.of.obj.curve.total
  let ρ : D ⟶ Spec (.of K) := ξ.of.obj.curve.toBase
  let F := fun Z : irreducibleComponents D => Spec (D.residueField Z.property.1.genericPoint)
  let j := Limits.Sigma.desc fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint
  have hD := Stack.markedMapFibreNodalAndNormalizationComponents K Y.hom n ξ
  have : IsReduced D := hD.2.2.1
  have hqc : QuasiCompact j := hD.2.2.2.2.1
  have hqs : QuasiSeparated j := hD.2.2.2.2.2.1
  let N := j.normalization
  let ν : N ⟶ D := j.fromNormalization
  have : IsNoetherian N := hD.2.2.2.2.2.2.1 hqc hqs
  have hν : Set.BijOn (fun Z : Set N => closure (ν '' Z))
      (irreducibleComponents N) (irreducibleComponents D) :=
    normalization_component_bijection K D ρ
  -- The disjoint union of generic spectra has finite image dense in N.
  -- Hence every component generic point of N is already in this image.
  have hνdeg (x : N) (hx : closure {x} ∈ irreducibleComponents N) :
      ν.residueDegree x = 1 := by
    have : IsNoetherian D := {
      __ := LocallyOfFiniteType.isLocallyNoetherian ρ
      __ := QuasiCompact.compactSpace_of_compactSpace ρ }
    have : Finite (irreducibleComponents D) := finite_irreducibleComponents_of_isNoetherian
    let a := fun Z : irreducibleComponents D => Limits.Sigma.ι F Z ≫ j.toNormalization
    let z : irreducibleComponents D → N := fun Z =>
      a Z (IsLocalRing.closedPoint (D.residueField Z.property.1.genericPoint))
    have hcl : closure (Set.range z) = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← j.toNormalization.denseRange.closure_range]
      apply closure_mono
      rintro _ ⟨s, rfl⟩
      obtain ⟨⟨Z, t⟩, ht⟩ := (AlgebraicGeometry.sigmaMk F).surjective s
      have ht' : t = IsLocalRing.closedPoint (D.residueField Z.property.1.genericPoint) :=
        Subsingleton.elim _ _
      subst t
      refine ⟨Z, ?_⟩
      rw [← ht]
      exact congrArg (fun w => j.toNormalization w)
        (AlgebraicGeometry.sigmaMk_mk F Z
          (IsLocalRing.closedPoint (D.residueField Z.property.1.genericPoint))).symm
    rw [show Set.range z = ⋃ Z, ({z Z} : Set N) by ext; simp [Set.mem_range],
      closure_iUnion_of_finite] at hcl
    obtain ⟨Z, hZ⟩ := Set.mem_iUnion.mp
      (show x ∈ ⋃ Z, closure ({z Z} : Set N) by rw [hcl]; exact Set.mem_univ x)
    have hsub : closure {x} ⊆ closure {z Z} :=
      closure_minimal (Set.singleton_subset_iff.mpr hZ) isClosed_closure
    have hz : x = z Z := isGenericPoint_closure.eq
      (show IsGenericPoint (z Z) (closure {x}) from
        (hsub.antisymm (hx.2 isIrreducible_singleton.closure hsub)).symm)
    rw [hz]
    have fac : a Z ≫ ν = D.fromSpecResidueField Z.property.1.genericPoint := by
      dsimp only [a, ν]
      rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
      exact Limits.Sigma.ι_comp_desc _ _
    have hd : (a Z ≫ ν).residueDegree
        (IsLocalRing.closedPoint (D.residueField Z.property.1.genericPoint)) = 1 := by
      rw [fac]
      exact Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks _ _
    let pt : F Z := IsLocalRing.closedPoint (D.residueField Z.property.1.genericPoint)
    exact Nat.eq_one_of_dvd_one ⟨(a Z).residueDegree pt,
      hd.symm.trans (Scheme.Hom.residueDegree_comp (a Z) ν pt)⟩

  let P := Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of K)))
  obtain ⟨W, hW, e, he⟩ :
      ∃ W : V → irreducibleComponents N, Function.Bijective W ∧
      ∃ e : ∀ v, Over.mk ((N.irreducibleComponentι (W v).1 (W v).2 ≫ ν) ≫ ρ) ≅ P,
      ∀ v, (g v).left = (e v).inv.left ≫ (N.irreducibleComponentι (W v).1 (W v).2 ≫ ν) ≫ f :=
    (stableMapPointNormalizedFactorization_iff K Y n ξ V g).mp h
  let b : V → (P.left ⟶ N) := fun v =>
    (e v).inv.left ≫ N.irreducibleComponentι (W v).1 (W v).2
  let m : V → (P.left ⟶ D) := fun v => b v ≫ ν
  have hg (v : V) : (g v).left = m v ≫ f := by
    rw [he]
    simp only [m, b, Category.assoc]
  have hP (v : V) : IrreducibleSpace P.left := by
    apply (Scheme.homeoOfIso (asIso (e v).inv.left)).irreducibleSpace_iff.mpr
    change IrreducibleSpace (N.irreducibleComponent (W v).1 (W v).2)
    infer_instance
  have hb (v : V) (z : P.left) (hz : closure {z} = Set.univ) :
      closure {b v z} = (W v).1 := by
    have hgen : IsGenericPoint z Set.univ := hz
    rw [(hgen.image (b v).continuous).def, Set.image_univ]
    have hr : Set.range (b v) = (W v).1 := by
      dsimp only [b]
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        (Scheme.Hom.surjective (e v).inv.left).range_eq, Set.image_univ]
      rw [Scheme.irreducibleComponentι]
      exact (Scheme.IdealSheafData.range_subschemeι
        (I := N.irreducibleComponentIdeal (W v).1 (W v).2)).trans rfl
    rw [hr, (isClosed_of_mem_irreducibleComponents _ (W v).2).closure_eq]
  have hm (v : V) (z : P.left) (hz : closure {z} = Set.univ) :
      closure {m v z} = closure (ν '' (W v).1) := by
    have hgen : IsGenericPoint (b v z) (W v).1 := hb v z hz
    exact (hgen.image ν.continuous).def
  have hdeg (v : V) (z : P.left) (hz : closure {z} = Set.univ) :
      (m v).residueDegree z = 1 := by
    have : SurjectiveOnStalks (b v) := by dsimp only [b]; infer_instance
    have hmem : closure {b v z} ∈ irreducibleComponents N := by
      rw [hb v z hz]
      exact (W v).2
    dsimp only [m]
    rw [Scheme.Hom.residueDegree_comp, hνdeg _ hmem,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, one_mul]
  have hht (v : V) (z : P.left) (hz : closure {z} = Set.univ) :
      Order.height (m v z) = Order.height z := by
    let : P.left.Over (Spec (.of K)) := ⟨P.hom⟩
    let : D.Over (Spec (.of K)) := ⟨ρ⟩
    have : LocallyOfFiniteType (P.left ↘ Spec (.of K)) := by
      change LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) (Spec (.of K)))
      infer_instance
    have : LocallyOfFiniteType (D ↘ Spec (.of K)) := by
      change LocallyOfFiniteType ξ.of.obj.curve.toBase
      infer_instance
    have : (m v).IsOver (Spec (.of K)) := by
      rw [Scheme.Hom.isOver_iff]
      change m v ≫ ρ = P.hom
      dsimp only [m, b]
      rw [Category.assoc, Category.assoc, ← Category.assoc _ ν ρ]
      exact Over.w (e v).inv
    exact TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero K (m v)
      (by rw [hdeg v z hz]; exact one_ne_zero)
  have hu (v : V) (z : I (g v).left) : closure {z.val} = Set.univ := by
    have := hP v
    have hz := z.property.2.1
    change closure {z.val} ∈ irreducibleComponents P.left at hz
    rwa [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hz
  let t : (Σ v, I (g v).left) → I f := fun ⟨v,z⟩ => ⟨m v z.val, by
    refine ⟨?_, ?_, (hht v z.val (hu v z)).trans z.property.2.2⟩
    · exact (congrArg (fun r : P.left ⟶ Y.left => r z.val) (hg v)).symm.trans z.property.1
    · rw [hm v z.val (hu v z)]
      exact hν.1 (W v).2⟩
  have hinj : Function.Injective t := by
    rintro ⟨v,z⟩ ⟨w,q⟩ ht
    have hval : m v z.val = m w q.val := congrArg Subtype.val ht
    have hvw : v = w := hW.1 (Subtype.ext (hν.2.1 (W v).2 (W w).2 (by
      change closure (ν '' (W v).1) = closure (ν '' (W w).1)
      rw [← hm v z.val (hu v z), ← hm w q.val (hu w q), hval])))
    subst w
    have hzq : z.val = q.val := (show IsGenericPoint z.val Set.univ from hu v z).eq (hu v q)
    rw [show z = q from Subtype.ext hzq]
  have hsurj : Function.Surjective t := by
    intro x
    obtain ⟨T, hT, hTx⟩ := hν.2.2 x.property.2.1
    obtain ⟨v, hv⟩ := hW.2 ⟨T, hT⟩
    have := hP v
    let z := genericPoint P.left
    have hz : closure {z} = Set.univ := genericPoint_closure P.left
    have hmz : m v z = x.val := by
      apply IsGenericPoint.eq _ (isGenericPoint_closure (x := x.val))
      change closure {m v z} = closure {x.val}
      rw [hm v z hz, hv]
      exact hTx
    refine ⟨⟨v, z, ?_, ?_, ?_⟩, Subtype.ext hmz⟩
    · rw [hg, Scheme.Hom.comp_apply, hmz]
      exact x.property.1
    · change closure {z} ∈ irreducibleComponents P.left
      rw [hz, irreducibleComponents_eq_singleton]
      exact Set.mem_singleton _
    · rw [← hht v z hz, hmz]
      exact x.property.2.2
  let E := Equiv.ofBijective t ⟨hinj, hsurj⟩
  refine ⟨E.symm, ?_⟩
  intro x
  obtain ⟨⟨v,z⟩, rfl⟩ := E.surjective x
  rw [E.symm_apply_apply]
  change f.residueDegree (m v z.val) = (g v).left.residueDegree z.val
  exact ((congrArg (fun r : P.left ⟶ Y.left => r.residueDegree z.val) (hg v)).trans
    ((Scheme.Hom.residueDegree_comp _ _ _).trans (by rw [hdeg v z.val (hu v z), mul_one]))).symm

end HodgeAtoms
