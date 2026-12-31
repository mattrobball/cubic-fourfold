module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_integral.open_pullback_integral
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_integral.open_closure_eq
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The canonical lift of an integral-closed-substack inverse image along `g` makes a
2-cartesian square, transported along an equality of the inverse image with another
closed substack. -/
private theorem lift_isTwoCartesian_of_eq {K : Type u} [Field K]
    {U Y : StackOver (Spec (CommRingCat.of K))} (g : StackOver.Hom U Y)
    (W : ClosedSubstack Y.X) {T : ClosedSubstack U.X}
    [hClosed : T.objects.IsClosedUnderMapObj]
    (hT : W.inverseImage g.left = T) :
    IsTwoCartesian
      (W.lift (T.objects.ι.vcomp g.left)
        (fun (T' : LocallyDiscrete Scheme.{u}ᵒᵖ)
            (w : T.objects.fullsubcategory.obj T') =>
          (W.mem_inverseImage_iff g.left T' w.obj).mp (hT.symm ▸ w.property)))
      (T.inclusionOver U).left (W.inclusionOver Y).left g.left := by
  subst hT
  exact cartier_inverseImage_lift_isTwoCartesian g W

/-- Specialization of an integral cycle is the zero fibre of the closure of its open pullback. -/
@[blueprint "deformation_specialization_integral"]
theorem stackDeformationSpecialization_integral {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z) (hD : IsSeparatedDMFiniteType D.total)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (a : ℤ) (ha : 0 ≤ a) (V : IntegralSubstack.IntegralClosedSubstack Z)
    (hV : V.dimension = WithBot.some (Int.toNat a : ℕ∞)) :
    let C := D.zero.toStackOver D.total
    let U := (D.zero.openComplement D.total).1
    let j := (D.zero.openComplement D.total).2
    ∃ Vclosure : IntegralSubstack.IntegralClosedSubstack D.total,
      Vclosure.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) ∧
      (¬ Vclosure.W ≤ D.zero) ∧
      (∃ (V₀ : ClosedSubstack U.X)
          (u : StackInGroupoids.Hom V₀.toStack V.W.toStack)
          (v : StackInGroupoids.Hom V₀.toStack Vclosure.W.toStack),
        IsTwoCartesian u (V₀.inclusionOver U).left
          (V.W.inclusionOver Z).left D.openProjection.left ∧
        IsTwoCartesian v (V₀.inclusionOver U).left
          (Vclosure.W.inclusionOver D.total).left j.left) ∧
      ∃ (F : ClosedSubstack C.X) (f : StackInGroupoids.Hom F.toStack Vclosure.W.toStack),
        IsTwoCartesian f (F.inclusionOver C).left
          (Vclosure.W.inclusionOver D.total).left (D.zero.inclusionOver D.total).left ∧
        stackDeformationSpecialization D hZ hD ht hp hpdim a
            (closedSubstackFundamentalChowClass Z hZ V.W a) =
          closedSubstackFundamentalChowClass C hC F a := by
  classical
  obtain ⟨_hC', hU, hi, hj, hjdim, hSpec⟩ := stackDeformationSpecialization_spec D hZ hD ht hp hpdim a
  obtain ⟨V₀_int, hV₀_eq, hV₀dim⟩ :=
    openPullback_exists_integralClosedSubstack D hZ hU hp hpdim a ha V hV
  obtain ⟨Vclosure, hVcl_dim, hNotLe, hVcl_inv⟩ :=
    openComplement_integralClosure_strict D.total D.zero hD hU hj hjdim V₀_int
  have hVcl_eq : Vclosure.W.inverseImage (D.zero.openComplement D.total).2.left =
      V.W.inverseImage D.openProjection.left := by
    rw [hVcl_inv, hV₀_eq]
  have hdim : Vclosure.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) :=
    hVcl_dim.trans hV₀dim
  have hClosed : (V.W.inverseImage D.openProjection.left).objects.IsClosedUnderMapObj :=
    (V.W.inverseImage D.openProjection.left).isClosedUnderMapObj
  let u : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
      (V.W.inverseImage D.openProjection.left).toStack V.W.toStack :=
    V.W.lift ((V.W.inverseImage D.openProjection.left).objects.ι.vcomp
      D.openProjection.left)
    (fun (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (V.W.inverseImage D.openProjection.left).objects.fullsubcategory.obj T) =>
      (V.W.mem_inverseImage_iff D.openProjection.left T w.obj).mp w.property)
  have hu : IsTwoCartesian u
      ((V.W.inverseImage D.openProjection.left).inclusionOver
        (D.zero.openComplement D.total).1).left
      (V.W.inclusionOver Z).left D.openProjection.left :=
    cartier_inverseImage_lift_isTwoCartesian D.openProjection V.W
  let v : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
      (V.W.inverseImage D.openProjection.left).toStack Vclosure.W.toStack :=
    Vclosure.W.lift ((V.W.inverseImage D.openProjection.left).objects.ι.vcomp
        (D.zero.openComplement D.total).2.left)
      (fun (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (w : (V.W.inverseImage D.openProjection.left).objects.fullsubcategory.obj T) =>
        (Vclosure.W.mem_inverseImage_iff (D.zero.openComplement D.total).2.left T w.obj).mp
          (hVcl_eq.symm ▸ w.property))
  have hv : IsTwoCartesian v
      ((V.W.inverseImage D.openProjection.left).inclusionOver
        (D.zero.openComplement D.total).1).left
      (Vclosure.W.inclusionOver D.total).left (D.zero.openComplement D.total).2.left :=
    lift_isTwoCartesian_of_eq (D.zero.openComplement D.total).2 Vclosure.W (hClosed := hClosed) hVcl_eq
  -- The pullback of the fundamental class of `Vclosure` to the open part is the
  -- fundamental class of `V.W.inverseImage D.openProjection.left`.
  have hFlat : rationalChowFlatPullback hU hD (D.zero.openComplement D.total).2 hj 0 hjdim
        (a + 1) (closedSubstackFundamentalChowClass D.total hD Vclosure.W (a + 1)) =
      closedSubstackFundamentalChowClass (D.zero.openComplement D.total).1 hU
        (Vclosure.W.inverseImage (D.zero.openComplement D.total).2.left)
        (a + 1 + ((0 : ℕ) : ℤ)) :=
    rationalChowFlatPullback_closedSubstackFundamentalChowClass hU hD _ hj hjdim Vclosure.W
  have hFlatZ : rationalChowFlatPullback hU hZ D.openProjection hp 1 hpdim a
        (closedSubstackFundamentalChowClass Z hZ V.W a) =
      closedSubstackFundamentalChowClass (D.zero.openComplement D.total).1 hU
        (V.W.inverseImage D.openProjection.left) (a + ((1 : ℕ) : ℤ)) :=
    rationalChowFlatPullback_closedSubstackFundamentalChowClass hU hZ _ hp hpdim V.W
  have hcast0 : (a + 1) + ((0 : ℕ) : ℤ) = a + 1 := by
    rw [Nat.cast_zero]; exact Int.add_zero (a + 1)
  have hEq : rationalChowReindex hcast0
      (rationalChowFlatPullback hU hD (D.zero.openComplement D.total).2 hj 0 hjdim (a + 1)
        (closedSubstackFundamentalChowClass D.total hD Vclosure.W (a + 1))) =
      rationalChowFlatPullback hU hZ D.openProjection hp 1 hpdim a
        (closedSubstackFundamentalChowClass Z hZ V.W a) := by
    rw [hFlat,
        closedSubstackFundamentalChowClass_reindex hU
          (Vclosure.W.inverseImage (D.zero.openComplement D.total).2.left) hcast0,
        hFlatZ]
    exact (congrArg (fun s => closedSubstackFundamentalChowClass
        (D.zero.openComplement D.total).fst hU s (a + 1)) hVcl_eq).trans rfl
  -- The supported Cartier intersection of the closure class with the zero fibre.
  have hchoose := (principalCartierChowIntersection_existsUnique hD D.zero hC hi D.parameter ht
      ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ a).exists.choose_spec
  obtain ⟨F, f, hf, hδF⟩ := (hchoose.2 Vclosure hdim (by omega)).2 hNotLe
  have hfinal : stackDeformationSpecialization D hZ hD ht hp hpdim a
        (closedSubstackFundamentalChowClass Z hZ V.W a) =
      closedSubstackFundamentalChowClass (D.zero.toStackOver D.total) hC F a :=
    (hSpec _ _ hEq).trans hδF
  exact ⟨Vclosure, hdim, hNotLe,
    ⟨V.W.inverseImage D.openProjection.left, u, v, hu, hv⟩,
    ⟨F, f, hf, hfinal⟩⟩

end HodgeAtoms.Stack
