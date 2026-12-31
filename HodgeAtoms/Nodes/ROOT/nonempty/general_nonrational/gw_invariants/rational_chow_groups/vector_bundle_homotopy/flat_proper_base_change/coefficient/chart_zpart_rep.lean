module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_zpart_open_part
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_zpart_closed_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_fibre_length_ratio

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The `Z`-part of the scheme-theoretic fibre of the chart over `a`, as an
open subscheme of the fibre scheme, represents the fibre of a compatible
factorisation `qT : Z ⟶ T` at the residue-field point of `a`, provided the
chart itself realises the generic lengths `mT` at `a` and `mZ` at the chart
points over `Z`: its structure map to `Spec κ(a)` is finite flat, its points
are exactly the fibre points assigned to `Z` with the same local lengths and
residue degrees, and its finrank at the closed point, times `mT`, equals the
finite point fibre degree of `qT` there times `mZ`; that degree is nonzero.
The factor `mZ / mT` is the generic multiplicity of the chart fibre over
`Z`: without the realisation hypotheses the chart fibre need not represent
the fibre of the reduced component `Z` at all, and no such identity holds
(for example `Spec L ⟶ Spec K`, `L = K(u)`, `u^p = t`, in characteristic
`p`: scheme fibre length `p`, reduced degree `1`, `mT = 1`, `mZ = p`; see
cartesian_chart_fibre_generic). -/
@[blueprint "chart_zpart_rep"]
theorem cartesianChartZPartRep {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W.1)).dimension =
      WithBot.some (Int.toNat k : ℕ∞))
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (hT : IsInverseImageComponent g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A) (hf : IsFinite f) (hfl : Flat f)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (ha : IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (hbranch : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (hcart : IsTwoCartesian rC (HodgeAtoms.schemeStackMap f)
      (StackOver.twoFibreProductSnd p g).left rA)
    (mT : ℚ)
    (hmT : HasFlatPullbackLength g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1 mT)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (mZ : ℚ) (hmZ : HasFlatPullbackLength g' W.1 Z.1 mZ)
    (hlenA : ((Module.length (A.presheaf.stalk a)
      (A.presheaf.stalk a)).toNat : ℚ) = mT)
    (hlenC : ∀ x : f.fiber a, branch x = Z →
      ((Module.length (C.presheaf.stalk (f.fiberι a x))
        (C.presheaf.stalk (f.fiberι a x))).toNat : ℚ) = mZ)
    (hAdeg : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
        genericStabilizerOrder Y' T.1)
    (rT : StackInGroupoids.Hom
          (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.1.W.toStack)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
          (G := Y'.X.toSchPseudofunctor))
          (rT.vcomp (T.1.W.inclusionOver Y').left)
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hrTgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack
            (Spec (CommRingCat.of (A.residueField a))) rT (IsLocalRing.closedPoint _))
          Set.univ)
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.1.W.toStackOver Y'))
    (hqTproper : IsProperMorphismDMStacks
        (closedSubstack_inherits_stack_properties (StackOver.twoFibreProduct p g) Z.1)
        (closedSubstack_inherits_stack_properties Y' T.1) qT)
    (hqTdense : @Dense (dmFiniteTypeProperStacks.points T.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        {y | ∃ a' : StackFieldPoint Z.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points T.1.W.toStack from
            Quot.mk _ ⟨a'.S, a'.isSpecOfField, (qT.left.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩)})
    (hqTcomm : Nonempty (((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.1.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.1.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.1.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    [Fintype (f.fiber a)] :
    ∃ (FZ : Scheme.{u}) (ι : FZ ⟶ f.fiber a)
        (π : FZ ⟶ Spec (CommRingCat.of (A.residueField a))),
      IsOpenImmersion ι ∧ π = ι ≫ (f.fiberToSpecResidueField a) ∧
      IsFinite π ∧ Flat π ∧ Function.Injective ι.base ∧
      (∀ y : FZ, branch (ι.base y) = Z) ∧
      (∀ x : f.fiber a, branch x = Z → ∃ y : FZ, ι.base y = x) ∧
      (∀ y : FZ, ((Module.length (FZ.presheaf.stalk y)
            (FZ.presheaf.stalk y)).toNat : ℚ) =
          ((Module.length ((f.fiber a).presheaf.stalk (ι.base y))
            ((f.fiber a).presheaf.stalk (ι.base y))).toNat : ℚ)) ∧
      (∀ y : FZ, π.residueDegree y =
        (f.fiberToSpecResidueField a).residueDegree (ι.base y)) ∧
      (π.finrank (IsLocalRing.closedPoint _) : ℚ) * mT =
        (finitePointFiberDegree qT.left rT : ℚ) * mZ ∧
      finitePointFiberDegree qT.left rT ≠ 0 := by
  obtain ⟨FZ, ι, π, hιopen, hπeq, hπfin, hπflat, hinj, hpts, hsurj, hlenF, hdegF,
    hfinrankF⟩ := cartesianChartFiberOpenPartFinrank a f hf branch Z
  obtain ⟨RZ, j, πZ, hjclosed, _hπZeq, hπZfin, hptsZ, hsurjZ, hdegZ, hlenZ, hdegq,
    hfinZne⟩ := cartesianChartZPartClosedRep hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l
    W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ hlenA
    hlenC hAdeg rT hrTiso hrTgen qT hqTproper hqTdense hqTcomm
  haveI : IsFinite π := hπfin
  haveI : IsFinite πZ := hπZfin
  have hlenratio : ∀ x : f.fiber a, branch x = Z →
      ((Module.length ((f.fiber a).presheaf.stalk x)
        ((f.fiber a).presheaf.stalk x)).toNat : ℚ) * mT = mZ :=
    cartesianChartFibre_length_ratio hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l W hV T
      hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ hlenA hlenC
      hAdeg
  have hinjZ : Function.Injective j.base := by
    haveI := hjclosed
    exact (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding j).injective
  haveI : Fintype RZ := Fintype.ofInjective j.base hinjZ
  have hfinrankZ : (πZ.finrank (IsLocalRing.closedPoint _) : ℚ) =
      ∑ x : f.fiber a, if branch x = Z then
        ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0 := by
    have hfin2 : (πZ.finrank (IsLocalRing.closedPoint (A.residueField a)) : ℚ) =
        ∑ y : RZ, (πZ.residueDegree y : ℚ) *
          ((Module.length (RZ.presheaf.stalk y) (RZ.presheaf.stalk y)).toNat : ℚ) := by
      have h := @Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length _ _ _ πZ hπZfin
        (IsLocalRing.closedPoint (A.residueField a))
      rw [finsum_eq_sum_of_fintype] at h
      have hcast : (πZ.finrank (IsLocalRing.closedPoint (A.residueField a)) : ℚ) =
          ((∑ y : RZ, πZ.residueDegree y *
            (Module.length (RZ.presheaf.stalk y) (RZ.presheaf.stalk y)).toNat : ℕ) : ℚ) := by
        exact_mod_cast h
      rw [hcast, Nat.cast_sum]
      simp only [Nat.cast_mul]
    rw [hfin2]
    have hterm : ∀ y : RZ, (πZ.residueDegree y : ℚ) *
          ((Module.length (RZ.presheaf.stalk y) (RZ.presheaf.stalk y)).toNat : ℚ) =
        ((f.fiberToSpecResidueField a).residueDegree (j.base y) : ℚ) := by
      intro y
      rw [hlenZ y, hdegZ y, mul_one]
    rw [Finset.sum_congr rfl (fun y _ => hterm y)]
    let e : RZ ≃ {x : f.fiber a // branch x = Z} :=
      Equiv.ofBijective (fun y => ⟨j.base y, hptsZ y⟩)
        ⟨fun {y₁ y₂} h => hinjZ (congrArg Subtype.val h),
          fun ⟨x, hx⟩ => by
            obtain ⟨y, hy⟩ := hsurjZ x hx
            exact ⟨y, Subtype.ext hy⟩⟩
    rw [Fintype.sum_equiv e
      (fun y => ((f.fiberToSpecResidueField a).residueDegree (j.base y) : ℚ))
      (fun x => ((f.fiberToSpecResidueField a).residueDegree x.val : ℚ)) (fun y => rfl)]
    rw [← Finset.sum_filter]
    exact (Finset.sum_congr (s₁ := (Finset.univ : Finset {x : f.fiber a // branch x = Z}))
      (s₂ := Finset.subtype (fun x : f.fiber a => branch x = Z) Finset.univ)
      (by ext ⟨x, hx⟩; simp) (fun x _ => rfl)).trans
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (p := fun x : f.fiber a => branch x = Z)
        (fun x => ((f.fiberToSpecResidueField a).residueDegree x : ℚ)))
  refine ⟨FZ, ι, π, hιopen, hπeq, hπfin, hπflat, hinj, hpts, hsurj, hlenF, hdegF, ?_, ?_⟩
  · rw [hfinrankF, hdegq, hfinrankZ, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : branch x = Z
    · rw [if_pos hx, if_pos hx]
      linear_combination
        ((f.fiberToSpecResidueField a).residueDegree x : ℚ) * (hlenratio x hx)
    · rw [if_neg hx, if_neg hx]; simp
  · rw [hdegq]; exact hfinZne

end HodgeAtoms.Stack
