module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_todd
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FlatAndRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
import HodgeAtoms.Nodes.«def».scheme_grr.family_structure
import HodgeAtoms.Nodes.«def».scheme_grr.regular_base_change
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.PicardDescent
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.Vanishing
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Pullback
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry (projectiveSpaceOver projectiveSpaceOverMap
  isPullback_projectiveSpaceOverMap derivedPushforwardModules RelativeDimension)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- Riemann--Roch for a family of nodal curves `q' : W ⟶ T` which is a base change along
`t : T ⟶ V` of a family `q : X ⟶ V` embedded in a projective space over `V`, in each degree `p`:
`ch_p(Rq'_* G) ∩ β` is the pushforward of the products of the Chern character of `G` with the nodal
operators. -/
theorem nodalFamily_square (C : ChowSituation.{u}) {X V T W : Scheme.{u}} (sV : V ⟶ C.S)
    [LocallyOfFiniteType sV] [CompactSpace V] (q : X ⟶ V) [Flat q] [IsProper q]
    (hq : RelativeDimension q 1) (r : ℕ)
    (i : X ⟶ projectiveSpaceOver (r + 1) V) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver (r + 1) V ↘ V) = q)
    (hreg : IsRegularClosedImmersionOfCodim i r) (D : NodalResolution X r (r + 2))
    (eN : D.normal ≅ dualSheaf (conormalModule i))
    (eL : D.hyper ≅ (Scheme.Modules.pullback i).obj (twistOver (r + 1) V 1))
    (t : T ⟶ V) [LocallyOfFiniteType t] [CompactSpace T] (k : W ⟶ X) (q' : W ⟶ T)
    (sqW : IsPullback k q' q t) [LocallyOfFiniteType k] [Flat q'] [IsProper q']
    (hT : RelativeDimension q' 1)
    (G : W.Modules) [IsFiniteLocallyFree.{u, u, u} G]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback k).obj D.dualizing)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc k)).obj D.branchSeq.X₁)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc k)).obj D.branchSeq.X₃)]
    (hG : HasDefinedChernClasses ((derivedPushforwardModules q').obj
      ((DerivedCategory.singleFunctor W.Modules 0).obj G))) (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (t ≫ sV) j) :
    have h : q' ≫ t ≫ sV = k ≫ q ≫ sV := by
      rw [← Category.assoc, ← sqW.w, Category.assoc]
    rationalChowCap C (gysinSystemOfInvertible C) (t ≫ sV) p
        (perfectChernCharacterComponent C (t ≫ sV) hG p) β =
      rationalProperChowPushforward C (k ≫ q ≫ sV) (t ≫ sV)
        (f := q') h
        (∑ a ∈ Finset.HasAntidiagonal.antidiagonal (p + 1),
          rationalChowCap C (gysinSystemOfInvertible C) (k ≫ q ≫ sV) a.1
            (chernCharacterOfFiniteLocallyFree C (k ≫ q ≫ sV) G a.1)
            (nodalOperator C (q ≫ sV) D k a.2
              (rationalProperChowPushforward C (q' ≫ t ≫ sV)
                (k ≫ q ≫ sV) (f := 𝟙 _) (by rw [Category.id_comp, h])
                (flatPull C (t ≫ sV) q' 1 hT β)))) := by
  intro h
  have flf : ∀ {T : Scheme.{u}} {E : T.Modules} (n : ℕ),
      IsFiniteLocallyFreeOfRank.{u, u, u} E n → IsFiniteLocallyFree.{u, u, u} E := fun n h =>
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ n
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian sV
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (t ≫ sV)
  let b := projectiveSpaceOverMap (r + 1) t
  let f := projectiveSpaceOver (r + 1) V ↘ V
  let f' := projectiveSpaceOver (r + 1) T ↘ T
  have : IsLocallyNoetherian (projectiveSpaceOver (r + 1) V) :=
    LocallyOfFiniteType.isLocallyNoetherian (f ≫ sV)
  have : IsLocallyNoetherian (projectiveSpaceOver (r + 1) T) :=
    LocallyOfFiniteType.isLocallyNoetherian (f' ≫ t ≫ sV)
  have sq' : IsPullback b f' f t := isPullback_projectiveSpaceOverMap (r + 1) t
  let i' : W ⟶ projectiveSpaceOver (r + 1) T :=
    sq'.lift (k ≫ i) q'
      (by rw [Category.assoc, hi, sqW.w])
  have hi1 : i' ≫ b = k ≫ i := sq'.lift_fst _ _ _
  have hi2 : i' ≫ f' = q' := sq'.lift_snd _ _ _
  have big : IsPullback k (i' ≫ f') (i ≫ f) t := by
    rw [hi2, hi]; exact sqW
  have sq : IsPullback k i' i b := IsPullback.of_bot big hi1.symm sq'
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback sq ‹_›
  have : Flat (i ≫ f) := by rw [hi]; infer_instance
  have hreg' : IsRegularClosedImmersionOfCodim i' r :=
    isRegularClosedImmersionOfCodim_baseChange i f hreg i' f' k b t sq sq'
  obtain ⟨ec⟩ := conormalModule_baseChange i hreg i' hreg' k b sq
  have hN := flf r D.normal_rank
  have hL := flf 1 D.hyper_rank
  have hc : IsFiniteLocallyFree.{u, u, u} (conormalModule i) :=
    flf r hreg.isFiniteLocallyFreeOfRank_conormalModule
  have hN' := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme
    k _ hN
  have hL' := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme
    k _ hL
  have eN' : (Scheme.Modules.pullback k).obj D.normal ≅
      dualSheaf (conormalModule i') :=
    (Scheme.Modules.pullback k).mapIso eN ≪≫
      Stacks.FundamentalGroup.pullbackDualSheafIso k (conormalModule i) hc ≪≫
      Stacks.SheafOfModules.dualSheafIso _ _ ec
  have eL' : (Scheme.Modules.pullback k).obj D.hyper ≅
      (Scheme.Modules.pullback i').obj (twistOver (r + 1) T 1) :=
    (Scheme.Modules.pullback k).mapIso eL ≪≫
      (Scheme.Modules.pullbackComp k i).app _ ≪≫
      (Scheme.Modules.pullbackCongr hi1.symm).app _ ≪≫
      ((Scheme.Modules.pullbackComp i' b).app _).symm ≪≫
      (Scheme.Modules.pullback i').mapIso
        (Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.twistOverPullbackIso
          (r + 1) t 1)
  have hT1 : IsFiniteLocallyFree.{u, u, u} (twistOver (r + 1) T 1) :=
    flf 1 (isFiniteLocallyFreeOfRank_one_of_isInvertible _)
  have hcX : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  have hcXT : CompactSpace W :=
    QuasiCompact.compactSpace_of_compactSpace q'
  refine (family_structure C (t ≫ sV) q' r 1 hT i' hi2 hreg' _ _ G eN' eL' hG p β
    (k ≫ q ≫ sV) h).trans ?_
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  exact congrArg _ (LinearMap.congr_fun
    (nodalTodd C (q ≫ sV) D k a.2) _)

/-- Riemann--Roch for a family of nodal curves over `T` which is pulled back along `t : T ⟶ V`
from a family `q : X ⟶ V` embedded in a projective space over `V`, in each degree `p`:
`ch_p(Rq_* G) ∩ β` is the pushforward of the products of the Chern character of `G` with the nodal
operators. -/
@[blueprint "scheme_grr.nodal_family"]
theorem nodalFamily (C : ChowSituation.{u}) {X V T : Scheme.{u}} (sV : V ⟶ C.S)
    [LocallyOfFiniteType sV] [CompactSpace V] (q : X ⟶ V) [Flat q] [IsProper q]
    (hq : RelativeDimension q 1) (r : ℕ)
    (i : X ⟶ projectiveSpaceOver (r + 1) V) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver (r + 1) V ↘ V) = q)
    (hreg : IsRegularClosedImmersionOfCodim i r) (D : NodalResolution X r (r + 2))
    (eN : D.normal ≅ dualSheaf (conormalModule i))
    (eL : D.hyper ≅ (Scheme.Modules.pullback i).obj (twistOver (r + 1) V 1))
    (t : T ⟶ V) [LocallyOfFiniteType t] [CompactSpace T]
    (hT : RelativeDimension (pullback.snd q t) 1)
    (G : (pullback q t).Modules) [IsFiniteLocallyFree.{u, u, u} G]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback (pullback.fst q t)).obj D.dualizing)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc (pullback.fst q t))).obj D.branchSeq.X₁)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc (pullback.fst q t))).obj D.branchSeq.X₃)]
    (hG : HasDefinedChernClasses ((derivedPushforwardModules (pullback.snd q t)).obj
      ((DerivedCategory.singleFunctor (pullback q t).Modules 0).obj G))) (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (t ≫ sV) j) :
    have h : pullback.snd q t ≫ t ≫ sV = pullback.fst q t ≫ q ≫ sV := by
      rw [← Category.assoc, ← pullback.condition, Category.assoc]
    rationalChowCap C (gysinSystemOfInvertible C) (t ≫ sV) p
        (perfectChernCharacterComponent C (t ≫ sV) hG p) β =
      rationalProperChowPushforward C (pullback.fst q t ≫ q ≫ sV) (t ≫ sV)
        (f := pullback.snd q t) h
        (∑ a ∈ Finset.HasAntidiagonal.antidiagonal (p + 1),
          rationalChowCap C (gysinSystemOfInvertible C) (pullback.fst q t ≫ q ≫ sV) a.1
            (chernCharacterOfFiniteLocallyFree C (pullback.fst q t ≫ q ≫ sV) G a.1)
            (nodalOperator C (q ≫ sV) D (pullback.fst q t) a.2
              (rationalProperChowPushforward C (pullback.snd q t ≫ t ≫ sV)
                (pullback.fst q t ≫ q ≫ sV) (f := 𝟙 _) (by rw [Category.id_comp, h])
                (flatPull C (t ≫ sV) (pullback.snd q t) 1 hT β)))) := by
  exact nodalFamily_square C sV q hq r i hi hreg D eN eL t _ _ (IsPullback.of_hasPullback q t) hT G hG p β

end HodgeAtoms.SchemeGRR
