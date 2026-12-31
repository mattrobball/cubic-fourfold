module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.closed_substack_of_scheme
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.open_restriction_over_field
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism of separated finite-type Deligne–Mumford stacks over a field `K` admitting a
quasi-inverse up to invertible 2-cells is flat of pure relative dimension zero and induces a
bijection on rational Chow groups in every integer degree. -/
@[blueprint "eg_pair_equiv_pullback_bijective"]
theorem flatPullback_bijective_of_mutualTwoIso
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (e : StackOver.Hom X Y) (eInv : StackOver.Hom Y X)
    (he₁ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (e.left.vcomp eInv.left) (Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor))
    (he₂ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (eInv.left.vcomp e.left) (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor)) :
    ∃ (heFlat : IsFlatMorphismDMStacks e.left)
      (heDim : IsPureRelativeDimensionDMStacks e.left 0),
      ∀ k : ℤ, Function.Bijective (rationalChowFlatPullback hX hY e heFlat 0 heDim k) := by
  have heEq : ∀ b : Scheme.{u}ᵒᵖ, (e.left.app ⟨b⟩).toFunctor.IsEquivalence := fun b =>
    Functor.IsEquivalence.mk' (eInv.left.app ⟨b⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp he₁ ⟨b⟩)).symm
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp he₂ ⟨b⟩))
  have heInvEq : ∀ b : Scheme.{u}ᵒᵖ, (eInv.left.app ⟨b⟩).toFunctor.IsEquivalence := fun b =>
    Functor.IsEquivalence.mk' (e.left.app ⟨b⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp he₂ ⟨b⟩)).symm
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp he₁ ⟨b⟩))
  have heProps := fiberwiseEquiv_spaceRep_and_flatZero X.X.isGroupoid Y.X.isGroupoid e.left heEq
  have heInvProps :=
    fiberwiseEquiv_spaceRep_and_flatZero Y.X.isGroupoid X.X.isGroupoid eInv.left heInvEq
  have heFlat : IsFlatMorphismDMStacks e.left := heProps.2.2.1
  have heDim : IsPureRelativeDimensionDMStacks e.left 0 := heProps.2.2.2
  have heInvFlat : IsFlatMorphismDMStacks eInv.left := heInvProps.2.2.1
  have heInvDim : IsPureRelativeDimensionDMStacks eInv.left 0 := heInvProps.2.2.2
  -- Empty closed substack on `Spec K`, pulled back along any `Z.toBase`.
  obtain ⟨W_empty, hW_empty_sub, _⟩ :=
    closedSubstack_of_isClosed_scheme (X := Spec (CommRingCat.of K)) ∅ isClosed_empty
  have id_bij : ∀ (Z : StackOver (Spec (CommRingCat.of K))) (hZ : IsSeparatedDMFiniteType Z)
      (k : ℤ),
      let idZ : StackOver.Hom Z Z := 𝟙 (StackOver.toOver Z)
      ∃ (hidF : IsFlatMorphismDMStacks idZ.left)
        (hidD : IsPureRelativeDimensionDMStacks idZ.left 0),
        Function.Bijective (rationalChowFlatPullback hZ hZ idZ hidF 0 hidD k) := by
    intro Z hZ k idZ
    have hidEq : ∀ b : Scheme.{u}ᵒᵖ, (idZ.left.app ⟨b⟩).toFunctor.IsEquivalence := fun b =>
      inferInstanceAs (𝟭 (Z.X.toSchPseudofunctor.obj ⟨b⟩)).IsEquivalence
    have hidProps :=
      fiberwiseEquiv_spaceRep_and_flatZero Z.X.isGroupoid Z.X.isGroupoid idZ.left hidEq
    have hidF : IsFlatMorphismDMStacks idZ.left := hidProps.2.2.1
    have hidD : IsPureRelativeDimensionDMStacks idZ.left 0 := hidProps.2.2.2
    refine ⟨hidF, hidD, ?_⟩
    let Z_empty : ClosedSubstack Z.X := W_empty.inverseImage Z.toBase
    have noCycles : ∀ (l : ℤ) (W : IntegralSubstack.IntegralClosedSubstack (Z_empty.toStackOver Z)),
        W.dimension = WithBot.some (Int.toNat l : ℕ∞) → ¬ 0 ≤ l := by
      intro _ W _ _
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      have _ := W.irreducible
      obtain ⟨p⟩ := (inferInstance : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack))
      obtain ⟨⟨S, hS, x⟩, _⟩ := Quot.exists_rep p
      have hmem : Z_empty.objects.prop ⟨op S⟩ x.obj.obj := x.obj.property
      have hmem' : W_empty.objects.prop ⟨op S⟩ ((Z.toBase.app ⟨op S⟩).toFunctor.obj x.obj.obj) :=
        (ClosedSubstack.mem_inverseImage_iff W_empty Z.toBase ⟨op S⟩ x.obj.obj).mp hmem
      have hrange := hW_empty_sub S _ hmem'
      obtain ⟨R, hR, ⟨eS⟩⟩ := hS
      let _ : Field R := hR.toField
      have hne : Nonempty S := ⟨eS.inv.base (Classical.arbitrary (Spec R))⟩
      obtain ⟨s₀⟩ := hne
      exact hrange ⟨s₀, rfl⟩
    obtain ⟨hU, hj, hjdim, hbij_k⟩ :=
      stackChowOpenRestriction_bijective_overField Z hZ Z_empty k (noCycles k)
    obtain ⟨_, _, _, hbij_k0⟩ :=
      stackChowOpenRestriction_bijective_overField Z hZ Z_empty (k + (0 : ℕ)) (noCycles (k + (0 : ℕ)))
    let U := (Z_empty.openComplement Z).1
    let j := (Z_empty.openComplement Z).2
    obtain ⟨hjidF, hjidD, hcomp⟩ :=
      rationalChowFlatPullback_comp_zero hU hZ hZ j idZ hj hidF 0 hjdim hidD
    have heq_j : rationalChowFlatPullback hU hZ
        (Over.homMk (j.left ≫ idZ.left) (by rw [Category.assoc, Over.w idZ, Over.w j]))
        hjidF 0 hjidD k =
        rationalChowFlatPullback hU hZ j hj 0 hjdim k :=
      dmFlatPullbackIsoInvariance hU hZ _ j
        (Pseudofunctor.StrongTrans.rightUnitor j.left)
        hjidF hj 0 hjidD hjdim k
    have hfac : ∀ z : rationalChowGroup Z.X k,
        (rationalChowReindex (X := U.X) (Int.add_zero k))
          (rationalChowFlatPullback hU hZ j hj 0 hjdim k z) =
        (rationalChowReindex (X := U.X) (Int.add_zero k))
          ((rationalChowReindex (X := U.X) (Int.add_zero (k + ((0 : ℕ) : ℤ))))
            (rationalChowFlatPullback hU hZ j hj 0 hjdim (k + ((0 : ℕ) : ℤ))
              (rationalChowFlatPullback hZ hZ idZ hidF 0 hidD k z))) := by
      intro z
      rw [← heq_j, hcomp k z]
    have hReindexBij : ∀ {Z' : StackInGroupoids.{u}} {m n : ℤ} (h : m = n),
        Function.Bijective (rationalChowReindex (X := Z') h) := by
      intro Z' m n h; subst h; exact Function.bijective_id
    have hLeft : Function.Bijective
        (fun z => (rationalChowReindex (X := U.X) (Int.add_zero k))
          ((rationalChowReindex (X := U.X) (Int.add_zero (k + ((0 : ℕ) : ℤ))))
            (rationalChowFlatPullback hU hZ j hj 0 hjdim (k + ((0 : ℕ) : ℤ)) z))) :=
      (hReindexBij (Int.add_zero k)).comp hbij_k0
    have hCompBij : Function.Bijective
        ((fun z => (rationalChowReindex (X := U.X) (Int.add_zero k))
            ((rationalChowReindex (X := U.X) (Int.add_zero (k + ((0 : ℕ) : ℤ))))
              (rationalChowFlatPullback hU hZ j hj 0 hjdim (k + ((0 : ℕ) : ℤ)) z))) ∘
          (rationalChowFlatPullback hZ hZ idZ hidF 0 hidD k)) := by
      have hfn :
          (fun z => (rationalChowReindex (X := U.X) (Int.add_zero k))
              ((rationalChowReindex (X := U.X) (Int.add_zero (k + ((0 : ℕ) : ℤ))))
                (rationalChowFlatPullback hU hZ j hj 0 hjdim (k + ((0 : ℕ) : ℤ)) z))) ∘
            (rationalChowFlatPullback hZ hZ idZ hidF 0 hidD k) =
          fun z => (rationalChowReindex (X := U.X) (Int.add_zero k))
            (rationalChowFlatPullback hU hZ j hj 0 hjdim k z) := by
        funext z
        exact (hfac z).symm
      rw [hfn]
      exact hbij_k
    exact ⟨Function.Injective.of_comp hCompBij.1,
      fun y => by
        obtain ⟨x, hx⟩ := hCompBij.2
          ((rationalChowReindex (X := U.X) (Int.add_zero k))
            ((rationalChowReindex (X := U.X) (Int.add_zero (k + ((0 : ℕ) : ℤ))))
              (rationalChowFlatPullback hU hZ j hj 0 hjdim (k + ((0 : ℕ) : ℤ)) y)))
        exact ⟨x, hLeft.1 hx⟩⟩
  refine ⟨heFlat, heDim, fun k => ?_⟩
  -- Injectivity from `eInv ≫ e ≅ 𝟙 Y`:
  have hinj : Function.Injective (rationalChowFlatPullback hX hY e heFlat 0 heDim k) := by
    obtain ⟨hcompF, hcompD, hcomp⟩ :=
      rationalChowFlatPullback_comp_zero hY hX hY eInv e heInvFlat heFlat 0 heInvDim heDim
    obtain ⟨hidF, hidD, hidBij⟩ := id_bij Y hY k
    let idY : StackOver.Hom Y Y := 𝟙 (StackOver.toOver Y)
    have heq_id : rationalChowFlatPullback hY hY
        (Over.homMk (eInv.left ≫ e.left) (by rw [Category.assoc, Over.w e, Over.w eInv]))
        hcompF 0 hcompD k =
        rationalChowFlatPullback hY hY idY hidF 0 hidD k :=
      dmFlatPullbackIsoInvariance hY hY _ idY he₂ hcompF hidF 0 hcompD hidD k
    have hfun :
        ((rationalChowReindex (X := Y.X) (Int.add_zero (k + ((0 : ℕ) : ℤ)))).comp
          (rationalChowFlatPullback hY hX eInv heInvFlat 0 heInvDim (k + ((0 : ℕ) : ℤ)))) ∘
        (rationalChowFlatPullback hX hY e heFlat 0 heDim k) =
        rationalChowFlatPullback hY hY idY hidF 0 hidD k := by
      funext z
      change rationalChowReindex (X := Y.X) (Int.add_zero (k + ((0 : ℕ) : ℤ)))
        (rationalChowFlatPullback hY hX eInv heInvFlat 0 heInvDim (k + ((0 : ℕ) : ℤ))
          (rationalChowFlatPullback hX hY e heFlat 0 heDim k z)) = _
      rw [← hcomp k z, heq_id]
    exact Function.Injective.of_comp (by rw [hfun]; exact hidBij.1)
  -- Surjectivity from `e ≫ eInv ≅ 𝟙 X`:
  have hsurj : Function.Surjective (rationalChowFlatPullback hX hY e heFlat 0 heDim k) := by
    obtain ⟨hcompF, hcompD, hcomp⟩ :=
      rationalChowFlatPullback_comp_zero hX hY hX e eInv heFlat heInvFlat 0 heDim heInvDim
    obtain ⟨hidF, hidD, hidBij⟩ := id_bij X hX k
    let idX : StackOver.Hom X X := 𝟙 (StackOver.toOver X)
    have heq_id : rationalChowFlatPullback hX hX
        (Over.homMk (e.left ≫ eInv.left) (by rw [Category.assoc, Over.w eInv, Over.w e]))
        hcompF 0 hcompD k =
        rationalChowFlatPullback hX hX idX hidF 0 hidD k :=
      dmFlatPullbackIsoInvariance hX hX _ idX he₁ hcompF hidF 0 hcompD hidD k
    have hsurj_k0 : Function.Surjective
        (rationalChowFlatPullback hX hY e heFlat 0 heDim (k + ((0 : ℕ) : ℤ))) := by
      intro y
      let y' := (rationalChowReindex (X := X.X) (Int.add_zero (k + ((0 : ℕ) : ℤ)))) y
      obtain ⟨z, hz⟩ := hidBij.2 y'
      refine ⟨rationalChowFlatPullback hY hX eInv heInvFlat 0 heInvDim k z, ?_⟩
      have hReindexInj : ∀ {m n : ℤ} (h : m = n),
          Function.Injective (rationalChowReindex (X := X.X) h) := by
        intro m n h; subst h; exact Function.injective_id
      apply hReindexInj (Int.add_zero (k + ((0 : ℕ) : ℤ)))
      rw [← hcomp k z, heq_id]
      exact hz
    have h0 : k + ((0 : ℕ) : ℤ) = k := Int.add_zero k
    intro y
    obtain ⟨w, hw⟩ := hsurj_k0 (cast (congrArg (rationalChowGroup X.X) (by omega)) y)
    refine ⟨cast (congrArg (rationalChowGroup Y.X) h0) w, ?_⟩
    have hcast : ∀ {a b : ℤ} (hab : a = b) (u : rationalChowGroup Y.X a),
        rationalChowFlatPullback hX hY e heFlat 0 heDim b
          (cast (congrArg (rationalChowGroup Y.X) hab) u) =
        cast (congrArg (rationalChowGroup X.X) (congrArg (· + ((0 : ℕ) : ℤ)) hab))
          (rationalChowFlatPullback hX hY e heFlat 0 heDim a u) := by
      intro a b hab u
      subst hab
      rfl
    rw [hcast h0 w, hw]
    rw [cast_cast, cast_eq]
  exact ⟨hinj, hsurj⟩

end HodgeAtoms.Stack
