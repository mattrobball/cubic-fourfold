module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transport_class
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bundle_total_map_of_pullback
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Place a closed representative in the specified fibre product, keeping
the universal-section comparison with the pulled bundle. -/
theorem regularSpecialization_transportToProduct {K : Type} [Field K]
    {X X' P : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hP : IsSeparatedDMFiniteType P)
    (g : StackOver.Hom X' X) (hg : IsClosedImmersion g.left)
    (n : ℕ) (M : StackFiniteLocallyFreeModule X.X)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 n M)
    (U : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 n
      (stackFiniteLocallyFree_pullback g.left M)) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨V₁.total, V₁.proj.vcomp X.toBase⟩
    let W : StackOver (Spec (CommRingCat.of K)) := ⟨U.total, U.proj.vcomp X'.toBase⟩
    let π : StackOver.Hom V X := Over.homMk V₁.proj rfl
    let r : StackOver.Hom W X' := Over.homMk U.proj rfl
    ∀ (s : StackOver.Hom P V) (q : StackOver.Hom P X')
      (_ : IsTwoCartesian s.left q.left π.left g.left)
      (hW : IsSeparatedDMFiniteType W)
      (hq : IsFlatMorphismDMStacks q.left) (hr : IsFlatMorphismDMStacks r.left)
      (dq : IsPureRelativeDimensionDMStacks q.left n)
      (dr : IsPureRelativeDimensionDMStacks r.left n)
      (k : ℤ) (z : rationalChowGroup X'.X k) (CF : ClosedSubstack W.X),
      rationalChowFlatPullback hW hX' r hr n dr k z =
        closedSubstackFundamentalChowClass W hW CF (k + n) →
      ∃ (t : StackOver.Hom W V) (φ : StackOver.Hom W P) (R : ClosedSubstack P.X),
        t.left.vcomp V₁.proj = U.proj.vcomp g.left ∧
        (∀ y : U.total.toSchPseudofunctor.CoGrothendieck,
          HEq (V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map t.left).obj y)))
            (U.universal.1 (op y))) ∧
        φ.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (φ.left.vcomp s.left) t.left) ∧
        R.inverseImage φ.left = CF ∧
        rationalChowFlatPullback hP hX' q hq n dq k z =
          closedSubstackFundamentalChowClass P hP R (k + n) := by
  intro V W π r s q hs hW hq hr dq dr k z CF hz
  obtain ⟨u, hover, ht, hsec⟩ := exists_bundleTotalMap_of_pullback hX.1 hX'.1 g.left M V₁ U
  let t : StackOver.Hom W V := Over.homMk u (by
    change u.vcomp (V₁.proj.vcomp X.toBase) = U.proj.vcomp X'.toBase
    refine (strongTrans_vcomp_assoc u V₁.proj X.toBase).symm.trans ?_
    refine (congrArg (·.vcomp X.toBase) hover).trans ?_
    exact (strongTrans_vcomp_assoc U.proj g.left X.toBase).trans
      (congrArg (U.proj.vcomp ·) (Over.w g)))
  obtain ⟨φ_W, he, _, ⟨ε⟩⟩ :=
    exists_equiv_over_of_isTwoCartesian (A := W) (P' := P) (W := X')
      (P := V.X) (D := X.X) (r := π.left) (b := g.left) t.left r s.left q ht hs
  obtain ⟨ψ, _, ⟨cellψφ⟩, ⟨cellφψ⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv φ_W he
  let ψm : StackInGroupoids.Hom P.X W.X := ψ.left
  let φWm : StackInGroupoids.Hom W.X P.X := φ_W.left
  let CFW₁ : ClosedSubstack P.X := CF.inverseImage ψm
  have hCF_inv : CFW₁.inverseImage φWm = CF := by
    apply le_antisymm
    · rw [ClosedSubstack.le_iff]
      intro T x hx
      have hx1 : CFW₁.objects.prop T ((φWm.app T).toFunctor.obj x) :=
        (ClosedSubstack.mem_inverseImage_iff CFW₁ φWm T x).mp hx
      have hx1' : (CF.inverseImage ψm).objects.prop T
          ((φWm.app T).toFunctor.obj x) := by
        simpa only [CFW₁] using hx1
      have hx2 : CF.objects.prop T
          ((ψm.app T).toFunctor.obj ((φWm.app T).toFunctor.obj x)) :=
        (ClosedSubstack.mem_inverseImage_iff CF ψm T _).mp hx1'
      let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellφψ T)
      have := CF.isClosedUnderIsomorphisms
      have := Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
        (P := CF.objects) T
      exact (CF.objects.prop T).prop_of_iso (e.app x) hx2
    · rw [ClosedSubstack.le_iff]
      intro T x hx
      rw [ClosedSubstack.mem_inverseImage_iff]
      have hx1 : (CF.inverseImage ψm).objects.prop T
          ((φWm.app T).toFunctor.obj x) := by
        rw [ClosedSubstack.mem_inverseImage_iff]
        let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellφψ T)
        have := CF.isClosedUnderIsomorphisms
        have := Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
          (P := CF.objects) T
        exact (CF.objects.prop T).prop_of_iso (e.app x).symm hx
      simpa only [CFW₁] using hx1
  refine ⟨t, φ_W, CFW₁, hover, hsec, he, ⟨ε⟩, hCF_inv, ?_⟩
  apply regularSpecialization_transportClass hX' hP hW g hg π s t q r hs ht φ_W he ε
    n hq hr dq dr k z CFW₁
  rw [hCF_inv]
  exact hz

end HodgeAtoms.Stack
