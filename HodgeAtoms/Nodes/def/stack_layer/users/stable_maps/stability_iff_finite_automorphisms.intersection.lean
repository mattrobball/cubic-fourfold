module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalTails.RationalTail
public import StacksFrontier.AlgebraicGeometry.Curves.IsNode
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.Geometric
public import StacksFrontier.Topology.Dimension.Equidimensional
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionComponentStalks
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionNodes
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionLocalStructure
import StacksFrontier.AlgebraicGeometry.Curves.NodalVectorFieldsEquivalence
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.Intersection
import StacksFrontier.AlgebraicGeometry.Curves.NodalDichotomy
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import StacksFrontier.AlgebraicGeometry.Curves.Node.Multicross
import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
import StacksFrontier.RingTheory.RegularLocalRing.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.GenericFlatness.ImageStratification
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.FormalArcs.Termination
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.nodal_bridge»
import Hironaka.Algebra.RegularSmooth.SmoothAt
import StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.StructureSheaf

/-!
# The intersection of a component with its complementary curve: reduced, nonsmooth, and fixed pointwise implies fixed as a morphism

For a one-dimensional equidimensional nodal curve `X` over an algebraically closed field `K`
and a reduced equidimensional one-dimensional closed subscheme cut out by `I`, the
scheme-theoretic intersection of `I.subscheme` with its complementary curve is reduced
(Stacks, Tag 0E38, clause (2)(a): it is a disjoint union of spectra of finite separable
extensions of `K`, hence of `Spec K` itself), its points are nodes of `X`, hence lie outside
the smooth locus of `X -> Spec K`, and consequently an automorphism of `I.subscheme` over
`K` that fixes every point above a nonsmooth point of `X` fixes the inclusion of the
intersection as a morphism. The last clause is exactly the fixing hypothesis of
`HodgeAtoms.Stack.existsUnique_closedGlueAut`, the closed-gluing step for the converse
direction of `def.stack_layer.users.stable_maps.stability_iff_finite_automorphisms`
(assessment #392, step 5). No genus hypothesis is needed for these intersection facts.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

noncomputable section

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))] [AlgebraicGeometry.IsReduced X]

omit [AlgebraicGeometry.IsReduced X] in
/-- A node of a nodal curve over an algebraically closed field is not a smooth point: a
smooth point has regular local ring, hence (after base change to an algebraic closure,
which is an isomorphism here) a domain completion, while a node's completion is the
two-branch multicross ring, in which the two branch variables are nonzero with product
zero. -/
theorem notMem_smoothLocus_of_isNode
    (x : X)
    (hx : Stacks.Curves.IsNode K X x) :
    x ∉ (X ↘ Spec (.of K)).smoothLocus := by
  intro hxmem
  -- Smoothness at `x` in the infinitesimal-lifting sense, from the smooth locus.
  have hsm : Stacks.InfinitesimalLifting.SmoothAt (X ↘ Spec (.of K)) x := by
    obtain ⟨U, hxU, hU⟩ := (Scheme.Hom.mem_smoothLocus_iff_exists_smooth _).mp hxmem
    refine ⟨U, hxU, ?_⟩
    haveI : IsIso ((⊤ : (Spec (.of K)).Opens).ι) :=
      Stacks.AlgebraicGeometry.isIso_ι_of_eq_top rfl
    have hcomp : Smooth ((X ↘ Spec (.of K)).resLE ⊤ U
        (show U ≤ (X ↘ Spec (.of K)) ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) from le_top) ≫
        (⊤ : (Spec (.of K)).Opens).ι) := by
      rw [Scheme.Hom.resLE_comp_ι]
      exact hU
    have hcomp' := MorphismProperty.comp_mem @Smooth _ _ hcomp
      (inferInstance : Smooth (inv (⊤ : (Spec (.of K)).Opens).ι))
    rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hcomp'
  have hregX : IsRegularLocalRing (X.presheaf.stalk x) :=
    Stacks.Curves.isRegularLocalRing_stalk_of_smoothAt K _ hsm
  -- The node data after base change to an algebraic closure.
  obtain ⟨-, xbar, hxbar, -, ⟨eAlg⟩⟩ := hx
  -- The base-change morphism is an isomorphism, since `K` is algebraically closed.
  have hbij : Function.Bijective (algebraMap K (AlgebraicClosure K)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) :=
    isIso_SpecMap_iff.2 hbij
  -- Hence the pullback projection is an isomorphism, and transport regularity to its stalk.
  haveI : IsIso (pullback.fst (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) := inferInstance
  let φiso : pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ≅ X :=
    asIso (pullback.fst _ _)
  haveI : IsIso (φiso.hom.stalkMap xbar) :=
    Stacks.AlgebraicGeometry.isIso_stalkMap_hom_of_iso φiso xbar
  let eC := asIso (φiso.hom.stalkMap xbar)
  let ψ : X.presheaf.stalk (φiso.hom.base xbar) ≃+*
      (pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).presheaf.stalk xbar :=
    { toFun := eC.hom.hom
      invFun := eC.inv.hom
      left_inv := fun a => by
        simpa using CategoryTheory.congr_fun eC.inv_hom_id a
      right_inv := fun a => by
        simpa using CategoryTheory.congr_fun eC.hom_inv_id a
      map_mul' := fun a b => by simp
      map_add' := fun a b => by simp }
  have hregX' : IsRegularLocalRing (X.presheaf.stalk (φiso.hom.base xbar)) := by
    rw [show φiso.hom.base xbar = x from hxbar]
    exact hregX
  haveI : IsRegularLocalRing
      ((pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).presheaf.stalk
        xbar) :=
    IsRegularLocalRing.of_ringEquiv ψ
  letI : Algebra (AlgebraicClosure K)
      ((pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).presheaf.stalk
        xbar) :=
    (((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv ≫
      (pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).appTop ≫
      (pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).presheaf.germ
        ⊤ xbar trivial).hom).toAlgebra
  haveI : IsRegularLocalRing (AdicCompletion
      (IsLocalRing.maximalIdeal
        ((pullback (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).presheaf.stalk
          xbar))
      ((pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).presheaf.stalk
        xbar)) :=
    Stacks.isRegularLocalRing_iff_adicCompletion_maximalIdeal.mp inferInstance
  haveI : IsDomain (AdicCompletion
      (IsLocalRing.maximalIdeal
        ((pullback (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).presheaf.stalk
          xbar))
      ((pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).presheaf.stalk
        xbar)) :=
    Stacks.IsRegularLocalRing.isDomain _
  -- But the multicross ring in two branches is not a domain.
  let a : ↥(Stacks.Curves.multicross (AlgebraicClosure K) 2) :=
    ⟨Stacks.Curves.branchSubst 0, by
      rw [Stacks.Curves.mem_multicross]
      intro i j
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [Stacks.Curves.branchSubst, hi, hj]⟩
  let b : ↥(Stacks.Curves.multicross (AlgebraicClosure K) 2) :=
    ⟨Stacks.Curves.branchSubst 1, by
      rw [Stacks.Curves.mem_multicross]
      intro i j
      by_cases hi : i = 1 <;> by_cases hj : j = 1 <;>
        simp [Stacks.Curves.branchSubst, hi, hj]⟩
  have ha : a ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : ↥(Stacks.Curves.multicross (AlgebraicClosure K) 2) => z.1 0) h
    simp [a, Stacks.Curves.branchSubst] at h0
  have hb : b ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : ↥(Stacks.Curves.multicross (AlgebraicClosure K) 2) => z.1 1) h
    simp [b, Stacks.Curves.branchSubst] at h0
  have hab : a * b = 0 := by
    apply Subtype.ext
    funext j
    fin_cases j <;> simp [a, b, Stacks.Curves.branchSubst]
  have hmul : eAlg.symm a * eAlg.symm b = 0 := by
    rw [← map_mul, hab, map_zero]
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h | h
  · exact ha (by rw [← eAlg.apply_symm_apply a, h, map_zero])
  · exact hb (by rw [← eAlg.apply_symm_apply b, h, map_zero])

omit [IsAlgClosed K] [AlgebraicGeometry.IsReduced X] in
/-- Every point of the scheme-theoretic intersection of a reduced equidimensional
one-dimensional closed subcurve with its complementary curve is a node of the ambient
curve (Stacks, Tag 0E38). -/
theorem isNode_subschemeι_intersectionWithComplementaryCurve
    (hdim : topologicalKrullDim X = 1) (heq : Stacks.TopologicalSpace.Equidimensional X)
    (hnodal : Stacks.Curves.HasAtWorstNodalSingularities K X)
    (I : X.IdealSheafData) [AlgebraicGeometry.IsReduced I.subscheme]
    (hIeq : Stacks.TopologicalSpace.Equidimensional I.subscheme)
    (hIdim : topologicalKrullDim I.subscheme = 1)
    (w : (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subscheme) :
    Stacks.Curves.IsNode K X ((Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subschemeι w) :=
  Stacks.Curves.isNode_of_mem_intersection_complementaryCurve heq hdim hnodal I hIeq hIdim w

omit [AlgebraicGeometry.IsReduced X] in
/-- Every point of the scheme-theoretic intersection of a reduced equidimensional
one-dimensional closed subcurve with its complementary curve lies outside the smooth locus
of the ambient curve. -/
theorem notMem_smoothLocus_subschemeι_intersectionWithComplementaryCurve
    (hdim : topologicalKrullDim X = 1) (heq : Stacks.TopologicalSpace.Equidimensional X)
    (hnodal : Stacks.Curves.HasAtWorstNodalSingularities K X)
    (I : X.IdealSheafData) [AlgebraicGeometry.IsReduced I.subscheme]
    (hIeq : Stacks.TopologicalSpace.Equidimensional I.subscheme)
    (hIdim : topologicalKrullDim I.subscheme = 1)
    (w : (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subscheme) :
    (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subschemeι w ∉
      (X ↘ Spec (.of K)).smoothLocus :=
  notMem_smoothLocus_of_isNode _
    (isNode_subschemeι_intersectionWithComplementaryCurve hdim heq hnodal I hIeq hIdim w)

omit [IsAlgClosed K] [AlgebraicGeometry.IsReduced X] in
/-- The scheme-theoretic intersection of a reduced equidimensional one-dimensional closed
subcurve of a nodal curve with its complementary curve is reduced (Stacks, Tag 0E38,
clause (2)(a): at each of its points the cutting ideal has stalk the maximal ideal, so the
local ring there is a field). -/
theorem isReduced_intersectionWithComplementaryCurve_subscheme
    (hdim : topologicalKrullDim X = 1) (heq : Stacks.TopologicalSpace.Equidimensional X)
    (hnodal : Stacks.Curves.HasAtWorstNodalSingularities K X)
    (I : X.IdealSheafData) [AlgebraicGeometry.IsReduced I.subscheme]
    (hIeq : Stacks.TopologicalSpace.Equidimensional I.subscheme)
    (hIdim : topologicalKrullDim I.subscheme = 1) :
    AlgebraicGeometry.IsReduced (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subscheme := by
  have htau : ∀ x : X, (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I)) x =
      Stacks.AlgebraicGeometry.IdealSheafData.stalk (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I) x := by
    intro x
    rw [Scheme.IdealSheafData.stalkIdeal_eq_map _
      ⟨_, isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx x))⟩ x
      (X.affineCover.covers x)]
    exact (Stacks.AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ x _ (X.affineCover.covers x)).symm
  haveI : ∀ w : (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subscheme,
      _root_.IsReduced ((Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subscheme.presheaf.stalk w) := by
    intro w
    have hmax : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I))
        ((Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subschemeι w) =
        IsLocalRing.maximalIdeal
          (X.presheaf.stalk ((Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subschemeι w)) := by
      rw [htau]
      exact (Stacks.Curves.isDiscrete_and_residueField_intersectionWithComplementaryCurve
        heq hdim hnodal I hIeq hIdim).2 w |>.1
    let e := (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).stalkQuotientStalkIdealEquiv w
    rw [hmax] at e
    exact isReduced_of_injective e.symm.toRingHom e.symm.injective
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk _

/-- Uniqueness of a morphism `Spec L ⟶ Y` over `Spec K` with `L` finite over the
algebraically closed field `K`, given its underlying point: transporting along the
`K`-isomorphism `K ≃ L` reduces to uniqueness of sections over `Spec K`
(`HodgeAtoms.Stack.eq_of_apply_closedPoint_eq_of_comp_eq_id`). -/
theorem eq_of_comp_eq_specMap_algebraMap_apply_eq
    {L : Type u} [Field L] [Algebra K L] [Module.Finite K L]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (.of K)}
    {f g : Spec (.of L) ⟶ Y}
    (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (hg : g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (h : f (IsLocalRing.closedPoint L) = g (IsLocalRing.closedPoint L)) :
    f = g := by
  have hbij : Function.Bijective (algebraMap K L) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    isIso_SpecMap_iff.2 hbij
  let e : K ≃+* L := RingEquiv.ofBijective (algebraMap K L) hbij
  have h1 : e.symm.toRingHom.comp (algebraMap K L) = RingHom.id K := by
    ext a
    exact e.symm_apply_apply a
  have h2 : (algebraMap K L).comp e.symm.toRingHom = RingHom.id L := by
    ext a
    exact e.apply_symm_apply a
  set σ : Spec (.of K) ⟶ Spec (.of L) :=
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) with hσdef
  haveI : IsIso σ := by
    refine ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap K L)), ?_, ?_⟩⟩
    · rw [hσdef]
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [h1]
      simp
    · rw [hσdef]
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [h2]
      simp
  have hf' : (σ ≫ f) ≫ p = 𝟙 _ := by
    rw [Category.assoc, hf, hσdef]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [h1]
    simp
  have hg' : (σ ≫ g) ≫ p = 𝟙 _ := by
    rw [Category.assoc, hg, hσdef]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [h1]
    simp
  have h' : (σ ≫ f) (IsLocalRing.closedPoint K) = (σ ≫ g) (IsLocalRing.closedPoint K) := by
    show f (σ (IsLocalRing.closedPoint K)) = g (σ (IsLocalRing.closedPoint K))
    rw [Subsingleton.elim (σ (IsLocalRing.closedPoint K)) (IsLocalRing.closedPoint L)]
    exact h
  exact (cancel_epi σ).mp (eq_of_apply_closedPoint_eq_of_comp_eq_id hf' hg' h')

omit [AlgebraicGeometry.IsReduced X] in
/-- **The gluing premise.** An automorphism of `I.subscheme` over `K` that fixes every
point above a nonsmooth point of `X` fixes the inclusion of the scheme-theoretic
intersection with the complementary curve as a morphism. This is the fixing hypothesis of
`HodgeAtoms.Stack.existsUnique_closedGlueAut`. -/
theorem inclusion_intersectionWithComplementaryCurve_comp_eq_of_pointwiseFixing
    (hdim : topologicalKrullDim X = 1) (heq : Stacks.TopologicalSpace.Equidimensional X)
    (hnodal : Stacks.Curves.HasAtWorstNodalSingularities K X)
    (I : X.IdealSheafData) [AlgebraicGeometry.IsReduced I.subscheme]
    (hIeq : Stacks.TopologicalSpace.Equidimensional I.subscheme)
    (hIdim : topologicalKrullDim I.subscheme = 1)
    (α : Aut I.subscheme)
    (hαK : α.asIso.hom ≫ I.subschemeι ≫ (X ↘ Spec (.of K)) =
      I.subschemeι ≫ (X ↘ Spec (.of K)))
    (hfix : ∀ y : I.subscheme, I.subschemeι y ∉ (X ↘ Spec (.of K)).smoothLocus →
      α.asIso.hom y = y) :
    Scheme.IdealSheafData.inclusion (I := I)
        (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I) le_sup_left ≫ α.asIso.hom =
      Scheme.IdealSheafData.inclusion (I := I)
        (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I) le_sup_left := by
  obtain ⟨ι, Lf, hLf, hAlg, hfin, e, he⟩ :=
    Stacks.Curves.exists_iso_sigma_spec_intersectionWithComplementaryCurve
      heq hdim hnodal I hIeq hIdim
  let incl : (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subscheme ⟶ I.subscheme :=
    Scheme.IdealSheafData.inclusion (I := I)
      (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I) le_sup_left
  apply (cancel_epi e.hom).mp
  apply Sigma.hom_ext
  intro i
  letI : Field (Lf i) := hLf i
  letI : Algebra K (Lf i) := hAlg i
  letI : Module.Finite K (Lf i) := (hfin i).1
  have hincl : incl ≫ I.subschemeι =
      (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι le_sup_left
  have hfK : (Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl) ≫
        I.subschemeι ≫ (X ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Lf i))) := by
    calc (Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl) ≫
          I.subschemeι ≫ (X ↘ Spec (.of K))
        = Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫
            (incl ≫ I.subschemeι) ≫ (X ↘ Spec (.of K)) := by
          simp [Category.assoc]
      _ = Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫
            (Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal I).subschemeι ≫
            (X ↘ Spec (.of K)) := by
          rw [hincl]
      _ = Spec.map (CommRingCat.ofHom (algebraMap K (Lf i))) := he i
  have hgK : ((Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl) ≫ α.asIso.hom) ≫
        I.subschemeι ≫ (X ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Lf i))) := by
    calc ((Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl) ≫ α.asIso.hom) ≫
          I.subschemeι ≫ (X ↘ Spec (.of K))
        = (Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl) ≫
            (α.asIso.hom ≫ I.subschemeι ≫ (X ↘ Spec (.of K))) := by
          simp [Category.assoc]
      _ = (Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl) ≫
            I.subschemeι ≫ (X ↘ Spec (.of K)) := by
          rw [hαK]
      _ = Spec.map (CommRingCat.ofHom (algebraMap K (Lf i))) := hfK
  have hpt : (Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl)
        (IsLocalRing.closedPoint (Lf i)) =
      ((Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl) ≫ α.asIso.hom)
        (IsLocalRing.closedPoint (Lf i)) := by
    show (Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl)
        (IsLocalRing.closedPoint (Lf i)) =
      α.asIso.hom ((Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl)
        (IsLocalRing.closedPoint (Lf i)))
    symm
    apply hfix
    show ((incl ≫ I.subschemeι)
        ((Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom)
          (IsLocalRing.closedPoint (Lf i)))) ∉ (X ↘ Spec (.of K)).smoothLocus
    rw [hincl]
    exact notMem_smoothLocus_subschemeι_intersectionWithComplementaryCurve
      hdim heq hnodal I hIeq hIdim _
  have hfg := eq_of_comp_eq_specMap_algebraMap_apply_eq (f :=
      Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl)
    (g := (Sigma.ι (fun i => Spec (.of (Lf i))) i ≫ e.hom ≫ incl) ≫ α.asIso.hom)
    (p := I.subschemeι ≫ (X ↘ Spec (.of K)))
    (by simpa [Category.assoc] using hfK) (by simpa [Category.assoc] using hgK) hpt
  simpa [Category.assoc] using hfg.symm

omit [AlgebraicGeometry.IsReduced X] in
/-- The gluing premise for an irreducible component subscheme of a curve over `Spec K`,
with at-worst-nodal singularities in Tau Ceti's sense transported to the Stacks notion by
`HodgeAtoms.Stack.hasAtWorstNodalSingularities_of_tauCetiAtWorstNodal`. -/
theorem inclusion_intersectionWithComplementaryCurve_comp_eq_of_pointwiseFixing_irreducibleComponentIdeal
    (hdim : topologicalKrullDim X = 1) (heq : Stacks.TopologicalSpace.Equidimensional X)
    (hnodal : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (X ↘ Spec (.of K)))
    (E : irreducibleComponents X)
    (α : Aut (Stacks.AlgebraicGeometry.irreducibleComponentIdeal E).subscheme)
    (hαK : α.asIso.hom ≫ (Stacks.AlgebraicGeometry.irreducibleComponentIdeal E).subschemeι ≫ (X ↘ Spec (.of K)) =
      (Stacks.AlgebraicGeometry.irreducibleComponentIdeal E).subschemeι ≫ (X ↘ Spec (.of K)))
    (hfix : ∀ y : (Stacks.AlgebraicGeometry.irreducibleComponentIdeal E).subscheme,
      (Stacks.AlgebraicGeometry.irreducibleComponentIdeal E).subschemeι y ∉ (X ↘ Spec (.of K)).smoothLocus →
      α.asIso.hom y = y) :
    Scheme.IdealSheafData.inclusion (I := Stacks.AlgebraicGeometry.irreducibleComponentIdeal E)
        (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal (Stacks.AlgebraicGeometry.irreducibleComponentIdeal E))
        le_sup_left ≫ α.asIso.hom =
      Scheme.IdealSheafData.inclusion (I := Stacks.AlgebraicGeometry.irreducibleComponentIdeal E)
        (J := Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal (Stacks.AlgebraicGeometry.irreducibleComponentIdeal E))
        le_sup_left := by
  have hnodalSt := hasAtWorstNodalSingularities_of_tauCetiAtWorstNodal (K := K) hdim hnodal
  have hsupp : ((Stacks.AlgebraicGeometry.irreducibleComponentIdeal E).support : Set X) = E.val := by
    have h := Stacks.GenericFlatness.support_vanishingIdeal
      (⟨E.val, isClosed_of_mem_irreducibleComponents E.val E.property⟩ :
        TopologicalSpace.Closeds X)
    exact congrArg (fun C : TopologicalSpace.Closeds X => (C : Set X)) h
  have hIdim : topologicalKrullDim (Stacks.AlgebraicGeometry.irreducibleComponentIdeal E).subscheme = 1 :=
    Stacks.Curves.topologicalKrullDim_eq_one_of_support_mem_irreducibleComponents
      (k := K) heq hdim _ (by rw [hsupp]; exact E.property)
  have hIeq : Stacks.TopologicalSpace.Equidimensional (Stacks.AlgebraicGeometry.irreducibleComponentIdeal E).subscheme := by
    apply Stacks.TopologicalSpace.Equidimensional.of_homeomorph
      (Stacks.Chow.subschemeHomeoSupport _)
    rw [hsupp]
    exact (Stacks.IsPreirreducible.equidimensional E.property.1.isPreirreducible)
  exact inclusion_intersectionWithComplementaryCurve_comp_eq_of_pointwiseFixing
    hdim heq hnodalSt _ hIeq hIdim α hαK hfix

end

end HodgeAtoms.Stack
