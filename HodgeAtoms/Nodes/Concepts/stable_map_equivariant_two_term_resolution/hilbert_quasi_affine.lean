module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.embedded_quasi_affine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.hilbert_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.ample_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.relativelyAmple_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpRationalSingularity
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Hironaka.Scheme.ProjectiveBundle.Proper

public section
open CategoryTheory Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.BihomogeneousHilbert HodgeAtoms.HilbertGraph

namespace HodgeAtoms.Stack

/-- The map of fibre products over `V` induced by a map `a` to `H` over `V`. -/
local notation3 "bc[" h ", " w ", " a ", " e "]" =>
  pullback.lift (f := h) (g := w) (pullback.fst _ w ≫ a) (pullback.snd _ w)
    ((Category.assoc _ _ _).trans ((congrArg (fun k => pullback.fst _ w ≫ k) e).trans
      pullback.condition))

/-- The closed subscheme given by a cartesian square over a pulled back closed subscheme. -/
theorem isPullback_lift_of_isPullback {S W H U C : Scheme.{0}} (w : W ⟶ S) (h : H ⟶ S)
    (J : (pullback h w).IdealSheafData) (g : U ⟶ H) (t : U ⟶ S) (hg : g ≫ h = t) (π : C ⟶ U)
    (γ : C ⟶ J.subscheme) (hγ : IsPullback γ π (J.subschemeι ≫ pullback.fst h w) g)
    (f : C ⟶ W) (hf : γ ≫ J.subschemeι ≫ pullback.snd h w = f) (e : π ≫ t = f ≫ w) :
    IsPullback γ (pullback.lift π f e) J.subschemeι
      (bc[h, w, g, hg] : pullback t w ⟶ pullback h w) := by
  have hb : IsPullback (bc[h, w, g, hg] : pullback t w ⟶ pullback h w) (pullback.fst t w)
      (pullback.fst h w) g := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback h w).flip
    rw [pullback.lift_snd, hg]
    exact (IsPullback.of_hasPullback t w).flip
  refine IsPullback.of_bot ?_ ?_ hb
  · rw [pullback.lift_fst]
    exact hγ
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact hγ.w
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact hf

/-- Pulling an ideal sheaf on the fibre product with `W` back in two steps. -/
theorem comap_lift_comp {S W H Z T : Scheme.{0}} (w : W ⟶ S) {h : H ⟶ S} (a : Z ⟶ H) (z : Z ⟶ S)
    (ha : a ≫ h = z) (u : T ⟶ Z) (t : T ⟶ S) (hu : u ≫ z = t)
    (J : (pullback h w).IdealSheafData) :
    (J.comap (bc[h, w, a, ha] : pullback z w ⟶ pullback h w)).comap
        (bc[z, w, u, hu] : pullback t w ⟶ pullback z w) =
      J.comap (bc[h, w, u ≫ a, (Category.assoc u a h).trans ((congrArg (fun k => u ≫ k) ha).trans hu)] :
        pullback t w ⟶ pullback h w) := by
  rw [← Scheme.IdealSheafData.comap_comp]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

variable {S : Scheme.{0}} (W : Scheme.{0}) (w : W ⟶ S)
  [IsGrothendieckProjective w] [LocallyOfFinitePresentation w] (L₁ L₂ : InvertibleSheaf W)
  (hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct L₁ L₂))
  (poly : MvPolynomial (Fin 2) ℚ)

omit [LocallyOfFinitePresentation w] in
/-- The Hilbert condition is stable under pullback along a map of base schemes. -/
theorem hilbertFiberCondition_comap_lift {H : Over S} {Z : Scheme.{0}} (a : Z ⟶ H.left)
    {z : Z ⟶ S} (ha : a ≫ H.hom = z) {J : (pullback H.hom w).IdealSheafData}
    (hJ : hilbertFiberCondition W w L₁ L₂ poly H J) :
    hilbertFiberCondition W w L₁ L₂ poly (Over.mk z)
      (J.comap (bc[H.hom, w, a, ha] : pullback z w ⟶ pullback H.hom w)) :=
  (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).map
    (Over.homMk a ha : Over.mk z ⟶ H).op hJ

omit [LocallyOfFinitePresentation w] in
include hA in
/-- A power of the product of the two line bundles is the restriction of `𝒪(1)` for a closed
immersion into projective space over an affine base. -/
theorem exists_isClosedImmersion_of_isSheafRelativelyAmple [IsAffine S] :
    ∃ (n s : ℕ) (i : W ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n S),
      IsClosedImmersion i ∧ i ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n S ↘ S) = w ∧
      Nonempty ((TauCeti.tensorPow (InvertibleSheaf.tensorProduct L₁ L₂) s).obj ≅
        (Scheme.Modules.pullback i).obj
          (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n S)) := by
  have hw : IsProper w := IsGrothendieckProjective.isProper w
  let L := L₁.tensorProduct L₂
  have : Stacks.Ample.IsInvertibleModule W L.obj :=
    BlowupCoefficientRings.invertibleSheafStacksIsInvertible L
  have hL := (LineBundleClass.isRelativelyAmple_iff_isAmple w _).mp
    (isRelativelyAmple_of_isSheafRelativelyAmple w hw L hA)
  obtain ⟨n, d, -, i, hi, he, e⟩ :=
    exists_closedImmersion_projectiveSpaceOver_of_isAmple' w L
      (stacksIsAmple_of_tauCetiIsAmple' L hL)
  exact ⟨n, d, i, hi, he, e⟩

/-- Let `Z` be a scheme with a separated map of finite type `a` to the Hilbert scheme of `W` over
an affine scheme and finitely many maps to `W` that together with `a` separate points. There are
exponents `s` and `r`, depending only on the Hilbert scheme, with the following property. Let `U`
be affine over `Z`, let `C` be the pullback of the universal closed subscheme and `N` the
restriction to `C` of the power `s` of the polarization. If the direct sum of the direct image of
the power `r` of `N` and of the pullbacks of the power `s` of the polarization along the maps is
free on `U`, then `U` is quasi-affine. -/
theorem exists_exponents_isQuasiAffine [IsAffine S] :
    ∃ s r : ℕ, ∀ ⦃I : Type⦄ [Fintype I] ⦃Z : Scheme.{0}⦄
      (a : Z ⟶ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).left)
      [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] (σ : I → (Z ⟶ W))
      (_ : ∀ j, σ j ≫ w = a ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom)
      (_ : ∀ ⦃T : Scheme.{0}⦄ (u v : T ⟶ Z), u ≫ a = v ≫ a → (∀ j, u ≫ σ j = v ≫ σ j) → u = v)
      ⦃U C : Scheme.{0}⦄ (g : U ⟶ Z) [IsAffineHom g] (π : C ⟶ U)
      (γ : C ⟶ (universalIdeal W w L₁ L₂ hA poly).1.subscheme)
      (_ : IsPullback γ π ((universalIdeal W w L₁ L₂ hA poly).1.subschemeι ≫
        pullback.fst (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom w) (g ≫ a))
      (f : C ⟶ W) (_ : γ ≫ (universalIdeal W w L₁ L₂ hA poly).1.subschemeι ≫
        pullback.snd (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom w = f)
      (N : C.Modules) (_ : (Scheme.Modules.pullback f).obj
        (TauCeti.tensorPow (InvertibleSheaf.tensorProduct L₁ L₂) s).obj ≅ N) (R : ℕ)
      (_ : Nonempty ((⨁ fun o : Option I => o.elim
          ((Scheme.Modules.pushforward π).obj (TauCeti.tensorPow N r))
          (fun j => (Scheme.Modules.pullback (g ≫ σ j)).obj
            (TauCeti.tensorPow (InvertibleSheaf.tensorProduct L₁ L₂) s).obj) : U.Modules) ≅
        SheafOfModules.free (R := U.ringCatSheaf) (ULift.{0} (Fin R)))),
      U.IsQuasiAffine := by
  obtain ⟨n, s, i, hi, hiw, ⟨eM⟩⟩ :=
    exists_isClosedImmersion_of_isSheafRelativelyAmple W w L₁ L₂ hA
  have hpr := projectiveBihomogeneousHilbertScheme W w L₁ L₂ hA poly
  have hprop := isProper_of_isProjectiveMorphism _ hpr
  refine ⟨s, Stacks.AlgebraicGeometry.ProjectiveQuot.regularityIndex.{0} n 1
    (MvPolynomial.aeval (fun _ : Fin 2 => Polynomial.C (s : ℚ) * Polynomial.X) poly),
    fun I _ Z a _ _ _ σ hσ hsep U C g _ π γ hγ f hf N eN R e => ?_⟩
  obtain ⟨e⟩ := e
  have hJ := hilbertFiberCondition_comap_lift W w L₁ L₂ poly a rfl
    (universalIdeal W w L₁ L₂ hA poly).2
  have hfl : Flat (((universalIdeal W w L₁ L₂ hA poly).1.comap
      (bc[(bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom, w, a, rfl] :
        pullback (a ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom) w ⟶ _)).subschemeι ≫
      pullback.fst (a ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom) w) := hJ.1
  have hfp : LocallyOfFinitePresentation (((universalIdeal W w L₁ L₂ hA poly).1.comap
      (bc[(bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom, w, a, rfl] :
        pullback (a ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom) w ⟶ _)).subschemeι ≫
      pullback.fst (a ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom) w) := hJ.2.1
  have he : π ≫ (g ≫ a) ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom = f ≫ w := by
    have h1 := congrArg (fun k => k ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom) hγ.w
    simp only [Category.assoc] at h1
    rw [← hf]
    simp only [Category.assoc]
    rw [← h1, pullback.condition]
  have hsq := isPullback_lift_of_isPullback w _ _ (g ≫ a) _ rfl π γ hγ f hf he
  have hcl := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq inferInstance
  have hmem := map_graphEmbedding_mem_hilbertFamilies w i hiw
    (a ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom) _ L₁ L₂ poly s eM hJ
  refine isQuasiAffine_of_embeddedFamily w i hiw
    (a ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom) _ hmem σ hσ ?_ g
    ((g ≫ a) ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom) (Category.assoc _ _ _).symm
    (pullback.lift π f he) ?_ eM
    ((Scheme.Modules.pullbackCongr (pullback.lift_snd _ _ _)).app _ ≪≫ eN) ⟨?_ ≪≫ e⟩
  · intro T t u v hu hv huv hj
    refine hsep u v ?_ hj
    have h1 := (comap_lift_comp w a _ rfl u t hu (universalIdeal W w L₁ L₂ hA poly).1).symm.trans
      (huv.trans (comap_lift_comp w a _ rfl v t hv (universalIdeal W w L₁ L₂ hA poly).1))
    exact congrArg (fun q : Over.mk t ⟶ bihomogeneousHilbertScheme W w L₁ L₂ hA poly => q.left)
      (hom_ext_comap_universalIdeal W w L₁ L₂ hA poly (Over.mk t)
        (Over.homMk (u ≫ a) ((Category.assoc _ _ _).trans hu))
        (Over.homMk (v ≫ a) ((Category.assoc _ _ _).trans hv)) h1)
  · refine (Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ hsq.flip).trans ?_
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact (comap_lift_comp w a _ rfl g _ (Category.assoc _ _ _).symm
      (universalIdeal W w L₁ L₂ hA poly).1).symm
  · exact biproduct.mapIso fun o => match o with
      | none => (Scheme.Modules.pushforwardCongr (pullback.lift_fst _ _ _)).app _
      | some j => Iso.refl _

end HodgeAtoms.Stack
