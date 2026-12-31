module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_functor
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.RepresentedBy
import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Algebra.MvPolynomial.Funext
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EulerPolynomialProper
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Scalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.GaCohomologyAddEquiv
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import StacksFrontier.AlgebraicGeometry.ClosurePointDimension.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPower
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerBridge
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.Algebra.Polynomial.Decomposition
import TauCeti.Algebra.MvPolynomial.AevalConstX
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Ample
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SchemeRepresentation
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotClosedSubschemeBaseChange
import StacksFrontier.AlgebraicGeometry.Quot.HilbertFunctorClosedImmersionLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyBounded
import StacksFrontier.AlgebraicGeometry.RelativeSerreVanishing.Basic
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveClosedImmersionFibreHilbert
import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability
import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
import StacksFrontier.AlgebraicGeometry.Stacks.ObjectPropertyClosedLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf.api
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.Topologies.Ph.ChowConsumption
public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.Limits Opposite

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- Compatible bihomogeneous Hilbert families have compatible defining ideal sheaves. -/
private lemma compatible_idealSheaves_bihom {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W) (poly : MvPolynomial (Fin 2) ℚ)
    {T : Over S} {ι : Type*} {Z : ι → Over S}
    (g : ∀ i, Z i ⟶ T)
    (x : ∀ i, ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor).obj (op (Z i)))
    (hx : ∀ i j (U : Over S) (a : U ⟶ Z i) (b : U ⟶ Z j),
      a ≫ g i = b ≫ g j →
        ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor).map a.op (x i) =
          ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor).map b.op (x j))
    (i j : ι) {U : Scheme.{u}} (a : U ⟶ pullback (Z i).hom w)
    (b : U ⟶ pullback (Z j).hom w)
    (hab : a ≫ ((Over.pullback w).map (g i)).left =
      b ≫ ((Over.pullback w).map (g j)).left) :
    (x i).val.comap a = (x j).val.comap b := by
  have hfst {A B : Over S} (c : A ⟶ B) :
      ((Over.pullback w).map c).left ≫ pullback.fst B.hom w =
        pullback.fst A.hom w ≫ c.left := by
    simp only [Over.pullback_map_left, pullback.lift_fst]
  have hsnd {A B : Over S} (c : A ⟶ B) :
      ((Over.pullback w).map c).left ≫ pullback.snd B.hom w = pullback.snd A.hom w := by
    simp only [Over.pullback_map_left, pullback.lift_snd]
  have hab₁ : (a ≫ pullback.fst (Z i).hom w) ≫ (g i).left =
      (b ≫ pullback.fst (Z j).hom w) ≫ (g j).left := by
    simpa only [Category.assoc, hfst] using congrArg (· ≫ pullback.fst T.hom w) hab
  have hab₂ : a ≫ pullback.snd (Z i).hom w = b ≫ pullback.snd (Z j).hom w := by
    simpa only [Category.assoc, hsnd] using congrArg (· ≫ pullback.snd T.hom w) hab
  have hW : (a ≫ pullback.fst (Z i).hom w) ≫ (Z i).hom =
      (b ≫ pullback.fst (Z j).hom w) ≫ (Z j).hom := by
    simpa only [Category.assoc, Over.w] using congrArg (· ≫ T.hom) hab₁
  let V : Over S := Over.mk ((a ≫ pullback.fst (Z i).hom w) ≫ (Z i).hom)
  let a' : V ⟶ Z i := Over.homMk (a ≫ pullback.fst (Z i).hom w)
  let b' : V ⟶ Z j := Over.homMk (b ≫ pullback.fst (Z j).hom w) hW.symm
  have hcomm : a' ≫ g i = b' ≫ g j := Over.OverMorphism.ext hab₁
  have key := congrArg Subtype.val (hx i j V a' b' hcomm)
  simp only [TauCeti.AlgebraicGeometry.baseChangeIdealSheafFunctor_map_apply] at key
  let s : U ⟶ pullback V.hom w := pullback.lift (𝟙 U)
    (a ≫ pullback.snd (Z i).hom w) (by simp [V, Category.assoc, pullback.condition])
  have hs₁ : s ≫ ((Over.pullback w).map a').left = a := by
    apply pullback.hom_ext <;> simp [s, a', Over.pullback_map_left]
  have hs₂ : s ≫ ((Over.pullback w).map b').left = b := by
    apply pullback.hom_ext
    · simp [s, b', Over.pullback_map_left]
    · simpa only [Category.assoc, hsnd, s, pullback.lift_snd] using hab₂
  rw [← hs₁, ← hs₂, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
  exact congrArg (Scheme.IdealSheafData.comap · s) key

/-- Bihomogeneous Hilbert families satisfy the sheaf condition for every jointly
surjective family of open immersions of test schemes. -/
private theorem isSheafFor_bihom_ofArrows {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W) (poly : MvPolynomial (Fin 2) ℚ)
    (T : Over S) {ι : Type*} {Z : ι → Over S}
    (g : ∀ i, Z i ⟶ T) [∀ i, IsOpenImmersion (g i).left]
    (hcover : ∀ t : T.left, ∃ i z, (g i).left z = t) :
    Presieve.IsSheafFor (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor
      (Presieve.ofArrows Z g) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  have H (i : ι) : IsPullback (pullback.fst (Z i).hom w)
      (((Over.pullback w).map (g i)).left) (g i).left (pullback.fst T.hom w) :=
    (Over.isPullback_pullback_map_left w (g i)).flip
  have hb (i : ι) : IsOpenImmersion (((Over.pullback w).map (g i)).left) :=
    MorphismProperty.of_isPullback (H i) (inferInstanceAs (IsOpenImmersion (g i).left))
  have hbasecover : ⨆ i, ((g i).left).opensRange = ⊤ := by
    apply top_le_iff.mp
    intro t _
    obtain ⟨i, z, rfl⟩ := hcover t
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, z, rfl⟩
  have hbcover : ⨆ i, (((Over.pullback w).map (g i)).left).opensRange = ⊤ := by
    calc
      (⨆ i, (((Over.pullback w).map (g i)).left).opensRange) =
          ⨆ i, (pullback.fst T.hom w) ⁻¹ᵁ ((g i).left).opensRange := by
        congr 1
        funext i
        exact (Scheme.preimage_opensRange_of_isPullback (H i)).symm
      _ = ⊤ := (pullback.fst T.hom w).iSup_preimage_eq_top hbasecover
  obtain ⟨J, hJ, huniq⟩ :=
    Scheme.IdealSheafData.existsUnique_comap_eq_of_isOpenImmersion
      (fun i ↦ ((Over.pullback w).map (g i)).left) hbcover
      (fun i ↦ (x i).val) (compatible_idealSheaves_bihom W w L₁ L₂ poly g x hx)
  have hcond : ∀ i, hilbertFiberCondition W w L₁ L₂ poly (Z i) (x i).val := fun i ↦ (x i).2
  let 𝒰 : T.left.OpenCover := Scheme.Cover.mkOfCovers ι (fun i ↦ (Z i).left)
    (fun i ↦ (g i).left) hcover
  have H' (i : ι) := J.isPullback_subschemeMap_comap (pullback.fst T.hom w)
    (Over.isPullback_pullback_map_left w (g i))
  have hprop (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (i : ι)
      (h : P ((J.comap (((Over.pullback w).map (g i)).left)).subschemeι ≫
        pullback.fst (Z i).hom w)) :
      P (𝒰.pullbackHom (J.subschemeι ≫ pullback.fst T.hom w) i) := by
    apply (MorphismProperty.cancel_left_of_respectsIso P (H' i).isoPullback.hom _).mp
    dsimp only [Scheme.Cover.pullbackHom]
    erw [IsPullback.isoPullback_hom_snd]
    exact h
  have hflat_piece (i : ι) : Flat (𝒰.pullbackHom (J.subschemeι ≫ pullback.fst T.hom w) i) :=
    hprop _ i (by rw [hJ i]; exact (hcond i).1)
  have hlfp_piece (i : ι) :
      LocallyOfFinitePresentation (𝒰.pullbackHom (J.subschemeι ≫ pullback.fst T.hom w) i) :=
    hprop _ i (by rw [hJ i]; exact (hcond i).2.1)
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Flat)
  have hflat : Flat (J.subschemeι ≫ pullback.fst T.hom w) :=
    IsZariskiLocalAtTarget.of_openCover 𝒰 hflat_piece
  haveI : IsZariskiLocalAtTarget @LocallyOfFinitePresentation :=
    Stacks.Descent.locallyOfFinitePresentation_isZariskiLocalAtTarget
  have hlfp : LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst T.hom w) :=
    IsZariskiLocalAtTarget.of_openCover 𝒰 hlfp_piece
  have hfib : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      let σ : Spec (.of K) ⟶ S := s ≫ T.hom
      let WK := pullback w σ
      let z := J.subschemeι ≫ pullback.fst T.hom w
      let Z₀ := pullback z s
      let e : Z₀ ⟶ WK := pullback.lift
        (pullback.fst z s ≫ J.subschemeι ≫ pullback.snd T.hom w)
        (pullback.snd z s)
        (by
          rw [Category.assoc, Category.assoc, ← pullback.condition]
          change pullback.fst z s ≫ z ≫ T.hom = _
          rw [pullback.condition_assoc])
      ∃ (h : IsGrothendieckProjective (pullback.snd w σ)),
        @HodgeAtoms.HasBihomogeneousHilbertPolynomial K _ WK
          ⟨pullback.snd w σ⟩ h
          ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit Z₀.ringCatSheaf))
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst w σ)).obj L₁)
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst w σ)).obj L₂) poly := by
    intro K _ _ s
    obtain ⟨i, zpt, hz⟩ := hcover (s (⟨⊥, inferInstance⟩ : Spec (.of K)))
    have hrange : Set.range s ⊆ Set.range (g i).left := by
      rintro y ⟨p, rfl⟩
      have hp : p = (⟨⊥, inferInstance⟩ : Spec (.of K)) := Subsingleton.elim _ _
      subst hp
      exact ⟨zpt, hz⟩
    obtain ⟨s', hs'⟩ : ∃ s' : Spec (.of K) ⟶ (Z i).left, s' ≫ (g i).left = s :=
      ⟨IsOpenImmersion.lift (g i).left s hrange, IsOpenImmersion.lift_fac _ _ _⟩
    subst hs'
    have hσ : s' ≫ (Z i).hom = (s' ≫ (g i).left) ≫ T.hom := by
      rw [Category.assoc, Over.w (g i)]
    have P₂ : IsPullback (((Over.pullback w).map (g i)).left) (pullback.fst (Z i).hom w)
        (pullback.fst T.hom w) (g i).left :=
      Over.isPullback_pullback_map_left w (g i)
    have P := J.isPullback_subschemeMap_comap (pullback.fst T.hom w) P₂
    have Q := (IsPullback.of_hasPullback
      (((J.comap (((Over.pullback w).map (g i)).left)).subschemeι ≫
        pullback.fst (Z i).hom w)) s').paste_horiz P
    have hs'fib := (hcond i).2.2 K s'
    rw [← hJ i] at hs'fib
    refine HodgeAtoms.hilbertFiber_transport w L₁ L₂ poly K hσ _ _ Q.isoPullback.symm ?_ ?_ hs'fib
    · simp only [pullback.lift_fst, Category.assoc]
      apply (cancel_epi Q.isoPullback.hom).mp
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [IsPullback.isoPullback_hom_fst]
      simp [Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι_assoc,
        Over.pullback_map_left]
    · simp only [pullback.lift_snd]
      exact IsPullback.isoPullback_inv_snd Q
  have hJcond : hilbertFiberCondition W w L₁ L₂ poly T J := ⟨hflat, hlfp, hfib⟩
  refine ⟨⟨J, hJcond⟩, fun i ↦ Subtype.ext (hJ i), ?_⟩
  intro other hother
  apply Subtype.ext
  exact huniq other.val fun i ↦ congrArg Subtype.val (hother i)

/-- The bihomogeneous Hilbert functor is a Zariski sheaf on schemes over the base:
flatness and local finite presentation are Zariski-local on the test scheme, and
the geometric fiber condition is pointwise. -/
theorem isSheaf_bihomogeneousHilbertSubfunctor {S : Scheme.{u}} (W : Scheme.{u})
    (w : W ⟶ S) [IsGrothendieckProjective w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (poly : MvPolynomial (Fin 2) ℚ) :
    CategoryTheory.Presheaf.IsSheaf (AlgebraicGeometry.Scheme.zariskiTopology.over S)
      (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor := by
  rw [isSheaf_iff_isSheaf_of_type, Scheme.zariskiTopology, Scheme.grothendieckTopology,
    over_toGrothendieck_eq_toGrothendieck_comap_forget,
    ← Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck, Presieve.isSheaf_pretopology]
  intro T R hR
  obtain ⟨ι, Z, g, rfl⟩ := R.exists_eq_ofArrows
  simp only [Precoverage.toPretopology_toPrecoverage, Precoverage.mem_comap_iff,
    Presieve.map_ofArrows, Scheme.ofArrows_mem_precoverage_iff, Over.forget_map] at hR
  obtain ⟨hsurj, hopen⟩ := hR
  have (i : ι) : IsOpenImmersion (g i).left := hopen i
  exact isSheafFor_bihom_ofArrows W w L₁ L₂ poly T g hsurj

end HodgeAtoms.BihomogeneousHilbert
