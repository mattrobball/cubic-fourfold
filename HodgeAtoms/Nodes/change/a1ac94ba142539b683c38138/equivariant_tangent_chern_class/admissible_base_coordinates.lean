module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.def.chow.edidin_graham_standard_pair_geometry.standard_pair
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
import HodgeAtoms.Nodes.change.«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import Mathlib.AlgebraicGeometry.Properties

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The base of an admissible model over `ℙ²` exists with all of the data needed for the
associated bundle: smooth `U` with an open immersion into affine 3-space, a smooth fppf
`T`-torsor `π : U ⟶ B` onto the integral projective smooth surface `B`, three coordinate
functions on `U` whose basic opens cover `U` and which lift arbitrary such data on test
schemes, a homeomorphism from the complex points of `U` to nonzero vectors in `ℂ³`, and
the matching scaling law for the torus action. -/
theorem admissibleBase_exists :
    ∃ (U B : Over S) (act : ModObj (T).X U) (π : U ⟶ B)
      (x : Fin (2 + 1) → U.left.presheaf.obj (Opposite.op ⊤))
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)),
      letI := act
      Smooth U.hom ∧ IsSeparated U.hom ∧ IsIntegral U.left ∧
      HodgeAtoms.Stack.IsFppfGTorsor (G := (T).X) π ∧ Smooth π.left ∧
      IsIntegral B.left ∧ IsProjective B.hom ∧ SmoothOfRelativeDimension 2 B.hom ∧
      (∀ (u : ComplexPoint U) j, (coordinates u).val j =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (x j))) ∧
      (∀ (g : 𝟙_ (Over S) ⟶ (T).X) (u : 𝟙_ (Over S) ⟶ U) j,
        (coordinates (g • u)).val j =
          (((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
            (ClosedPointAction.baseIso.hom ≫ g)) ⟨0⟩ : ℂˣ) : ℂ) *
            (coordinates u).val j) ∧
      (∀ p : U.left, ∃ j, p ∈ U.left.basicOpen (x j)) ∧
      (∀ (Z : Over S) (φ : Fin (2 + 1) → Γ(Z.left, ⊤)),
        (∀ z : Z.left, ∃ j, z ∈ Z.left.basicOpen (φ j)) →
        ∃ f : Z ⟶ U, ∀ j, f.left.appTop (x j) = φ j) := by
  classical
  obtain ⟨a, e, coords, hdim, hact, hrange, hpoint⟩ :=
    HodgeAtoms.Stack.exists_edidinGrahamStandardPair (K := ℂ) 1 3
  let A3 : Over S := Over.mk ((AffineSpace (ULift.{0} (Fin a.dimension)) S) ↘ S)
  letI : ModObj (T).X A3 := a.action
  let act : ModObj (T).X a.openTorsor.E := a.openTorsor.act
  let U := a.openTorsor.E
  let B := a.quotient
  let π := a.openTorsor.π
  letI : ModObj (T).X U := act
  letI : HodgeAtoms.Stack.IsFppfGTorsor (G := (T).X) π := a.openTorsor.isTorsor
  haveI : Smooth (T).X.hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff ℂ 1 _).mpr fun g hg => by simpa using hg
  haveI : IsOpenImmersion a.openTorsor.eps.left := a.isOpen
  haveI : Smooth A3.hom := by
    change Smooth (AffineSpace (ULift.{0} (Fin a.dimension)) S ↘ S)
    infer_instance
  have hSU : Smooth U.hom := by
    rw [← Over.w a.openTorsor.eps]
    infer_instance
  have hSπ : Smooth π.left := HodgeAtoms.Stack.fppfTorsor_smooth (G := (T).X) π
  let Aσ := MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin 3)) ℂ
  let P : Over S := Over.mk (Proj.toSpecZero Aσ ≫ Spec.map
    (CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv (ULift.{0} (Fin 3)) ℂ).symm.toRingHom))
  let eIdx : ULift.{0} (Fin 3) ≃ Fin 3 := Equiv.ulift
  let fG : Aσ →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ :=
    { toRingHom := (MvPolynomial.renameEquiv ℂ eIdx).toRingHom
      map_mem := by
        intro i x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        change (MvPolynomial.renameEquiv ℂ eIdx x).IsHomogeneous i
        rw [MvPolynomial.renameEquiv_apply]
        exact hx.rename_isHomogeneous }
  let gG : MvPolynomial.homogeneousSubmodule (Fin 3) ℂ →+*ᵍ Aσ :=
    { toRingHom := (MvPolynomial.renameEquiv ℂ eIdx.symm).toRingHom
      map_mem := by
        intro i x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        change (MvPolynomial.renameEquiv ℂ eIdx.symm x).IsHomogeneous i
        rw [MvPolynomial.renameEquiv_apply]
        exact hx.rename_isHomogeneous }
  have hfg : Function.RightInverse ⇑gG ⇑fG := by
    intro x
    change MvPolynomial.rename eIdx (MvPolynomial.rename eIdx.symm x) = x
    rw [MvPolynomial.rename_rename]
    have hcomp : eIdx ∘ eIdx.symm = id := funext fun a => eIdx.apply_symm_apply a
    rw [hcomp, MvPolynomial.rename_id_apply]
  have hgf : Function.LeftInverse ⇑gG ⇑fG := by
    intro x
    change MvPolynomial.rename eIdx.symm (MvPolynomial.rename eIdx x) = x
    rw [MvPolynomial.rename_rename]
    have hcomp : eIdx.symm ∘ eIdx = id := funext fun a => eIdx.symm_apply_apply a
    rw [hcomp, MvPolynomial.rename_id_apply]
  let AFin := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ
  let isoGr : Proj Aσ ≅ Proj AFin :=
    (AlgebraicGeometry.Proj.mapIso fG gG hfg hgf).symm
  have hZero : gG.gradedZeroRingHom.comp (algebraMap ℂ (AFin 0)) =
      (ProjectiveSpace.degreeZeroEquiv (ULift.{0} (Fin 3)) ℂ).symm.toRingHom := by
    apply RingHom.ext
    intro c
    apply Subtype.ext
    change (MvPolynomial.renameEquiv ℂ eIdx.symm) (MvPolynomial.C c) = MvPolynomial.C c
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
  have hcompatGr : isoGr.hom ≫ Proj.toSpecZero AFin =
      Proj.toSpecZero Aσ ≫ Spec.map (CommRingCat.ofHom gG.gradedZeroRingHom) := by
    change ((Proj.mapIso fG gG hfg hgf).inv) ≫ Proj.toSpecZero AFin = _
    rw [Proj.mapIso_inv]
    rw [Proj.map_toSpecZero]
  have hcompatP : isoGr.hom ≫ AlgebraicGeometry.ProjectiveSpace.toSpec 2 ℂ = P.hom := by
    change isoGr.hom ≫ (Proj.toSpecZero AFin ≫ Spec.map
      (CommRingCat.ofHom (algebraMap ℂ (AFin 0)))) = P.hom
    rw [← Category.assoc, hcompatGr, Category.assoc, ← Spec.map_comp]
    change Proj.toSpecZero Aσ ≫ Spec.map
      (CommRingCat.ofHom (algebraMap ℂ (AFin 0)) ≫ CommRingCat.ofHom gG.gradedZeroRingHom) =
      Proj.toSpecZero Aσ ≫ Spec.map
        (CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv (ULift.{0} (Fin 3)) ℂ).symm.toRingHom)
    congr 1
    rw [Spec.map_inj]
    apply CommRingCat.hom_ext
    simpa using hZero
  have hSmoothOka : SmoothOfRelativeDimension 2
      (AlgebraicGeometry.ProjectiveSpace.toSpec 2 ℂ) :=
    HodgeAtoms.projectiveSpace_toSpec_smoothOfRelativeDimension 2 ℂ
  have hDimP : SmoothOfRelativeDimension 2 P.hom := by
    rw [← hcompatP]
    exact CategoryTheory.MorphismProperty.RespectsIso.precomp
      (@AlgebraicGeometry.SmoothOfRelativeDimension 2) isoGr.hom _ hSmoothOka
  have hIrr : HomogeneousIdeal.irrelevant Aσ ≠ ⊥ := by
    intro h
    let x0 : MvPolynomial (ULift.{0} (Fin 3)) ℂ :=
      MvPolynomial.X (R := ℂ) (σ := ULift.{0} (Fin 3)) ⟨0⟩
    have hX : x0 ∈ MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin 3)) ℂ 1 :=
      (MvPolynomial.mem_homogeneousSubmodule (σ := ULift.{0} (Fin 3)) (R := ℂ) 1 x0).2
        (MvPolynomial.isHomogeneous_X ℂ (⟨0⟩ : ULift.{0} (Fin 3)))
    have hmem : x0 ∈ HomogeneousIdeal.irrelevant Aσ := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ hX one_ne_zero]
    rw [h, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hmem
    exact MvPolynomial.X_ne_zero (R := ℂ) (σ := ULift.{0} (Fin 3)) ⟨0⟩ hmem
  haveI hIntProj : IsIntegral (Proj Aσ) :=
    AlgebraicGeometry.Proj.isIntegral_of_isDomain Aσ hIrr
  have hIntP : IsIntegral P.left := by
    change IsIntegral (Proj Aσ)
    infer_instance
  let isoTop : Proj Aσ ≅ ProjectiveSpace (Fin 3) (Spec (CommRingCat.of ℂ)) :=
    isoGr ≪≫ HodgeAtoms.projectiveSpaceProjIso (Fin 3) ℂ
  have hTopCompat : isoTop.hom ≫ ProjectiveSpace.toBase (Fin 3) (Spec (CommRingCat.of ℂ)) =
      P.hom := by
    change (isoGr.hom ≫ (HodgeAtoms.projectiveSpaceProjIso (Fin 3) ℂ).hom) ≫
      ProjectiveSpace.toBase (Fin 3) (Spec (CommRingCat.of ℂ)) = P.hom
    rw [Category.assoc, HodgeAtoms.projectiveSpaceProjIso_hom_toBase]
    change isoGr.hom ≫ (Proj.toSpecZero AFin ≫ Spec.map
      (CommRingCat.ofHom (algebraMap ℂ (AFin 0)))) = P.hom
    exact hcompatP
  haveI hProjTop : IsProjective
      (ProjectiveSpace.toBase (Fin 3) (Spec (CommRingCat.of ℂ))) := by
    refine ⟨⟨{
      ambientDimension := 2
      immersion := 𝟙 _
      isClosedImmersion := inferInstance
      immersion_toBase := ?_ }⟩⟩
    simp
  have hProjP : IsProjective P.hom := by
    have h := HodgeAtoms.isProjective_comp_iso isoTop hProjTop
    change IsProjective (isoTop.hom ≫ ProjectiveSpace.toBase (Fin 3) (Spec (CommRingCat.of ℂ))) at h
    rw [hTopCompat] at h
    exact h
  let eProd : B ≅ P := e ≪≫ CategoryTheory.Limits.productUniqueIso (fun _ : ULift (Fin 1) => P)
  haveI hIsoHom : IsIso eProd.hom.left := ((Over.forget S).mapIso eProd).isIso_hom
  haveI hIsoInv : IsIso eProd.inv.left := ((Over.forget S).mapIso eProd).isIso_inv
  have hIntB : IsIntegral B.left :=
    IsIntegral.of_isIso (X := P.left) (Y := B.left) eProd.inv.left
  have hProjB : IsProjective B.hom := by
    let eS : B.left ≅ P.left := (Over.forget S).mapIso eProd
    have h := HodgeAtoms.isProjective_comp_iso eS hProjP
    have hw : eProd.hom.left ≫ P.hom = B.hom := Over.w eProd.hom
    change IsProjective (eS.hom ≫ P.hom) at h
    change IsProjective (eProd.hom.left ≫ P.hom) at h
    rw [hw] at h
    exact h
  have hDimB : SmoothOfRelativeDimension 2 B.hom := by
    have h := CategoryTheory.MorphismProperty.RespectsIso.precomp
      (@AlgebraicGeometry.SmoothOfRelativeDimension 2) eProd.hom.left P.hom hDimP
    have hw : eProd.hom.left ≫ P.hom = B.hom := Over.w eProd.hom
    rwa [hw] at h
  -- separatedness and integrality of U
  have hSepA3 : IsSeparated A3.hom := by
    change IsSeparated (AffineSpace (ULift.{0} (Fin a.dimension)) S ↘ S)
    infer_instance
  have hSepU : IsSeparated U.hom := by
    rw [← Over.w a.openTorsor.eps]
    haveI : IsSeparated a.openTorsor.eps.left :=
      isSeparated_of_injective a.openTorsor.eps.left
        a.openTorsor.eps.left.isOpenEmbedding.injective
    infer_instance
  haveI : IsIntegral A3.left := by
    change IsIntegral (AffineSpace (ULift.{0} (Fin a.dimension)) S)
    infer_instance
  haveI hSurjπ : Surjective π.left := inferInstance
  have hNonemptyU : Nonempty U.left := by
    obtain ⟨b⟩ := hIntB.nonempty
    obtain ⟨u, -⟩ := hSurjπ.surj b
    exact ⟨u⟩
  have hIntU : IsIntegral U.left :=
    isIntegral_of_isOpenImmersion a.openTorsor.eps.left
  -- the three coordinate indices
  let idx : Fin (2 + 1) → ULift.{0} (Fin a.dimension) :=
    fun j => coords.symm (⟨0⟩, ⟨j⟩)
  have hidx_inj : Function.Injective idx := by
    intro j j' h
    have h' := coords.symm.injective h
    rw [Prod.mk.injEq] at h'
    exact congrArg ULift.down h'.2
  have hidx_surj : Function.Surjective idx := by
    intro k
    rcases hp : coords k with ⟨i, j⟩
    refine ⟨j.down, ?_⟩
    apply coords.injective
    rw [coords.apply_symm_apply, hp]
    exact Prod.ext (Subsingleton.elim _ _) (by cases j; rfl)
  let eIdx3 : Fin (2 + 1) ≃ ULift.{0} (Fin a.dimension) :=
    Equiv.ofBijective idx ⟨hidx_inj, hidx_surj⟩
  let x : Fin (2 + 1) → U.left.presheaf.obj (Opposite.op ⊤) :=
    fun j => a.openTorsor.eps.left.appTop (AffineSpace.coord S (idx j))
  -- the homeomorphism from complex points of U to nonzero vectors
  let reindex : (ULift.{0} (Fin a.dimension) → ℂ) ≃ₜ (Fin (2 + 1) → ℂ) :=
    { toEquiv :=
        { toFun := fun v j => v (eIdx3 j)
          invFun := fun w k => w (eIdx3.symm k)
          left_inv := by intro v; funext k; simp
          right_inv := by intro w; funext j; simp }
      continuous_toFun := continuous_pi fun j => continuous_apply (eIdx3 j)
      continuous_invFun := continuous_pi fun k => continuous_apply (eIdx3.symm k) }
  let vecHomeo : ComplexPoint A3 ≃ₜ (Fin (2 + 1) → ℂ) :=
    (AlgebraicGeometry.ComplexPoint.affineSpaceHomeomorph (ULift.{0} (Fin a.dimension))).trans
      reindex
  let U' : A3.left.Opens := a.openTorsor.eps.left.opensRange
  have hranges : Set.range a.openTorsor.eps.left.base = Set.range U'.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact (Scheme.Hom.coe_opensRange a.openTorsor.eps.left).symm
  let eU : U.left ≅ U'.toScheme :=
    IsOpenImmersion.isoOfRangeEq a.openTorsor.eps.left U'.ι hranges
  have efac : eU.hom ≫ U'.ι = a.openTorsor.eps.left :=
    IsOpenImmersion.isoOfRangeEq_hom_fac a.openTorsor.eps.left U'.ι hranges
  let eOver : U ≅ AlgebraicGeometry.ComplexPoint.openScheme A3 U' :=
    Over.isoMk eU (by
      show eU.hom ≫ (U'.ι ≫ A3.hom) = U.hom
      rw [← Category.assoc, efac]
      exact Over.w a.openTorsor.eps)
  let homeoUOpen : ComplexPoint U ≃ₜ
      ComplexPoint (AlgebraicGeometry.ComplexPoint.openScheme A3 U') :=
    { toEquiv :=
        { toFun := Point.map eOver.hom
          invFun := Point.map eOver.inv
          left_inv := by
            intro z
            rw [← Point.map_comp_apply, eOver.hom_inv_id]
            exact Category.comp_id z
          right_inv := by
            intro z
            rw [← Point.map_comp_apply, eOver.inv_hom_id]
            exact Category.comp_id z }
      continuous_toFun := AlgebraicGeometry.Point.continuous_map eOver.hom
      continuous_invFun := AlgebraicGeometry.Point.continuous_map eOver.inv }
  have hvec_apply : ∀ (z : ComplexPoint A3) (j : Fin (2 + 1)),
      vecHomeo z j =
        (AlgebraicGeometry.ComplexPoint.affineSpaceEquiv
          (ULift.{0} (Fin a.dimension)) z) (idx j) := by
    intro z j
    change (AlgebraicGeometry.ComplexPoint.affineSpaceEquiv
      (ULift.{0} (Fin a.dimension)) z) (eIdx3 j) = _
    have heq : eIdx3 j = idx j := rfl
    rw [heq]
  have hvec_appTop : ∀ (z : ComplexPoint A3) (j : Fin (2 + 1)),
      vecHomeo z j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (z.left.appTop (AffineSpace.coord S (idx j))) := by
    intro z j
    rw [hvec_apply]
    exact AlgebraicGeometry.ComplexPoint.affineSpaceEquiv_apply
      (ULift.{0} (Fin a.dimension)) z (idx j)
  have hmem : ∀ z : ComplexPoint A3,
      z ∈ AlgebraicGeometry.Point.overOpen U' ↔ vecHomeo z ≠ 0 := by
    intro z
    have hU'set : (U' : Set A3.left) = Set.range a.openTorsor.eps.left := by
      dsimp [U']
      exact Scheme.Hom.coe_opensRange a.openTorsor.eps.left
    have h1 : z ∈ AlgebraicGeometry.Point.overOpen U' ↔
        ∀ i : ULift.{0} (Fin 1), ∃ j : ULift.{0} (Fin 3),
          z.underlying ∈ (AffineSpace (ULift.{0} (Fin a.dimension)) S).basicOpen
            (AffineSpace.coord S (coords.symm (i, j))) := by
      change z.underlying ∈ (U' : Set A3.left) ↔ _
      rw [hU'set, hrange]
    have h2 : (∀ i : ULift.{0} (Fin 1), ∃ j : ULift.{0} (Fin 3),
          z.underlying ∈ (AffineSpace (ULift.{0} (Fin a.dimension)) S).basicOpen
            (AffineSpace.coord S (coords.symm (i, j)))) ↔
        ∃ j' : Fin (2 + 1),
          z.underlying ∈ (AffineSpace (ULift.{0} (Fin a.dimension)) S).basicOpen
            (AffineSpace.coord S (idx j')) := by
      constructor
      · intro h
        obtain ⟨j, hj⟩ := h ⟨0⟩
        refine ⟨j.down, ?_⟩
        simpa [idx] using hj
      · intro h i
        obtain ⟨j', hj'⟩ := h
        refine ⟨⟨j'⟩, ?_⟩
        have hi : i = (⟨0⟩ : ULift.{0} (Fin 1)) := Subsingleton.elim _ _
        rw [hi]
        simpa [idx] using hj'
    have hbasic : ∀ j' : Fin (2 + 1),
        z.underlying ∈ (AffineSpace (ULift.{0} (Fin a.dimension)) S).basicOpen
          (AffineSpace.coord S (idx j')) ↔ vecHomeo z j' ≠ 0 := by
      intro j'
      have hz : z ∈ AlgebraicGeometry.Point.overOpen (⊤ : A3.left.Opens) := by
        change z.underlying ∈ (⊤ : A3.left.Opens)
        trivial
      have h := AlgebraicGeometry.Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero
        (K := ℂ) (X := A3) (U := ⊤)
        (AffineSpace.coord S (idx j')) z hz
      have hev : AlgebraicGeometry.Point.evaluate (⊤ : A3.left.Opens)
          (AffineSpace.coord S (idx j')) z = vecHomeo z j' := by
        rw [AlgebraicGeometry.ComplexPoint.evaluate_top_eq_appTop]
        exact (hvec_appTop z j').symm
      have h' : z.underlying ∈ (AffineSpace (ULift.{0} (Fin a.dimension)) S).basicOpen
          (AffineSpace.coord S (idx j')) ↔
          AlgebraicGeometry.Point.evaluate (⊤ : A3.left.Opens)
            (AffineSpace.coord S (idx j')) z ≠ 0 := h
      rw [hev] at h'
      exact h'
    have h3 : (∃ j' : Fin (2 + 1),
        z.underlying ∈ (AffineSpace (ULift.{0} (Fin a.dimension)) S).basicOpen
          (AffineSpace.coord S (idx j'))) ↔
        ∃ j' : Fin (2 + 1), vecHomeo z j' ≠ 0 :=
      exists_congr hbasic
    rw [h1, h2, h3]
    constructor
    · rintro ⟨j', hj'⟩ hzero
      exact hj' (by rw [hzero]; rfl)
    · intro hne
      by_contra hno
      apply hne
      funext j'
      by_contra hjne
      exact hno ⟨j', hjne⟩
  let affineHomeoSub : {z : ComplexPoint A3 // z ∈ AlgebraicGeometry.Point.overOpen U'} ≃ₜ
      {v : Fin (2 + 1) → ℂ // v ≠ 0} :=
    { toEquiv :=
        { toFun := fun z => ⟨vecHomeo z.1, (hmem z.1).mp z.2⟩
          invFun := fun v => ⟨vecHomeo.symm v.1, (hmem _).mpr (by simpa using v.2)⟩
          left_inv := by intro z; apply Subtype.ext; simp
          right_inv := by intro v; apply Subtype.ext; simp }
      continuous_toFun := Continuous.subtype_mk (vecHomeo.continuous.comp continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk (vecHomeo.symm.continuous.comp continuous_subtypeVal) _ }
  let coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) :=
    homeoUOpen.trans ((AlgebraicGeometry.ComplexPoint.openHomeomorph A3 U').trans affineHomeoSub)
  have hcoord_vec : ∀ u : ComplexPoint U,
      (coordinates u).val = vecHomeo (Point.map a.openTorsor.eps u) := by
    intro u
    have heps_over : eOver.hom ≫
        AlgebraicGeometry.ComplexPoint.openInclusion A3 U' = a.openTorsor.eps := by
      apply Over.OverMorphism.ext
      simpa [eOver, AlgebraicGeometry.ComplexPoint.openInclusion] using efac
    change (affineHomeoSub ((AlgebraicGeometry.ComplexPoint.openEquiv A3 U')
      (homeoUOpen u))).val = _
    change vecHomeo (AlgebraicGeometry.ComplexPoint.openEquiv A3 U'
      (homeoUOpen u)).1 = _
    rw [AlgebraicGeometry.ComplexPoint.openEquiv_coe]
    change vecHomeo (Point.map (AlgebraicGeometry.ComplexPoint.openInclusion A3 U')
      (Point.map eOver.hom u)) = vecHomeo (Point.map a.openTorsor.eps u)
    rw [← Point.map_comp_apply, heps_over]
  have hcoordEval : ∀ (u : ComplexPoint U) j, (coordinates u).val j =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (x j)) := by
    intro u j
    rw [hcoord_vec u, hvec_appTop]
    congr 1
  have hscaling : ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (u : 𝟙_ (Over S) ⟶ U) j,
      (coordinates (g • u)).val j =
        (((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (sigma := ULift (Fin 1)) (ClosedPointAction.baseIso.hom ≫ g)) ⟨0⟩ : ℂˣ) : ℂ) *
          (coordinates u).val j := by
    intro g u j
    let hbase : (Spec (CommRingCat.of ℂ)).asOver S ⟶ 𝟙_ (Over S) :=
      ClosedPointAction.baseIso (R := ℂ).hom
    let g' : (Spec (CommRingCat.of ℂ)).asOver S ⟶ (T).X := hbase ≫ g
    let v : (Spec (CommRingCat.of ℂ)).asOver S ⟶ A3 :=
      hbase ≫ (u ≫ a.openTorsor.eps)
    have hbase_left : hbase.left = 𝟙 S := by
      have hself : (Spec (CommRingCat.of ℂ) ↘ Spec (CommRingCat.of ℂ)) = 𝟙 S := by
        rw [AlgebraicGeometry.specOverSpec_over (R := CommRingCat.of ℂ)
          (A := CommRingCat.of ℂ)]
        simp
      have hw' : Over.Hom.left hbase =
          Spec (CommRingCat.of ℂ) ↘ Spec (CommRingCat.of ℂ) := by
        simpa using Over.w hbase
      exact hw'.trans hself
    have hbase_comp_left : ∀ {X : Over S} (f : 𝟙_ (Over S) ⟶ X),
        Over.Hom.left (hbase ≫ f) = Over.Hom.left f := by
      intro X f
      rw [Over.comp_left, hbase_left]
      exact Category.id_comp (Over.Hom.left f)
    have hmap : (g • u) ≫ a.openTorsor.eps = g • (u ≫ a.openTorsor.eps) :=
      IsModHom.map_smul a.openTorsor.eps g u
    have hcomp : hbase ≫ (g • (u ≫ a.openTorsor.eps)) =
        (hbase ≫ g) • (hbase ≫ (u ≫ a.openTorsor.eps)) :=
      ModObj.comp_smul (M := (T).X) (X := A3) hbase g (u ≫ a.openTorsor.eps)
    have hsmul : (hbase ≫ g) • (hbase ≫ (u ≫ a.openTorsor.eps)) =
        lift g' v ≫ γ[(T).X, A3] := by
      rw [CategoryTheory.Hom.smul_def]
    have h_over : lift g' v ≫ γ[(T).X, A3] =
        hbase ≫ ((g • u) ≫ a.openTorsor.eps) := by
      calc
        lift g' v ≫ γ[(T).X, A3]
            = (hbase ≫ g) • (hbase ≫ (u ≫ a.openTorsor.eps)) := hsmul.symm
        _ = hbase ≫ (g • (u ≫ a.openTorsor.eps)) := hcomp.symm
        _ = hbase ≫ ((g • u) ≫ a.openTorsor.eps) := by rw [← hmap]
    have hrawL : (ConcreteCategory.hom (Scheme.Hom.appTop
        (Over.Hom.left (lift g' v ≫ γ[(T).X, A3]))))
        (AffineSpace.coord S (coords.symm (⟨0⟩, ⟨j⟩))) =
        (g • u).left.appTop (x j) := by
      rw [h_over, hbase_comp_left (f := (g • u) ≫ a.openTorsor.eps),
        Over.comp_left, Scheme.Hom.comp_appTop]
      rfl
    have hrawR : (ConcreteCategory.hom (Scheme.Hom.appTop
        (Over.Hom.left v)))
        (AffineSpace.coord S (coords.symm (⟨0⟩, ⟨j⟩))) =
        u.left.appTop (x j) := by
      change (ConcreteCategory.hom (Scheme.Hom.appTop
        (Over.Hom.left (hbase ≫ (u ≫ a.openTorsor.eps)))))
        (AffineSpace.coord S (coords.symm (⟨0⟩, ⟨j⟩))) = u.left.appTop (x j)
      rw [hbase_comp_left (f := u ≫ a.openTorsor.eps), Over.comp_left,
        Scheme.Hom.comp_appTop]
      rfl
    have hH := hact ℂ g' v ⟨0⟩ ⟨j⟩
    dsimp only at hH
    rw [hrawL] at hH
    let giapp : Γ(Spec (CommRingCat.of ℂ), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        (↑(TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (sigma := ULift (Fin 1)) g' ⟨0⟩))
    let vapp : Γ(Spec (CommRingCat.of ℂ), ⊤) :=
      (ConcreteCategory.hom (Scheme.Hom.appTop (Over.Hom.left v)))
        (AffineSpace.coord S (coords.symm (⟨0⟩, ⟨j⟩)))
    have hH' : (g • u).left.appTop (x j) = giapp * vapp := hH
    have hfin := congrArg (fun z : Γ(Spec (CommRingCat.of ℂ), ⊤) =>
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom z) hH'
    have hmap_mul : ∀ a b : Γ(Spec (CommRingCat.of ℂ), ⊤),
        (ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) (a * b) =
          (ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) a *
            (ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) b := by
      intro a b
      exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.map_mul a b
    have hgi : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom giapp =
        ((↑(TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
            (sigma := ULift (Fin 1)) g' ⟨0⟩) : ℂˣ) : ℂ) := by
      simp [giapp]
    have hvar : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom vapp =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (x j)) := by
      change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((ConcreteCategory.hom (Scheme.Hom.appTop (Over.Hom.left v)))
          (AffineSpace.coord S (coords.symm (⟨0⟩, ⟨j⟩)))) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (x j))
      rw [hrawR]
    have hfin' : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((g • u).left.appTop (x j)) =
        (((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (sigma := ULift (Fin 1)) (ClosedPointAction.baseIso.hom ≫ g)) ⟨0⟩ : ℂˣ) : ℂ) *
          (coordinates u).val j := by
      rw [hcoordEval u j]
      refine hfin.trans ?_
      calc
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (giapp * vapp)
            = (ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) giapp *
                (ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) vapp :=
              hmap_mul giapp vapp
        _ = ((↑(TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
              (sigma := ULift (Fin 1)) g' ⟨0⟩) : ℂˣ) : ℂ) *
              (ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) vapp := by
              rw [show (ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) giapp =
                ((↑(TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
                  (sigma := ULift (Fin 1)) g' ⟨0⟩) : ℂˣ) : ℂ) from hgi]
        _ = ((↑(TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
              (sigma := ULift (Fin 1)) g' ⟨0⟩) : ℂˣ) : ℂ) *
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (x j)) := by
              rw [show (ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) vapp =
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (x j)) from hvar]
        _ = _ := by
              change _ = (((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
                (sigma := ULift (Fin 1)) (ClosedPointAction.baseIso.hom ≫ g)) ⟨0⟩ : ℂˣ) : ℂ) *
                  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (x j))
              rfl
    calc
      (coordinates (g • u)).val j
          = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
              ((g • u).left.appTop (x j)) := hcoordEval (g • u) j
      _ = _ := hfin'
      _ = (((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (sigma := ULift (Fin 1)) (ClosedPointAction.baseIso.hom ≫ g)) ⟨0⟩ : ℂˣ) : ℂ) *
          (coordinates u).val j := by rw [hcoordEval u j]
  have hcover : ∀ p : U.left, ∃ j, p ∈ U.left.basicOpen (x j) := by
    intro p
    have hp : a.openTorsor.eps.left p ∈ Set.range a.openTorsor.eps.left := ⟨p, rfl⟩
    rw [hrange] at hp
    obtain ⟨j, hj⟩ := hp ⟨0⟩
    refine ⟨j.down, ?_⟩
    have hj' : a.openTorsor.eps.left p ∈
        (AffineSpace (ULift.{0} (Fin a.dimension)) S).basicOpen
          (AffineSpace.coord S (idx j.down)) := by
      simpa [idx] using hj
    have hmem : p ∈ a.openTorsor.eps.left ⁻¹ᵁ
        (AffineSpace (ULift.{0} (Fin a.dimension)) S).basicOpen
          (AffineSpace.coord S (idx j.down)) := hj'
    have hpre := Scheme.preimage_basicOpen_top (X := U.left)
      (Y := (AffineSpace (ULift.{0} (Fin a.dimension)) S))
      a.openTorsor.eps.left (AffineSpace.coord S (idx j.down))
    rw [hpre] at hmem
    exact hmem
  have hlift : ∀ (Z : Over S) (φ : Fin (2 + 1) → Γ(Z.left, ⊤)),
      (∀ z : Z.left, ∃ j, z ∈ Z.left.basicOpen (φ j)) →
      ∃ f : Z ⟶ U, ∀ j, f.left.appTop (x j) = φ j := by
    intro Z φ hcoverZ
    let φvec : ULift.{0} (Fin a.dimension) → Γ(Z.left, ⊤) :=
      fun k => φ (coords k).2.down
    let ψZ : Z.left ⟶ AffineSpace (ULift.{0} (Fin a.dimension)) S :=
      AffineSpace.homOfVector Z.hom φvec
    have hψ_coord : ∀ j : Fin (2 + 1),
        ψZ.appTop (AffineSpace.coord S (idx j)) = φ j := by
      intro j
      have hk : (coords (idx j)).2.down = j := by
        simpa [idx] using congrArg (fun p : ULift.{0} (Fin 3) => p.down)
          (coords.apply_symm_apply (⟨0⟩, ⟨j⟩))
      change (AffineSpace.homOfVector Z.hom φvec).appTop
        (AffineSpace.coord S (idx j)) = φ j
      rw [AlgebraicGeometry.AffineSpace.homOfVector_appTop_coord]
      change φ (coords (idx j)).2.down = φ j
      rw [hk]
    have hrange_sub : Set.range ψZ ⊆ Set.range a.openTorsor.eps.left := by
      intro p hp
      obtain ⟨z, rfl⟩ := hp
      apply (hrange (ψZ z)).mpr
      intro i
      obtain ⟨j, hj⟩ := hcoverZ z
      refine ⟨⟨j⟩, ?_⟩
      have hi : i = (⟨0⟩ : ULift.{0} (Fin 1)) := Subsingleton.elim _ _
      rw [hi]
      have hcoord_eq : ψZ.appTop
          (AffineSpace.coord S (coords.symm (⟨0⟩, ⟨j⟩))) = φ j := by
        simpa [idx] using hψ_coord j
      have hzpre : z ∈ Z.left.basicOpen
          (ψZ.appTop (AffineSpace.coord S (coords.symm (⟨0⟩, ⟨j⟩)))) := by
        rw [hcoord_eq]
        exact hj
      have hpre := Scheme.preimage_basicOpen_top (X := Z.left)
        (Y := (AffineSpace (ULift.{0} (Fin a.dimension)) S))
        ψZ (AffineSpace.coord S (coords.symm (⟨0⟩, ⟨j⟩)))
      rw [← hpre] at hzpre
      exact hzpre
    let liftZ : Z.left ⟶ U.left :=
      IsOpenImmersion.lift a.openTorsor.eps.left ψZ hrange_sub
    have hlift_fac : liftZ ≫ a.openTorsor.eps.left = ψZ :=
      IsOpenImmersion.lift_fac a.openTorsor.eps.left ψZ hrange_sub
    have hfw : liftZ ≫ U.hom = Z.hom := by
      rw [← Over.w a.openTorsor.eps]
      rw [← Category.assoc, hlift_fac]
      exact AffineSpace.homOfVector_over Z.hom φvec
    let f : Z ⟶ U := Over.homMk liftZ hfw
    refine ⟨f, ?_⟩
    intro j
    change liftZ.appTop
      (a.openTorsor.eps.left.appTop (AffineSpace.coord S (idx j))) = φ j
    calc
      liftZ.appTop (a.openTorsor.eps.left.appTop
          (AffineSpace.coord S (idx j)))
          = ((liftZ ≫ a.openTorsor.eps.left).appTop)
              (AffineSpace.coord S (idx j)) := by
            rw [Scheme.Hom.comp_appTop]
            rfl
      _ = ψZ.appTop (AffineSpace.coord S (idx j)) := by rw [hlift_fac]
      _ = φ j := hψ_coord j
  refine ⟨U, B, act, π, x, coordinates, ?_⟩
  exact ⟨hSU, hSepU, hIntU, a.openTorsor.isTorsor, hSπ, hIntB, hProjB, hDimB,
    hcoordEval, hscaling, hcover, hlift⟩

end HodgeAtoms
