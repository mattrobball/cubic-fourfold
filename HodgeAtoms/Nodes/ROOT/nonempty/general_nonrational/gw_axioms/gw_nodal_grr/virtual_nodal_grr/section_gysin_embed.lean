module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_projection_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.deformation_rigidity
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.projection_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For the deformation geometry of a regular closed immersion against the identity, the cone
embedding on the zero fibre is a fiberwise equivalence and the second projection of the
2-fibre product is a fiberwise equivalence. -/
theorem refinedGysinGeometry_embed_isFiberwiseEquiv_of_id
    {K : Type u} [Field K] {M C : StackOver (Spec (CommRingCat.of K))}
    (hM : IsSeparatedDMFiniteType M) (hC : IsSeparatedDMFiniteType C)
    (s : StackOver.Hom M C)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct (𝟙 C.toOver) s))
    {d : ℕ} (F : RefinedGysinGeometry s (𝟙 C.toOver) d hW) :
    F.embed.left.IsFiberwiseEquiv ∧
      (StackOver.twoFibreProductSnd (𝟙 C.toOver) s).left.IsFiberwiseEquiv := by
  classical
  let idHom : StackOver.Hom C C := 𝟙 C.toOver
  let W := StackOver.twoFibreProduct (𝟙 C.toOver) s
  let fst : StackOver.Hom W C := StackOver.twoFibreProductFst (𝟙 C.toOver) s
  let snd : StackOver.Hom W M := StackOver.twoFibreProductSnd (𝟙 C.toOver) s
  -- Step 1: the second projection of `C ×_C M` is a fiberwise equivalence.
  have hsq1 : IsTwoCartesian snd.left fst.left s.left idHom.left :=
    isTwoCartesian_swap
      (stackTwoFibreProductCartesianCell_isTwoCartesian idHom.left s.left)
  have hidC : idHom.left.IsFiberwiseEquiv :=
    StackInGroupoids.Hom.isFiberwiseEquiv_id C.X
  have hsnd : snd.left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hsq1 hidC
  -- Step 2: the pulled-back normal bundle maps fiberwise equivalently to the original normal cone.
  have htoOrig : F.toOriginalCone.left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom F.normalIsPullback hsnd
  -- Step 3: the base deformation space has an algebraic total space.
  obtain ⟨T, p, -, -, hpEt, hpSurj⟩ := exists_affine_etale_atlas C hC.1 hC.2.2
  obtain ⟨U, i, j, hi, hcart⟩ :=
    exists_scheme_closed_chart s.left F.baseDeformation.centreClosed p.left
  letI : AlgebraicGeometry.IsClosedImmersion i := hi
  obtain ⟨a, haEt, haSurj, -, -⟩ :=
    F.baseDeformation.chart_atlas T p hpEt hpSurj U i j hcart
  have haSm : IsRepresentableWith (HoldsViaSome @Smooth) a := by
    refine ⟨haEt.1, haEt.2.1, fun T' t' => ?_⟩
    obtain ⟨R, hR⟩ := haEt.2.2 T' t'
    obtain ⟨π, hπ⟩ := hR
    exact ⟨R, π, by
      haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      infer_instance⟩
  let A₀ : SmoothAtlas F.baseDeformation.total.X.toSchPseudofunctor :=
    { U := (Scheme.IdealSheafData.deformationSpace i.ker).left
      map := a
      isSmooth := haSm
      isSurjective := haSurj }
  have hD₀ : IsAlgebraicStack F.baseDeformation.total.X :=
    SmoothAtlas.isAlgebraicStack _ A₀
  -- Step 4: base change of deformation spaces along the identity, and its flatness.
  obtain ⟨φ, hφpar, hφproj, -, hφflat⟩ :=
    stackDeformation_baseChange_square idHom snd hsq1
      F.baseDeformation F.deformation hC hC
  have hidFlat : IsFlatMorphismDMStacks idHom.left :=
    (equiv_isProper_flat_pureDimensionZero hC hC idHom hidC).2.1
  have hφCart : IsTwoCartesian φ.left F.deformation.projection.left
      F.baseDeformation.projection.left idHom.left := hφflat hidFlat
  have hφEquiv : φ.left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hφCart hidC
  -- Step 5: rigidity compares the deformation comparison with the base-change map.
  obtain ⟨Vd, q, hqEt, hqSurj⟩ := F.deformationFinite.1.exists_etale_atlas
  have hqSm : IsRepresentableWith (HoldsViaSome @Smooth) q := by
    refine ⟨hqEt.1, hqEt.2.1, fun T' t' => ?_⟩
    obtain ⟨R, hR⟩ := hqEt.2.2 T' t'
    obtain ⟨π, hπ⟩ := hR
    exact ⟨R, π, by
      haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      infer_instance⟩
  let Ad : SmoothAtlas F.deformation.total.X.toSchPseudofunctor :=
    { U := Vd
      map := q
      isSmooth := hqSm
      isSurjective := hqSurj }
  have hprojSep : IsRepresentableWith IsSeparatedHom F.baseDeformation.projection.left :=
    StackDeformationSpace.isRepresentableWith_isSeparatedHom_projection F.baseDeformation hC
  have hprojEquiv : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := F.deformation.total.X.toSchPseudofunctor)
      (G := C.X.toSchPseudofunctor))
      (F.deformationMap.left.vcomp F.baseDeformation.projection.left)
      (φ.left.vcomp F.baseDeformation.projection.left)) := by
    obtain ⟨h1⟩ := F.deformationProjection
    obtain ⟨h2⟩ := hφproj
    exact ⟨h1 ≪≫ h2.symm⟩
  have hDMflat : IsFlatMorphismDMStacks
      (F.deformationMap.left.vcomp F.baseDeformation.parameter) := by
    rw [F.deformationParameter]
    exact F.parameterFlat
  have hDMpar : F.deformationMap.left.vcomp F.baseDeformation.parameter =
      φ.left.vcomp F.baseDeformation.parameter :=
    F.deformationParameter.trans hφpar.symm
  have hDMiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := F.deformation.total.X.toSchPseudofunctor)
      (G := F.baseDeformation.total.X.toSchPseudofunctor))
      F.deformationMap.left φ.left) :=
    StackDeformationSpace.nonempty_iso_of_projection F.baseDeformation hC hD₀ hprojSep
      Ad hqEt F.deformationMap φ hDMflat hDMpar hprojEquiv
  -- Step 6: the induced map of zero fibres is a fiberwise equivalence.
  obtain ⟨φ₀, hφ₀⟩ := exists_zero_fibre_map F.baseDeformation F.deformation φ hφpar
  have hφ₀Equiv : φ₀.left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hφ₀ hφEquiv
  -- Step 7: compare the cone embedding with the map of zero fibres.
  obtain ⟨η₁⟩ := F.embedIsSpecialFibre
  obtain ⟨cell⟩ := hφ₀.twoCell
  obtain ⟨ηDM⟩ := hDMiso
  let eHom : StackInGroupoids.Hom
      (F.deformation.zero.toStackOver F.deformation.total).X
      (F.baseDeformation.zero.toStackOver F.baseDeformation.total).X :=
    F.embed.left.vcomp F.toOriginalCone.left
  let inc : (F.deformation.zero.toStackOver F.deformation.total).X.toSchPseudofunctor ⟶
      F.deformation.total.X.toSchPseudofunctor :=
    (F.deformation.zero.inclusionOver F.deformation.total).left
  let inc₀ : (F.baseDeformation.zero.toStackOver F.baseDeformation.total).X.toSchPseudofunctor ⟶
      F.baseDeformation.total.X.toSchPseudofunctor :=
    (F.baseDeformation.zero.inclusionOver F.baseDeformation.total).left
  letI : Category (Pseudofunctor.StrongTrans
      (F.deformation.zero.toStackOver F.deformation.total).X.toSchPseudofunctor
      F.baseDeformation.total.X.toSchPseudofunctor) :=
    CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (B := LocallyDiscrete Scheme.{u}ᵒᵖ) (C := Cat.{u, u + 1})
      (F := (F.deformation.zero.toStackOver F.deformation.total).X.toSchPseudofunctor)
      (G := F.baseDeformation.total.X.toSchPseudofunctor)
  have η : (eHom.vcomp inc₀) ≅ (φ₀.left.vcomp inc₀) :=
    η₁ ≪≫ Bicategory.whiskerLeftIso inc ηDM ≪≫ cell.symm
  obtain ⟨η', -⟩ := liftModification_closedSubstack F.baseDeformation.total
    F.baseDeformation.zero eHom φ₀.left η
  have hcomp : eHom.IsFiberwiseEquiv :=
    isFiberwiseEquiv_of_iso η' hφ₀Equiv
  -- Step 8: cancel the equivalence `toOriginalCone` on the right.
  refine ⟨?_, hsnd⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  have hcompT : (eHom.app (.mk (Opposite.op T))).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff eHom).mp hcomp T
  have htoT : (F.toOriginalCone.left.app (.mk (Opposite.op T))).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp htoOrig T
  letI : (F.toOriginalCone.left.app (.mk (Opposite.op T))).toFunctor.IsEquivalence := htoT
  letI : ((F.embed.left.app (.mk (Opposite.op T))).toFunctor ⋙
      (F.toOriginalCone.left.app (.mk (Opposite.op T))).toFunctor).IsEquivalence := hcompT
  exact CategoryTheory.Functor.isEquivalence_of_comp_right
    (F.embed.left.app (.mk (Opposite.op T))).toFunctor
    (F.toOriginalCone.left.app (.mk (Opposite.op T))).toFunctor

end HodgeAtoms.Stack
