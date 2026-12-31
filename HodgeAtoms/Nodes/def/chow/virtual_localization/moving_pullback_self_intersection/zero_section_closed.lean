module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionSectionSigma
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.disjoint_specialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_complement_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_complement_pullback.fully_faithful_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_proper
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv

/-!
# Zero-section pullback identity `hZ₀_eq_zero` on the projective completion `P_X(E ⊕ 𝒪_X)`

For any closed substack `Z₀ ⊂ P = P_X(E ⊕ 𝒪_X)` identified with `X` via the canonical section
`σ = j ∘ s₀ = projectiveCompletionSectionSigma : X ↪ P`, we prove the `hZ₀_eq_zero` hypothesis
of `zeroSection_selfIntersection_eq_topChern_of_tautologicalSection`:
for every `γ ∈ A_d(Z₀)`,
`j^* ((i_{Z₀})_* γ) = (s₀)_* (q_* ((i_{Z₀})_* γ))`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- For any open immersion `j : V ↪ P` and morphism `s₀ : X ⟶ V` with `σ = s₀ ≫ j`, the
canonical comparison morphism `X ⟶ X ×_P V` induced by `(𝟙 X, s₀)` is a fibrewise equivalence
(because a representable open immersion is a monomorphism on fibres). -/
theorem section_pullback_openImmersion_isFiberwiseEquiv {K : Type u} [Field K]
    {X V P : StackOver (Spec (CommRingCat.of K))}
    (s₀ : StackOver.Hom X V) (j : StackOver.Hom V P)
    (hjOpen : representableOpenImmersion P.X.toSchPseudofunctor V.X.toSchPseudofunctor j.left) :
    let σ : StackOver.Hom X P :=
      CategoryStruct.comp (X := StackOver.toOver X) (Y := StackOver.toOver V)
        (Z := StackOver.toOver P) s₀ j
    ∃ e : StackOver.Hom X (StackOver.twoFibreProduct σ j),
      e.left.IsFiberwiseEquiv ∧
      CategoryStruct.comp (X := StackOver.toOver X)
        (Y := StackOver.toOver (StackOver.twoFibreProduct σ j))
        (Z := StackOver.toOver X) e (StackOver.twoFibreProductFst σ j) = 𝟙 (StackOver.toOver X) ∧
      CategoryStruct.comp (X := StackOver.toOver X)
        (Y := StackOver.toOver (StackOver.twoFibreProduct σ j))
        (Z := StackOver.toOver V) e (StackOver.twoFibreProductSnd σ j) = s₀ := by
  intro σ
  have hσ : σ.left = s₀.left ≫ j.left := rfl
  let e : (𝟙 X.X.toSchPseudofunctor ≫ σ.left :
      X.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor) ≅ s₀.left ≫ j.left :=
    eqToIso (by
      first
        | exact congrArg Over.Hom.left (Category.id_comp (show StackOver.toOver X ⟶ StackOver.toOver P from σ))
        | exact (Category.id_comp (C := StackInGroupoids.{u}) (X := X.X) (Y := P.X) σ.left).trans hσ)
  let L : StackInGroupoids.Hom X.X (StackOver.twoFibreProduct σ j).X :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} σ.left j.left (𝟙 X.X.toSchPseudofunctor)
      s₀.left e
  have hBase : L.vcomp (StackOver.twoFibreProduct σ j).toBase = X.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    rfl
  refine ⟨Over.homMk L hBase, ?_, ?_, ?_⟩
  · refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff L).2 fun T => ?_
    obtain ⟨b₂, b₁⟩ := representableOpenImmersion_fibre_fullyFaithful j.left hjOpen T
    exact isEquivalence_lift_app_of_fst σ.left j.left (𝟙 X.X.toSchPseudofunctor) s₀.left e ⟨op T⟩
      (inferInstanceAs (𝟭 (X.X.toSchPseudofunctor.obj ⟨op T⟩)).Full)
      (inferInstanceAs (𝟭 (X.X.toSchPseudofunctor.obj ⟨op T⟩)).Faithful) b₁ b₂
      fun x _ _ => ⟨x, ⟨Iso.refl _⟩⟩
  · exact Over.OverMorphism.ext (lift_comp_fst_eq σ.left j.left (𝟙 X.X.toSchPseudofunctor)
      s₀.left e)
  · exact Over.OverMorphism.ext (lift_comp_snd_eq σ.left j.left (𝟙 X.X.toSchPseudofunctor)
      s₀.left e)

/-- Discharges the `hZ₀_eq_zero` hypothesis of
`zeroSection_selfIntersection_eq_topChern_of_tautologicalSection` for any closed substack
`Z₀ ⊂ P = P_X(E ⊕ 𝒪_X)` identified with `X` via `σ = projectiveCompletionSectionSigma`. -/
theorem projectiveCompletion_hZ₀_eq_zero {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford (bundleTotalSpace (W := X) hX.1 bundle).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (bundleTotalSpace (W := X) hX.1 bundle) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (bundleTotalSpace (W := X) hX.1 bundle))
    (hs₀Proper : IsProperMorphismDMStacks hX hV (vectorBundleZeroSectionOver X hX.1 E bundle))
    (Z₀ : ClosedSubstack (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1.X)
    (eZ : StackOver.Hom X (Z₀.toStackOver (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1))
    (heZEquiv : eZ.left.IsFiberwiseEquiv)
    (heZComp :
      let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
      CategoryStruct.comp (X := StackOver.toOver X)
        (Y := StackOver.toOver (Z₀.toStackOver P)) (Z := StackOver.toOver P)
        eZ (Z₀.inclusionOver P) =
      projectiveCompletionSectionSigma X hX.1 E bundle.rank_eq bundle) :
    let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let q := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
    let V := bundleTotalSpace (W := X) hX.1 bundle
    let s₀ := vectorBundleZeroSectionOver X hX.1 E bundle
    let j : StackOver.Hom V P :=
      CategoryStruct.comp
        (X := StackOver.toOver V)
        (Y := StackOver.toOver (projectiveCompletionAffineChart X hX.1 E bundle.rank_eq))
        (Z := StackOver.toOver P)
        (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle)
        (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq)
    let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
        HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
        stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
    let hqProper : IsProperMorphismDMStacks hP hX q := stackProjectiveBundle_isProper hX _ _
    ∀ (hZ : IsDeligneMumford (Z₀.toStackOver P).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver P) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver P))
      (hi : IsProperMorphismDMStacks hZ hP (Z₀.inclusionOver P))
      (hj : IsFlatMorphismDMStacks j.left) (hj0 : IsPureRelativeDimensionDMStacks j.left 0)
      (d : ℤ) (γ : rationalChowGroup (Z₀.toStackOver P).X d),
      rationalChowFlatPullback hV hP j hj 0 hj0 d
        (chowProperPushforward K d hZ hP (Z₀.inclusionOver P) hi γ) =
      rationalChowReindex (Int.add_zero d).symm
        (chowProperPushforward K d hX hV s₀ hs₀Proper
          (chowProperPushforward K d hP hX q hqProper
            (chowProperPushforward K d hZ hP (Z₀.inclusionOver P) hi γ))) := by
  intro P q V s₀ j hP hqProper hZ hi hj hj0 d γ
  let σ : StackOver.Hom X P := projectiveCompletionSectionSigma X hX.1 E bundle.rank_eq bundle
  have hσEq : σ = CategoryStruct.comp (X := StackOver.toOver X)
      (Y := StackOver.toOver V) (Z := StackOver.toOver P) s₀ j := rfl
  -- Since `eZ : X ≃ Z₀` is an equivalence, `γ = (eZ)_* α` and `(i_{Z₀})_* γ = σ_* α`.
  obtain ⟨heZProp, heZFlat, heZDim⟩ := equiv_isProper_flat_pureDimensionZero hX hZ eZ heZEquiv
  let α : rationalChowGroup X.X d :=
    rationalChowReindex (Int.add_zero d) (rationalChowFlatPullback hX hZ eZ heZFlat 0 heZDim d γ)
  have hγ : chowProperPushforward K d hX hZ eZ heZProp α = γ :=
    chowProperPushforward_flatPullback_of_equiv hX hZ eZ heZEquiv heZProp heZFlat heZDim d γ
  have hσProp : IsProperMorphismDMStacks hX hP σ :=
    Eq.subst (motive := fun s : StackOver.Hom X P => IsProperMorphismDMStacks hX hP s) heZComp
      (dmStackProperComposition hX hZ hP eZ (Z₀.inclusionOver P) heZProp hi)
  have hiγ : chowProperPushforward K d hZ hP (Z₀.inclusionOver P) hi γ =
      chowProperPushforward K d hX hP σ hσProp α :=
    ((chowProperPushforward_of_comp_eq hX hZ hP d eZ (Z₀.inclusionOver P) σ heZComp heZProp hi
      hσProp α).trans
        (congrArg (fun y => chowProperPushforward K d hZ hP (Z₀.inclusionOver P) hi y) hγ)).symm
  -- `q_* (σ_* α) = (σ ≫ q)_* α = α`.
  have hqσ : chowProperPushforward K d hP hX q hqProper
      (chowProperPushforward K d hX hP σ hσProp α) = α :=
    (chowProperPushforward_of_comp_eq hX hP hX d σ q (𝟙 (StackOver.toOver X))
      (projectiveCompletionSectionSigma_proj X hX.1 E bundle.rank_eq bundle) hσProp hqProper
      (dmStackProperIdentity X hX) α).symm.trans
        (LinearMap.congr_fun (chowProperPushforward_id K d hX).2 α)
  -- `j^* (σ_* α) = (s₀)_* α` by flat proper base change on `X ×_P V ≃ X`.
  have hgraph : (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle).left.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff
      (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle).left).2
      (projectiveCompletionGraphMap_isEquiv X hX.1 E bundle.rank_eq bundle)
  have hjOpen : representableOpenImmersion P.X.toSchPseudofunctor V.X.toSchPseudofunctor j.left :=
    representableOpenImmersion_vcomp_of_isFiberwiseEquiv
      (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle).left hgraph
      (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq).left
      (projectiveCompletionAffineChartIncl_isOpen X hX.1 E bundle.rank_eq)
  obtain ⟨eXV, heXVEquiv, heXVFst, heXVSnd⟩ :=
    section_pullback_openImmersion_isFiberwiseEquiv s₀ j hjOpen
  obtain ⟨hFstFlat, hFstDim⟩ :=
    twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hP hV hX j σ hj 0 hj0
  obtain ⟨hXV, hSndProp, hBC⟩ :=
    flatProperBaseChange hX hP hV σ hσProp j hj 0 hj0 hFstFlat hFstDim d
  obtain ⟨heXVProp, -, -⟩ := equiv_isProper_flat_pureDimensionZero hX hXV eXV heXVEquiv
  obtain ⟨hIdFlat, hIdDim, -⟩ := rationalChowFlatPullback_id X hX
  have hFstPull : rationalChowFlatPullback hXV hX (StackOver.twoFibreProductFst σ j)
      hFstFlat 0 hFstDim d α =
      chowProperPushforward K (d + ((0 : ℕ) : ℤ)) hX hXV eXV heXVProp
        (rationalChowReindex (Int.add_zero d).symm α) :=
    (rationalChowFlatPullback_eq_pushforward_of_equiv hX hXV hX eXV heXVEquiv heXVProp
      (StackOver.twoFibreProductFst σ j) (𝟙 (StackOver.toOver X))
      ⟨eqToIso (congrArg Over.Hom.left heXVFst)⟩ hFstFlat hIdFlat 0 hFstDim hIdDim d α).trans
      (congrArg (fun y => chowProperPushforward K (d + ((0 : ℕ) : ℤ)) hX hXV eXV heXVProp y)
        (rationalChowFlatPullback_id_eq_reindex hX hIdFlat hIdDim d α))
  have hL : rationalChowFlatPullback hV hP j hj 0 hj0 d
        (chowProperPushforward K d hX hP σ hσProp α) =
      rationalChowReindex (Int.add_zero d).symm
        (chowProperPushforward K d hX hV s₀ hs₀Proper α) :=
    (LinearMap.congr_fun hBC α).trans
      ((congrArg (fun y => chowProperPushforward K (d + ((0 : ℕ) : ℤ)) hXV hV
        (StackOver.twoFibreProductSnd σ j) hSndProp y) hFstPull).trans
      ((chowProperPushforward_of_comp_eq hX hXV hV (d + ((0 : ℕ) : ℤ)) eXV
        (StackOver.twoFibreProductSnd σ j) s₀ heXVSnd heXVProp hSndProp hs₀Proper _).symm.trans
      (chowProperPushforward_reindex hX hV s₀ hs₀Proper (Int.add_zero d).symm α)))
  exact (congrArg (fun y => rationalChowFlatPullback hV hP j hj 0 hj0 d y) hiγ).trans
    (hL.trans (congrArg (fun y => rationalChowReindex (Int.add_zero d).symm
      (chowProperPushforward K d hX hV s₀ hs₀Proper y))
      ((congrArg (fun y => chowProperPushforward K d hP hX q hqProper y) hiγ).trans hqσ).symm))

end HodgeAtoms.Stack
