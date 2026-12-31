module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.normal_cone_embedding_in_bundle
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
public import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.specializationFlatPullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.specialization_push
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.open_square
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.open_flat_dim
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.parameter_flat
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.chow_degree_transport
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- **Zero-section Gysin and flat pullback along a map of bundles over the same base.**
For a flat pure-dimensional map `pr` between the total spaces of two bundles containing the normal
cones, the zero-section Gysin of the larger bundle equals the zero-section Gysin of the smaller
one after flat pullback. -/
theorem zeroSectionGysin_flatPullback_of_projection
    {K : Type u} [Field K]
    {F M V : StackOver (Spec (CommRingCat.of K))}
    (hF : IsSeparatedDMFiniteType F)
    {w : StackOver.Hom F M} {z : StackOver.Hom F V}
    {s t r : ℕ} {N E : StackFiniteLocallyFreeModule F.X}
    (G : NormalConeEmbeddingInBundle w hF s N)
    (L : NormalConeEmbeddingInBundle z hF t E)
    (pr : StackOver.Hom (bundleTotalSpace hF.1 L.bundle) (bundleTotalSpace hF.1 G.bundle))
    (hpr : IsFlatMorphismDMStacks pr.left)
    (hprd : IsPureRelativeDimensionDMStacks pr.left r)
    (ht : t = r + s)
    (hproj : Nonempty (@Iso
      ((bundleTotalSpace hF.1 L.bundle).X.toSchPseudofunctor ⟶
        F.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (pr.left.vcomp (bundleProj hF.1 G.bundle).left)
      (bundleProj hF.1 L.bundle).left))
    (d : ℤ)
    (ζ : rationalChowGroup (bundleTotalSpace hF.1 G.bundle).X (d + (s : ℤ))) :
    rationalChowZeroSectionGysin F hF t E L.bundle L.bundleFinite L.bundleFlat L.bundleDim d
      (rationalChowReindex (X := (bundleTotalSpace hF.1 L.bundle).X)
        (show (d + (s : ℤ)) + (r : ℤ) = d + (t : ℤ) by omega)
        (rationalChowFlatPullback L.bundleFinite G.bundleFinite pr hpr r hprd (d + (s : ℤ)) ζ)) =
    rationalChowZeroSectionGysin F hF s N G.bundle G.bundleFinite G.bundleFlat G.bundleDim d ζ := by
  classical
  subst t
  let ξ := rationalChowZeroSectionGysin F hF s N G.bundle G.bundleFinite G.bundleFlat G.bundleDim d ζ
  have hζ : ζ = rationalChowFlatPullback G.bundleFinite hF (bundleProj hF.1 G.bundle)
      G.bundleFlat s G.bundleDim d ξ :=
    (rationalChowFlatPullback_rationalChowZeroSectionGysin F hF s N G.bundle
      G.bundleFinite G.bundleFlat G.bundleDim d ζ).symm
  let fg : StackOver.Hom (bundleTotalSpace hF.1 L.bundle) F :=
    Over.homMk (pr.left ≫ (bundleProj hF.1 G.bundle).left)
      (by rw [Category.assoc, Over.w (bundleProj hF.1 G.bundle), Over.w pr])
  obtain ⟨hfg_flat, hfg_dim, hcomp⟩ := rationalChowFlatPullback_comp
    L.bundleFinite G.bundleFinite hF pr (bundleProj hF.1 G.bundle)
    hpr G.bundleFlat r s hprd G.bundleDim d
  obtain ⟨cell⟩ := hproj
  have hfg_dim' : IsPureRelativeDimensionDMStacks fg.left (r + s) := by
    simpa only [Nat.add_comm] using hfg_dim
  have hcell' : @Iso ((bundleTotalSpace hF.1 L.bundle).X.toSchPseudofunctor ⟶
      F.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      fg.left (bundleProj hF.1 L.bundle).left := cell
  have hfg_pull : rationalChowFlatPullback L.bundleFinite hF fg hfg_flat (r + s) hfg_dim' d ξ =
      rationalChowFlatPullback L.bundleFinite hF (bundleProj hF.1 L.bundle)
        L.bundleFlat (r + s) L.bundleDim d ξ :=
    LinearMap.congr_fun (dmFlatPullbackIsoInvariance L.bundleFinite hF fg (bundleProj hF.1 L.bundle)
      hcell' hfg_flat L.bundleFlat (r + s) hfg_dim' L.bundleDim d) ξ
  have hdimTrans : rationalChowReindex (X := (bundleTotalSpace hF.1 L.bundle).X)
      (show d + ((s + r : ℕ) : ℤ) = d + ((r + s : ℕ) : ℤ) by omega)
      (rationalChowFlatPullback L.bundleFinite hF fg hfg_flat (s + r) hfg_dim d ξ) =
      rationalChowFlatPullback L.bundleFinite hF fg hfg_flat (r + s) hfg_dim' d ξ :=
    rationalChowFlatPullback_dimension_transport L.bundleFinite hF fg hfg_flat
      (m := s + r) (n := r + s) (by omega) hfg_dim hfg_dim' d ξ
  have hre : ∀ {X : StackInGroupoids.{u}} {a b : ℤ} (e₁ e₂ : a = b)
      (z : rationalChowGroup X a), rationalChowReindex e₁ z = rationalChowReindex e₂ z := by
    intro X a b e₁ e₂ z
    cases e₁
    cases e₂
    rfl
  change rationalChowZeroSectionGysin F hF (r + s) E L.bundle L.bundleFinite L.bundleFlat
      L.bundleDim d
      (rationalChowReindex (X := (bundleTotalSpace hF.1 L.bundle).X)
        (show (d + (s : ℤ)) + (r : ℤ) = d + ((r + s : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback L.bundleFinite G.bundleFinite pr hpr r hprd (d + (s : ℤ)) ζ)) = ξ
  rw [hζ]
  rw [← hcomp ξ]
  rw [rationalChowReindex_trans]
  rw [hre (show d + ((s + r : ℕ) : ℤ) = d + ((r + s : ℕ) : ℤ) by omega)
    (show d + ((s + r : ℕ) : ℤ) = d + ((r + s : ℕ) : ℤ) by omega)]
  rw [hdimTrans]
  rw [hfg_pull]
  simp only [bundleProj]
  exact rationalChowZeroSectionGysin_rationalChowFlatPullback F hF (r + s) E L.bundle
    L.bundleFinite L.bundleFlat L.bundleDim d ξ

/-- **Specialization commutes with flat pullback across the tower.** The map `n` of deformation
spaces over a flat map `π` of relative dimension `r` induces a flat map `n₀` of zero fibres; flat
pullback along `n₀` sends specialization to specialization of flat pullback. -/
theorem specialization_flatPullback_of_openProduct
    {K : Type u} [Field K]
    {F M V : StackOver (Spec (CommRingCat.of K))}
    (hF : IsSeparatedDMFiniteType F)
    (hM : IsSeparatedDMFiniteType M)
    (hV : IsSeparatedDMFiniteType V)
    {w : StackOver.Hom F M} {z : StackOver.Hom F V}
    {s t r : ℕ} {N E : StackFiniteLocallyFreeModule F.X}
    (G : NormalConeEmbeddingInBundle w hF s N)
    (L : NormalConeEmbeddingInBundle z hF t E)
    (π : StackOver.Hom V M) (hπ : IsFlatMorphismDMStacks π.left)
    (hπd : IsPureRelativeDimensionDMStacks π.left r)
    (n : StackOver.Hom L.deformation.total G.deformation.total)
    (hpar : n.left.vcomp G.deformation.parameter = L.deformation.parameter)
    (hproj : Nonempty (@Iso
      (L.deformation.total.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (n.left.vcomp G.deformation.projection.left)
      (L.deformation.projection.left.vcomp π.left)))
    (hnflat : IsFlatMorphismDMStacks n.left)
    (hndim : IsPureRelativeDimensionDMStacks n.left r)
    (n₀ : StackOver.Hom (L.deformation.zero.toStackOver L.deformation.total)
      (G.deformation.zero.toStackOver G.deformation.total))
    (hn₀sq : IsTwoCartesian n₀.left
      (L.deformation.zero.inclusionOver L.deformation.total).left
      (G.deformation.zero.inclusionOver G.deformation.total).left n.left)
    (d : ℤ) (x : rationalChowGroup M.X d) :
    rationalChowFlatPullback L.coneFinite G.coneFinite n₀
        (isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hn₀sq) hnflat hndim).1
        r (isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hn₀sq) hnflat hndim).2 d
        (stackDeformationSpecialization G.deformation hM G.deformationFinite
          G.parameterFlat G.openFlat G.openDim d x) =
      stackDeformationSpecialization L.deformation hV L.deformationFinite
        L.parameterFlat L.openFlat L.openDim (d + (r : ℤ))
        (rationalChowFlatPullback hV hM π hπ r hπd d x) := by
  classical
  obtain ⟨o, ho⟩ := exists_openComplement_map_deformation G.deformation L.deformation n hpar
  have hopen : IsTwoCartesian o.left L.deformation.openProjection.left
      G.deformation.openProjection.left π.left :=
    isTwoCartesian_openProjection G.deformation L.deformation G.openProduct L.openProduct
      hpar hproj (IsTwoCartesian.twoCell ho)
  have hn₀ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hn₀sq) hnflat hndim
  exact stackDeformationSpecialization_flatPullback (p := π) (D := G.deformation)
    (D₁ := L.deformation) hM hV G.deformationFinite L.deformationFinite
    G.parameterFlat L.parameterFlat G.openFlat G.openDim L.openFlat L.openDim
    hπ r hπd n hpar n₀ hn₀sq G.coneFinite L.coneFinite
    hn₀.1 hn₀.2 o ho hopen hnflat hndim d x

/-- **Specialization commutes with proper pushforward across the tower.** For a map `m` of
deformation spaces over a proper map `j` and a Cartesian map `m₀` of zero fibres, specialization
of a proper pushforward is the proper pushforward of specialization. -/
theorem specialization_push_of_openProduct
    {K : Type u} [Field K]
    {F V C Z : StackOver (Spec (CommRingCat.of K))}
    (hF : IsSeparatedDMFiniteType F)
    (hV : IsSeparatedDMFiniteType V)
    (hC : IsSeparatedDMFiniteType C)
    {z : StackOver.Hom F V}
    {t : ℕ} {E : StackFiniteLocallyFreeModule F.X}
    (L : NormalConeEmbeddingInBundle z hF t E)
    (u : StackOver.Hom Z C) (D : StackDeformationSpace u)
    (hD : IsSeparatedDMFiniteType D.total)
    (htD : IsFlatMorphismDMStacks D.parameter)
    (hopD : IsFlatMorphismDMStacks D.openProjection.left)
    (hopdimD : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (hCD : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (j : StackOver.Hom C V) (hj : IsProperMorphismDMStacks hC hV j)
    (m : StackOver.Hom D.total L.deformation.total)
    (hm : IsProperMorphismDMStacks hD L.deformationFinite m)
    (hpar : m.left.vcomp L.deformation.parameter = D.parameter)
    (hproj : Nonempty (@Iso
      (D.total.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (m.left.vcomp L.deformation.projection.left)
      (D.projection.left.vcomp j.left)))
    (m₀ : StackOver.Hom (D.zero.toStackOver D.total)
      (L.deformation.zero.toStackOver L.deformation.total))
    (hm₀ : IsProperMorphismDMStacks hCD L.coneFinite m₀)
    (hm₀sq : IsTwoCartesian m₀.left
      (D.zero.inclusionOver D.total).left
      (L.deformation.zero.inclusionOver L.deformation.total).left m.left)
    (k : ℤ) (x : rationalChowGroup C.X k) :
    stackDeformationSpecialization L.deformation hV L.deformationFinite
        L.parameterFlat L.openFlat L.openDim k
        (chowProperPushforward K k hC hV j hj x) =
      chowProperPushforward K k hCD L.coneFinite m₀ hm₀
        (stackDeformationSpecialization D hC hD htD hopD hopdimD k x) := by
  classical
  have hopenD := exists_isTwoCartesian_openPart u hC D
  obtain ⟨o, ho⟩ := exists_openComplement_map_deformation L.deformation D m hpar
  have hopen : IsTwoCartesian o.left D.openProjection.left
      L.deformation.openProjection.left j.left :=
    isTwoCartesian_openProjection L.deformation D L.openProduct hopenD hpar hproj
      (IsTwoCartesian.twoCell ho)
  exact stackDeformationSpecialization_properPushforward (D := L.deformation)
    (D₁ := D) hV hC L.deformationFinite hD L.parameterFlat htD
    L.openFlat L.openDim hopD hopdimD L.coneFinite hCD
    j hj m hm hpar m₀ hm₀ hm₀sq o ho hopen k x

/-- **The tower commutation for the zero-section Gysin class.** The marked cone class pushed to
the sum bundle is obtained by the zero-section Gysin of its deformation pushforward. -/
theorem zeroSectionGysin_push_eq_virtualPullback
    {K : Type u} [Field K]
    {F M V C Z : StackOver (Spec (CommRingCat.of K))}
    (hF : IsSeparatedDMFiniteType F)
    (hM : IsSeparatedDMFiniteType M)
    (hV : IsSeparatedDMFiniteType V)
    (hC : IsSeparatedDMFiniteType C)
    {w : StackOver.Hom F M} {z : StackOver.Hom F V}
    {s r t : ℕ} {N E : StackFiniteLocallyFreeModule F.X}
    (G : NormalConeEmbeddingInBundle w hF s N)
    (L : NormalConeEmbeddingInBundle z hF t E)
    (π : StackOver.Hom V M) (hπ : IsFlatMorphismDMStacks π.left)
    (hπd : IsPureRelativeDimensionDMStacks π.left r)
    (u : StackOver.Hom Z C) (D : StackDeformationSpace u)
    (hD : IsSeparatedDMFiniteType D.total)
    (htD : IsFlatMorphismDMStacks D.parameter)
    (hopD : IsFlatMorphismDMStacks D.openProjection.left)
    (hopdimD : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (hCD : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (j : StackOver.Hom C V) (hj : IsProperMorphismDMStacks hC hV j)
    (m : StackOver.Hom D.total L.deformation.total)
    (hm : IsProperMorphismDMStacks hD L.deformationFinite m)
    (hpar : m.left.vcomp L.deformation.parameter = D.parameter)
    (hprojm : Nonempty (@Iso
      (D.total.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (m.left.vcomp L.deformation.projection.left)
      (D.projection.left.vcomp j.left)))
    (m₀ : StackOver.Hom (D.zero.toStackOver D.total)
      (L.deformation.zero.toStackOver L.deformation.total))
    (hm₀ : IsProperMorphismDMStacks hCD L.coneFinite m₀)
    (hm₀sq : IsTwoCartesian m₀.left
      (D.zero.inclusionOver D.total).left
      (L.deformation.zero.inclusionOver L.deformation.total).left m.left)
    (n : StackOver.Hom L.deformation.total G.deformation.total)
    (hparn : n.left.vcomp G.deformation.parameter = L.deformation.parameter)
    (hprojn : Nonempty (@Iso
      (L.deformation.total.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (n.left.vcomp G.deformation.projection.left)
      (L.deformation.projection.left.vcomp π.left)))
    (hnflat : IsFlatMorphismDMStacks n.left)
    (hndim : IsPureRelativeDimensionDMStacks n.left r)
    (n₀ : StackOver.Hom (L.deformation.zero.toStackOver L.deformation.total)
      (G.deformation.zero.toStackOver G.deformation.total))
    (hn₀sq : IsTwoCartesian n₀.left
      (L.deformation.zero.inclusionOver L.deformation.total).left
      (G.deformation.zero.inclusionOver G.deformation.total).left n.left)
    (pr : StackOver.Hom (bundleTotalSpace hF.1 L.bundle)
      (bundleTotalSpace hF.1 G.bundle))
    (hpr : IsFlatMorphismDMStacks pr.left)
    (hprd : IsPureRelativeDimensionDMStacks pr.left r)
    (ht : t = r + s)
    (hprojpr : Nonempty (@Iso
      ((bundleTotalSpace hF.1 L.bundle).X.toSchPseudofunctor ⟶ F.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (pr.left.vcomp (bundleProj hF.1 G.bundle).left)
      (bundleProj hF.1 L.bundle).left))
    (hsqembed : IsTwoCartesian n₀.left L.embed.left G.embed.left pr.left)
    (a : ℤ) (β : rationalChowGroup M.X a)
    (c : rationalChowGroup C.X (a + (r : ℤ)))
    (hc : chowProperPushforward K (a + (r : ℤ)) hC hV j hj c =
      rationalChowFlatPullback hV hM π hπ r hπd a β) :
    rationalChowZeroSectionGysin F hF t E L.bundle L.bundleFinite L.bundleFlat L.bundleDim
        (a - (s : ℤ))
        (rationalChowReindex (X := (bundleTotalSpace hF.1 L.bundle).X)
          (show (a + (r : ℤ)) = (a - (s : ℤ)) + (t : ℤ) by omega)
          (chowProperPushforward K (a + (r : ℤ)) L.coneFinite L.bundleFinite
            L.embed L.embedProper
            (chowProperPushforward K (a + (r : ℤ)) hCD L.coneFinite m₀ hm₀
              (stackDeformationSpecialization D hC hD htD hopD hopdimD
                (a + (r : ℤ)) c)))) =
    normalConeBundleVirtualPullback G hM a β := by
  classical
  let σM := stackDeformationSpecialization G.deformation hM G.deformationFinite
    G.parameterFlat G.openFlat G.openDim a β
  let σD := stackDeformationSpecialization D hC hD htD hopD hopdimD (a + (r : ℤ)) c
  let ζ0 := chowProperPushforward K a G.coneFinite G.bundleFinite G.embed G.embedProper σM
  have h2c := specialization_push_of_openProduct hF hV hC L u D hD htD hopD hopdimD
    hCD j hj m hm hpar hprojm m₀ hm₀ hm₀sq (a + (r : ℤ)) c
  have h2c' : stackDeformationSpecialization L.deformation hV L.deformationFinite
      L.parameterFlat L.openFlat L.openDim (a + (r : ℤ))
      (rationalChowFlatPullback hV hM π hπ r hπd a β) =
      chowProperPushforward K (a + (r : ℤ)) hCD L.coneFinite m₀ hm₀ σD := by
    rw [← hc]
    exact h2c
  have hn₀ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hn₀sq) hnflat hndim
  have h2b := specialization_flatPullback_of_openProduct hF hM hV G L π hπ hπd
    n hparn hprojn hnflat hndim n₀ hn₀sq a β
  have hm₀σ : chowProperPushforward K (a + (r : ℤ)) hCD L.coneFinite m₀ hm₀ σD =
      rationalChowFlatPullback L.coneFinite G.coneFinite n₀ hn₀.1 r hn₀.2 a σM := by
    rw [← h2c']
    exact h2b.symm
  have hbc := chowProperPushforward_flatPullback_of_isTwoCartesian (K := K)
    (X := (G.deformation.zero.toStackOver G.deformation.total))
    (Y := bundleTotalSpace hF.1 G.bundle)
    (Y' := bundleTotalSpace hF.1 L.bundle)
    (X' := (L.deformation.zero.toStackOver L.deformation.total))
    G.coneFinite G.bundleFinite L.bundleFinite L.coneFinite
    G.embed G.embedProper pr hpr r hprd n₀ hn₀.1 hn₀.2
    L.embed L.embedProper hsqembed a
  have hbcσ := LinearMap.congr_fun hbc σM
  simp only [LinearMap.comp_apply] at hbcσ
  have hre : ∀ {X : StackInGroupoids.{u}} {m n : ℤ} (e₁ e₂ : m = n)
      (z : rationalChowGroup X m), rationalChowReindex e₁ z = rationalChowReindex e₂ z := by
    intro X m n e₁ e₂ z
    cases e₁
    cases e₂
    rfl
  have hsub : a = (a - (s : ℤ)) + (s : ℤ) :=
    (Int.sub_add_cancel a (s : ℤ)).symm
  let ζ := rationalChowReindex (X := (bundleTotalSpace hF.1 G.bundle).X) hsub ζ0
  have h2a := zeroSectionGysin_flatPullback_of_projection hF G L pr hpr hprd ht hprojpr
    (a - (s : ℤ)) ζ
  have hdimpr : rationalChowFlatPullback L.bundleFinite G.bundleFinite pr hpr r hprd
      ((a - (s : ℤ)) + (s : ℤ)) ζ =
      rationalChowReindex (X := (bundleTotalSpace hF.1 L.bundle).X)
        (show a + (r : ℤ) = ((a - (s : ℤ)) + (s : ℤ)) + (r : ℤ) by omega)
        (rationalChowFlatPullback L.bundleFinite G.bundleFinite pr hpr r hprd a ζ0) :=
    rationalChowFlatPullback_degree_transport L.bundleFinite G.bundleFinite pr hpr r hprd
      (m := a) (k := (a - (s : ℤ)) + (s : ℤ)) hsub (by omega) ζ0
  have hgoal_reindex :
      rationalChowReindex (X := (bundleTotalSpace hF.1 L.bundle).X)
        (show (a + (r : ℤ)) = (a - (s : ℤ)) + (t : ℤ) by omega)
        (rationalChowFlatPullback L.bundleFinite G.bundleFinite pr hpr r hprd a ζ0) =
      rationalChowReindex (X := (bundleTotalSpace hF.1 L.bundle).X)
        (show ((a - (s : ℤ)) + (s : ℤ)) + (r : ℤ) = (a - (s : ℤ)) + (t : ℤ) by omega)
        (rationalChowFlatPullback L.bundleFinite G.bundleFinite pr hpr r hprd
          ((a - (s : ℤ)) + (s : ℤ)) ζ) := by
    rw [hdimpr, rationalChowReindex_trans]
  rw [hm₀σ, ← hbcσ]
  change rationalChowZeroSectionGysin F hF t E L.bundle L.bundleFinite L.bundleFlat
      L.bundleDim (a - (s : ℤ))
      (rationalChowReindex (X := (bundleTotalSpace hF.1 L.bundle).X)
        (show (a + (r : ℤ)) = (a - (s : ℤ)) + (t : ℤ) by omega)
        (rationalChowFlatPullback L.bundleFinite G.bundleFinite pr hpr r hprd a ζ0)) =
    normalConeBundleVirtualPullback G hM a β
  rw [hgoal_reindex]
  rw [h2a]
  have hchosen : (stackDeformationSpecialization_existsUnique G.deformation hM
      G.deformationFinite G.parameterFlat G.openFlat G.openDim a).exists.choose β =
      stackDeformationSpecialization G.deformation hM G.deformationFinite
        G.parameterFlat G.openFlat G.openDim a β :=
    LinearMap.congr_fun
      (stackDeformationSpecialization_eq_choose G.deformation hM G.deformationFinite
        G.parameterFlat G.openFlat G.openDim a).symm β
  have hEmb : chowProperPushforward K a G.coneFinite G.bundleFinite G.embed G.embedProper
      ((stackDeformationSpecialization_existsUnique G.deformation hM G.deformationFinite
        G.parameterFlat G.openFlat G.openDim a).exists.choose β) = ζ0 :=
    congrArg (fun z : rationalChowGroup G.deformation.zero.toStack a =>
      chowProperPushforward K a G.coneFinite G.bundleFinite G.embed G.embedProper z) hchosen
  have hnc := normalConeBundleVirtualPullback_eq_of_embed_spec G hM a β ζ0 hEmb
  rw [hnc]
  rfl

/-- **The marked cone class is the flat pullback of the Behrend–Fantechi virtual class.**
Along the total space of the presenting bundle of a cone witness, flat pullback of the virtual
class is the fundamental class of the marked cone in degree `v + r₁`. -/
theorem markedCone_eq_flatPullback
    {K : Type} [Field K]
    {M B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hM : IsSeparatedDMFiniteType M) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom M B) (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀) :
    let V := bundleTotalSpace hM.1 H.V₁
    let π := bundleProj hM.1 H.V₁
    let cone : ClosedSubstack V.X :=
      cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
        H.bundleEq)
        (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left)
    let v := b + (r₀ : ℤ) - (r₁ : ℤ)
    rationalChowFlatPullback H.bundle_geometry.1 hM π
        H.bundle_geometry.2.1 r₁ H.bundle_geometry.2.2.1 v
        (behrendFantechiVirtualClass hM hB p E H) =
      closedSubstackFundamentalChowClass V H.bundle_geometry.1 cone (v + (r₁ : ℤ)) := by
  classical
  intro V π cone v
  rw [behrendFantechiVirtualClass_eq]
  dsimp only
  change rationalChowFlatPullback H.bundle_geometry.1 hM π
      H.bundle_geometry.2.1 r₁ H.bundle_geometry.2.2.1 v
      (rationalChowZeroSectionGysin M hM r₁ H.M₁ H.V₁
        H.bundle_geometry.1 H.bundle_geometry.2.1 H.bundle_geometry.2.2.1 v
        (closedSubstackFundamentalChowClass V H.bundle_geometry.1 cone (v + (r₁ : ℤ)))) =
    closedSubstackFundamentalChowClass V H.bundle_geometry.1 cone (v + (r₁ : ℤ))
  exact rationalChowFlatPullback_rationalChowZeroSectionGysin M hM r₁ H.M₁ H.V₁
    H.bundle_geometry.1 H.bundle_geometry.2.1 H.bundle_geometry.2.2.1 v
    (closedSubstackFundamentalChowClass V H.bundle_geometry.1 cone (v + (r₁ : ℤ)))

end HodgeAtoms
