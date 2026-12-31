module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.normalization_chart
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_atlas.dense_open
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Coproduct
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_points_dense_range
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Normalization cover (Stacks Tags 0BXR, 0BFP): an integral scheme over a field that is
separated, quasi-compact and locally of finite type has a proper birational morphism from a
normal integral scheme with the same finiteness properties. Pure scheme normalization; no
algebraic space is involved. -/
@[blueprint "generically_finite_image.chow_scheme_cover_single.birational_cover.normalization_cover"]
theorem chowSchemeCover_single_birationalCoverNormalizationCover {K : Type u} [Field K]
    (X : Scheme.{u}) (hX_over : X.Over (Spec (.of K))) [IsIntegral X]
    (hsep : IsSeparated (X ↘ Spec (.of K)))
    (hlft : LocallyOfFiniteType (X ↘ Spec (.of K)))
    (hqc : QuasiCompact (X ↘ Spec (.of K))) :
    ∃ (S : Scheme.{u})
      (hS_over : S.Over (Spec (.of K))),
      letI := hS_over
      IsIntegral S ∧
      IsNormalScheme S ∧
      IsSeparated (S ↘ Spec (.of K)) ∧
      LocallyOfFiniteType (S ↘ Spec (.of K)) ∧
      QuasiCompact (S ↘ Spec (.of K)) ∧
      let SAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))
      let XAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (X ↘ Spec (.of K)))
      let SStack := StackOver.ofAlgSpace SAlg
      let XStack := StackOver.ofAlgSpace XAlg
      ∃ (nu_alg : SAlg ⟶ XAlg)
        (nuStack : StackOver.Hom SStack XStack),
        nuStack.left = HodgeAtoms.Stack.ofPresheafHom nu_alg.left.hom ∧
        (∀ (hS_good : IsDeligneMumford SStack.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack SStack ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack SStack)
          (hX_good : IsDeligneMumford XStack.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack XStack ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack XStack),
          IsProperMorphismDMStacks hS_good hX_good nuStack) ∧
        (∃ (U : Scheme.{u}) (i : U ⟶ S) (j : yoneda.obj U ⟶ XAlg.left.obj),
          Nonempty U ∧ IsOpenImmersion i ∧ DenseRange i ∧
          (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
          yoneda.map i ≫ nu_alg.left.hom = j) := by
  classical
  -- Step 1: scheme-level normalization data (integral normal N, finite ν, birational open).
  have hscheme : ∃ (N : Scheme.{u}) (hN : N.Over (Spec (.of K))), letI := hN
      IsIntegral N ∧ IsNormalScheme N ∧ IsSeparated (N ↘ Spec (.of K)) ∧
        LocallyOfFiniteType (N ↘ Spec (.of K)) ∧ QuasiCompact (N ↘ Spec (.of K)) ∧
        ∃ (ν : N ⟶ X), (N ↘ Spec (.of K)) = ν ≫ (X ↘ Spec (.of K)) ∧ IsFinite ν ∧
          ∃ (U : Scheme.{u}) (i : U ⟶ N) (v : U ⟶ X),
            Nonempty U ∧ IsOpenImmersion i ∧ DenseRange i ∧ IsOpenImmersion v ∧ DenseRange v ∧
              i ≫ ν = v := by
    -- The normalization of `X` relative to its generic-point scheme.
    haveI hred : IsReduced X := inferInstance
    haveI hNoeth : IsNoetherian X := by
      have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
      have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
      exact {}
    -- The coproduct of the generic residue fields; its normalization is finite and normal.
    let g : (∐ fun Z : irreducibleComponents X =>
        Spec (X.residueField Z.property.1.genericPoint)) ⟶ X :=
      Limits.Sigma.desc fun Z => X.fromSpecResidueField Z.property.1.genericPoint
    haveI hgqc : QuasiCompact g :=
      generic_residue_field_coproduct_quasi_compact K X (X ↘ Spec (.of K))
    haveI hgqs : QuasiSeparated g :=
      generic_residue_field_coproduct_quasi_separated K X (X ↘ Spec (.of K))
    have hgnorm : IsNormalScheme g.normalization :=
      HodgeAtoms.generic_coproduct_normalization_isNormal X
    have hgfin : IsFinite g.fromNormalization :=
      normalization_finite_at_generic_residue_field_coproduct K X (X ↘ Spec (.of K))
    -- Transport to the single generic-point scheme (`X` is integral, so it has one component).
    let e : (∐ fun Z : irreducibleComponents X =>
        Spec (X.residueField Z.property.1.genericPoint)) ≅ X.genericPointScheme :=
      Limits.Sigma.reindex (genericPoints.equiv (α := X)).symm
        (fun x : genericPoints X => Spec (X.residueField x))
    have he : e.hom ≫ X.fromGenericPointScheme = g := by
      apply Limits.Sigma.hom_ext
      intro Z
      refine (Limits.Sigma.ι_reindex_hom_assoc (genericPoints.equiv (α := X)).symm
        (fun x : genericPoints X => Spec (X.residueField x)) Z X.fromGenericPointScheme).trans ?_
      rw [Scheme.ι_fromGenericPointScheme, Limits.Sigma.ι_comp_desc]
      rfl
    have he' : e.inv ≫ g = X.fromGenericPointScheme := by
      rw [Iso.inv_comp_eq, he]
    haveI hgpqc : QuasiCompact X.fromGenericPointScheme := by rw [← he']; infer_instance
    haveI hgpqs : QuasiSeparated X.fromGenericPointScheme := by rw [← he']; infer_instance
    set ν : X.fromGenericPointScheme.normalization ⟶ X :=
      X.fromGenericPointScheme.fromNormalization with hνdef
    let eNormHom : g.normalization ⟶ X.fromGenericPointScheme.normalization :=
      g.normalizationDesc (e.hom ≫ X.fromGenericPointScheme.toNormalization)
        X.fromGenericPointScheme.fromNormalization (by simp [he])
    let eNormInv : X.fromGenericPointScheme.normalization ⟶ g.normalization :=
      X.fromGenericPointScheme.normalizationDesc (e.inv ≫ g.toNormalization)
        g.fromNormalization (by simp [he'])
    have heNormHom : eNormHom ≫ X.fromGenericPointScheme.fromNormalization = g.fromNormalization :=
      g.normalizationDesc_comp _ _ _
    have heNormInv : eNormInv ≫ g.fromNormalization = X.fromGenericPointScheme.fromNormalization :=
      X.fromGenericPointScheme.normalizationDesc_comp _ _ _
    have heNorm_hom_inv : eNormHom ≫ eNormInv = 𝟙 g.normalization := by
      apply Scheme.Hom.normalization.hom_ext (f := g) (g := g.fromNormalization)
      · simp [eNormHom, eNormInv]
      · rw [Category.assoc, heNormInv, heNormHom]
      · simp
    have heNorm_inv_hom : eNormInv ≫ eNormHom = 𝟙 X.fromGenericPointScheme.normalization := by
      apply Scheme.Hom.normalization.hom_ext (f := X.fromGenericPointScheme)
        (g := X.fromGenericPointScheme.fromNormalization)
      · simp [eNormHom, eNormInv]
      · rw [Category.assoc, heNormHom, heNormInv]
      · simp
    have hνfin : IsFinite ν := by
      have h0 : IsFinite (eNormInv ≫ g.fromNormalization) := by
        have : IsIso eNormInv := ⟨eNormHom, heNorm_inv_hom, heNorm_hom_inv⟩
        have : IsFinite g.fromNormalization := hgfin
        infer_instance
      rwa [heNormInv] at h0
    let eNorm : g.normalization ≅ X.fromGenericPointScheme.normalization :=
      ⟨eNormHom, eNormInv, heNorm_hom_inv, heNorm_inv_hom⟩
    -- Integrality and normality of the normalization of the integral scheme `X`.
    haveI hgpint : IsIntegral X.genericPointScheme :=
      IsIntegral.of_isIso (Limits.Sigma.ι (fun x : genericPoints X ↦ Spec (X.residueField x))
        ⟨genericPoint X, by
          rw [genericPoints_eq_singleton]
          exact Set.mem_singleton _⟩)
    haveI hνint : IsIntegral X.fromGenericPointScheme.normalization := inferInstance
    haveI hνnorm : IsNormalScheme X.fromGenericPointScheme.normalization := by
      haveI : IsIso eNorm.inv := ⟨eNorm.hom, heNorm_inv_hom, heNorm_hom_inv⟩
      exact IsNormalScheme.of_isOpenImmersion eNorm.inv
    -- The normalization is an isomorphism over a dense open (Stacks 0BFP).
    obtain ⟨X₀, ι, hιOpen, hιDense, hqIso⟩ := genericNormalization_denseOpenIso X
    haveI hιOpen := hιOpen
    haveI hXne : Nonempty X := inferInstance
    have hX₀ne : Nonempty X₀ := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have hempty : Set.range ι = (∅ : Set X) := Set.range_eq_empty_iff.mpr hne
      have hc : closure (Set.range ι) = Set.univ := dense_iff_closure_eq.mp hιDense
      rw [hempty, closure_empty] at hc
      have hmem : (Classical.choice hXne) ∈ (∅ : Set X) := by
        rw [hc]
        exact Set.mem_univ _
      exact Set.notMem_empty _ hmem
    let w : Limits.pullback (C := Scheme.{u}) ι ν :=
      (asIso (Limits.pullback.fst (f := ι) (g := ν))).inv (Classical.choice hX₀ne)
    refine ⟨X.fromGenericPointScheme.normalization,
      CategoryTheory.OverClass.ofHom (ν ≫ (X ↘ Spec (.of K))), hνint, hνnorm, ?_, ?_, ?_, ν,
      ?_, hνfin, Limits.pullback ι ν, Limits.pullback.snd ι ν, Limits.pullback.fst ι ν ≫ ι,
      ⟨⟨w⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
    · show IsSeparated (ν ≫ (X ↘ Spec (.of K)))
      infer_instance
    · show LocallyOfFiniteType (ν ≫ (X ↘ Spec (.of K)))
      infer_instance
    · show QuasiCompact (ν ≫ (X ↘ Spec (.of K)))
      infer_instance
    · rfl
    · exact inferInstanceAs (IsOpenImmersion (Limits.pullback.snd ι ν))
    · rw [DenseRange]
      exact IsOpen.dense (IsOpenImmersion.isOpen_range _) ⟨Limits.pullback.snd ι ν w,
        ⟨_, rfl⟩⟩
    · exact inferInstanceAs (IsOpenImmersion (Limits.pullback.fst ι ν ≫ ι))
    · have hsurj : Function.Surjective ⇑(Limits.pullback.fst (f := ι) (g := ν)) :=
        ((AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective _).mp hqIso).2.surj
      have hran : Set.range (Limits.pullback.fst ι ν ≫ ι) = Set.range ι := by
        apply Set.Subset.antisymm
        · rintro y ⟨x, rfl⟩
          exact ⟨Limits.pullback.fst ι ν x, by rw [Scheme.Hom.comp_apply]⟩
        · rintro y ⟨x, rfl⟩
          obtain ⟨z, hz⟩ := hsurj x
          exact ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩
      rw [DenseRange, hran]
      exact hιDense
    · exact (Limits.pullback.condition).symm
  obtain ⟨N, hN, hintN, hnormN, hsepN, hlftN, hqcN, ν, hνover, hνfin, W, i, v, hWne, hio, hid,
    hvo, hvd, hfac⟩ := hscheme
  refine ⟨N, hN, hintN, hnormN, hsepN, hlftN, hqcN, ?_⟩
  · -- Step 2 & 3: the stack-level morphism, properness and birationality.
    have mapComp {A B C : SchemePresheaf.{u}} (f : A ⟶ B) (g : B ⟶ C) :
        HodgeAtoms.Stack.ofPresheafHom (f ≫ g) =
          HodgeAtoms.Stack.ofPresheafHom f ≫ HodgeAtoms.Stack.ofPresheafHom g := by
      apply strongTrans_eq_of_pt
      intro U x
      rfl
    -- The algebraic-space morphism over Spec K induced by ν.
    have htri : AlgSpace.ofScheme.map ν ≫ AlgSpace.ofScheme.map (X ↘ Spec (.of K)) =
        AlgSpace.ofScheme.map (N ↘ Spec (.of K)) := by
      rw [← AlgSpace.ofScheme.map_comp, hνover]
    have h1 : (AlgSpace.ofScheme.map ν).hom ≫
        (AlgSpace.ofScheme.map (X ↘ Spec (.of K))).hom =
        (AlgSpace.ofScheme.map (N ↘ Spec (.of K))).hom :=
      (Functor.map_comp yoneda ν (X ↘ Spec (.of K))).symm.trans
        (congrArg yoneda.map hνover).symm
    -- The triangle condition for the induced morphism of stacks over Spec K.
    have htri2 : (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map ν).hom) ≫
        (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map (X ↘ Spec (.of K))))).toBase =
        (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map (N ↘ Spec (.of K))))).toBase := by
      have hB : (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map (X ↘ Spec (.of K))))).toBase =
        HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (X ↘ Spec (.of K))).hom := rfl
      have hC : (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map (N ↘ Spec (.of K))))).toBase =
        HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (N ↘ Spec (.of K))).hom := rfl
      rw [hB, hC]
      exact (mapComp _ _).symm.trans (congrArg _ h1)
    let nuStack : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (N ↘ Spec (.of K)))))
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (X ↘ Spec (.of K))))) :=
      Over.homMk (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map ν).hom) htri2
    refine ⟨Over.homMk (AlgSpace.ofScheme.map ν) htri, nuStack, rfl, ?_, ?_⟩
    · -- Properness: the base changes of ν are finite, so the four criteria hold.
      intro hS_good hX_good
      have hrep : ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace
            (Over.mk (AlgSpace.ofScheme.map (X ↘ Spec (.of K))))).X.toSchPseudofunctor),
          ∃ R : SpaceRep nuStack.left t,
            ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ R.space),
              IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
        intro T t
        have hφ : homOfStrongTrans nuStack.left = yoneda.map ν := rfl
        let q' : T ⟶ X := yoneda.preimage (homOfStrongTrans t)
        have hψ : homOfStrongTrans t = yoneda.map q' := (Functor.map_preimage yoneda _).symm
        obtain ⟨R, hRe, hto⟩ := exists_spaceRep_toBase_eq (X := AlgSpace.ofScheme.obj N)
          (Y := AlgSpace.ofScheme.obj X) (m := nuStack.left) (t := t)
          (P := yoneda.obj (Limits.pullback ν q'))
          (p₁ := yoneda.map (Limits.pullback.fst ν q'))
          (p₂ := yoneda.map (Limits.pullback.snd ν q'))
          (IsAlgebraicSpace.yoneda_obj _)
          (by
            rw [hφ, hψ]
            exact (IsPullback.of_hasPullback ν q').map yoneda)
        refine ⟨R, Limits.pullback ν q',
          { hom := eqToHom hRe.symm, inv := eqToHom hRe
            hom_inv_id := by simp, inv_hom_id := by simp }, ?_⟩
        show IsFinite (yoneda.preimage
          ((eqToHom hRe.symm : yoneda.obj (Limits.pullback ν q') ⟶ R.space) ≫ R.toBase))
        have hcomp : (eqToHom hRe.symm : yoneda.obj (Limits.pullback ν q') ⟶ R.space) ≫
            R.toBase = yoneda.map (Limits.pullback.snd ν q') := by
          rw [hto]
          simp
        rw [hcomp, yoneda.preimage_map]
        infer_instance
      have hrep' : IsRepresentableWith
          (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
            ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
          nuStack.left := by
        refine ⟨fun T => isGroupoid _ T, fun T => isGroupoid _ T, ?_⟩
        intro T t
        exact hrep T t
      exact ⟨isProperMorphismDMStacks_of_representable_finite_qc hS_good hX_good _ hrep',
        isProperMorphismDMStacks_of_representable_finite_lft hS_good hX_good _ hrep',
        isProperMorphismDMStacks_of_representable_finite_separated hS_good hX_good _ hrep',
        isProperMorphismDMStacks_of_representable_finite_closed hS_good hX_good _ hrep'⟩
    · -- Birationality: transport the scheme-level data to the presheaf level.
      refine ⟨W, i, yoneda.map v, hWne, hio, hid, MorphismProperty.relative_map hvo,
        (schemePointsDenseRange_iff v).2 hvd, ?_⟩
      show yoneda.map i ≫ (AlgSpace.ofScheme.map ν).hom = yoneda.map v
      rw [AlgSpace.ofScheme_map_hom, ← hfac]
      exact (Functor.map_comp yoneda i ν).symm

end HodgeAtoms.Stack
