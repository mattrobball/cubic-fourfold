module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fixed_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_dimension
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.ordinary_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.derivation_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.principal_cut
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.smooth_range
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.smooth_zero
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.principal_ideal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_sliceAmbient
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (c : RelativeConeEmbeddingChart p.left) [AlgebraicGeometry.IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    [AlgebraicGeometry.IsIntegral c.P] (x : c.U)
    (A : SmoothAtlas B.X.toSchPseudofunctor) (M : c.U.Modules) [M.IsQuasicoherent]
    (δ : c.i.conormal.obj ⟶ M) (hδ : IsChartCotangentDifferential hB.1 A c M δ)
    (L : Type) [Field L] (u : Spec (.of L) ⟶ c.U) (hu : u (IsLocalRing.closedPoint L) = x)
    (φ : Γ(M, ⊤) →ₛₗ[u.appTop.hom] Γ(Spec (.of L), ⊤))
    (F : c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩)
    (hF : φ (Scheme.Modules.Hom.app δ ⊤
        (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
          (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk F.val
            ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge
              F.property))))) ≠ 0) :
    ∃ (a : RelativeConeEmbeddingChart p.left) (y : a.U),
      StackPoints.ofScheme a.toSource y = StackPoints.ofScheme c.toSource x ∧
      ∃ j : a.P ⟶ c.P, Topology.IsInducing j ∧ ¬ DenseRange j := by
  obtain ⟨R,hR,h⟩ := coneSpecialization_derivationCover hB.1 A c M δ hδ u φ
  obtain ⟨T,g,hg,t,ht⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR (IsLocalRing.closedPoint L)
  let f := T.fromSpecResidueField t ≫ g
  obtain ⟨A',V,eV,Q,hQ,r,hr,s,hs,v,hv,⟨cell⟩,z,hz,D,hD⟩ :=
    h f (R.downward_closed hg _) inferInstance
  let : Q.Over (Spec A') := ⟨s ≫ eV.hom⟩
  let : Algebra A' Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf A').app (op ⊤)).hom.toAlgebra
  let := z.appTop.hom.toAlgebra
  let : Algebra A' Γ(Spec (T.residueField t), ⊤) :=
    (z.appTop.hom.comp ((Q.baseRingToStructurePresheaf A').app (op ⊤)).hom).toAlgebra
  have hne : D (r.appTop F.val) ≠ 0 := by
    rw [hD]
    have hinj : Function.Injective f.appTop.hom := by
      have hi := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of L)).inv.hom).injective
      exact Function.Injective.of_comp_right hi (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of L)).inv).2
    exact (map_ne_zero_iff f.appTop.hom hinj).mpr hF
  have hF' : F.val ≠ 0 := by
    intro hzero
    apply hne
    rw [hzero, map_zero, map_zero]
  have hvan : z.appTop (r.appTop F.val) = 0 := by
    have hi : c.i.appTop F.val = 0 := by
      change F.val ∈ RingHom.ker c.i.appTop.hom
      rw [c.i.ker_appTop_eq_ideal_ker]
      exact F.property
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hz,
      Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, hi, map_zero, map_zero]
  let I := Scheme.IdealSheafData.ofIdealTop (Ideal.span {F.val})
  have hzero := coneSpecialization_smoothZero A' eV s z _ hvan D hne
  rw [← HodgeAtoms.comap_ofIdealTop_span r F.val] at hzero
  obtain ⟨W,w,hw,⟨y,hy⟩,hws⟩ := hzero
  let j := (I.comap r).subschemeMap I r (I.le_map_comap r)
  have hj : Smooth j := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Smooth) (I.isPullback_comap_subschemeι r) hr
  let l := w ≫ (I.comap r).subschemeι
  have hm : (w ≫ j) ≫ I.subschemeι = l ≫ r := by
    rw [Category.assoc, ← (I.isPullback_comap_subschemeι r).w, ← Category.assoc]
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth)
      ((schemeStackMap ((w ≫ j) ≫ I.subschemeι)).vcomp c.toTarget) := by
    have hls : Smooth (l ≫ s) := by unfold l; rw [Category.assoc]; exact hws
    have H := compositionRepresentableSmooth _ _ (schemeStackMap_isRepresentableWith_smooth
      (l ≫ s)) hv
    rw [hm,schemeStackMap_comp_eq]
    rw [schemeStackMap_comp_eq] at H
    apply isRepresentableWith_of_iso (Pseudofunctor.StrongTrans.associator _ _ _).symm
    apply isRepresentableWith_of_iso (Bicategory.whiskerLeftIso (schemeStackMap l) cell.symm)
    exact isRepresentableWith_of_iso (Pseudofunctor.StrongTrans.associator _ _ _) H
  obtain ⟨O,o,ho,hinc,hO⟩ := coneSpecialization_smoothRange hB.1 (w ≫ j) I.subschemeι c.toTarget hsm
  refine coneSpecialization_principalCut c x F hF' o ?_ hO
  obtain ⟨a,ha⟩ := hinc ⟨y,rfl⟩
  refine ⟨a,?_⟩
  rw [Scheme.Hom.comp_apply,ha,← Scheme.Hom.comp_apply,hm,Scheme.Hom.comp_apply]
  change r ((w ≫ _ ) y) = _
  rw [hy,← Scheme.Hom.comp_apply,hz,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
  exact congrArg c.i ((congrArg u ((congrArg g (Scheme.fromSpecResidueField_apply t
    (IsLocalRing.closedPoint (T.residueField t)))).trans ht)).trans hu)

end HodgeAtoms.Stack
