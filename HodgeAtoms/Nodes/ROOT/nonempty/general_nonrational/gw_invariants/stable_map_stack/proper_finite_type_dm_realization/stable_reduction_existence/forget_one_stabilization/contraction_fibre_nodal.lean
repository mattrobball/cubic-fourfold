module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeAtoms.Nodes.def.stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Curves.NodalLocality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Order.KrullDimension
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Curves.Node.Fiber
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedPullbackTools
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.SplittingStep
import StacksFrontier.AlgebraicGeometry.Curves.NodalOverFieldCriterion
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.Dimension
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionLocalStructure
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionComponentStalks
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.SchemeTheoreticUnion
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.BaseChangeDegree
import StacksFrontier.AlgebraicGeometry.Curves.CanonicalContraction.Existence
import StacksFrontier.AlgebraicGeometry.Curves.CanonicalContraction.NodalAwayFromAttaching
import StacksFrontier.AlgebraicGeometry.Curves.CanonicalContraction.SmoothAtAttaching
import StacksFrontier.AlgebraicGeometry.Curves.DirectImage.RationalTailContraction
import StacksFrontier.AlgebraicGeometry.Curves.DirectImage.RationalTailHigherDirectImage
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.DegreeBound
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.PushoutContraction
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.ContractionNodal
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.StructurePushforward
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.Iterated
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GenusGoesDownUnconditional
import StacksFrontier.AlgebraicGeometry.Curves.Models.SemistableReduction.NodalSpecialFibre
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.SepClosedComponents
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesIsolatedPoint
import StacksFrontier.AlgebraicGeometry.Pushout.Gluing
import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.DominateRationalMapNoetherian
import StacksFrontier.Topology.Dimension.Krull
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.at_worst_nodal_spec_iff
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness.genus_zero_of_h1_subsingleton
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_geom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_pencil_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.component_smooth_opens

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

private theorem isIso_of_isIso_morphismRestrict_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIso (f ∣_ (⊤ : Y.Opens))] : IsIso f := by
  have h1 : (f ∣_ (⊤ : Y.Opens)) ≫ (⊤ : Y.Opens).ι = (f ⁻¹ᵁ (⊤ : Y.Opens)).ι ≫ f :=
    morphismRestrict_ι f ⊤
  have hpre : f ⁻¹ᵁ (⊤ : Y.Opens) = ⊤ := rfl
  have : IsIso ((⊤ : Y.Opens).ι) := inferInstanceAs (IsIso Y.topIso.hom)
  have : IsIso ((f ⁻¹ᵁ (⊤ : Y.Opens)).ι) := by
    rw [hpre]
    exact inferInstanceAs (IsIso X.topIso.hom)
  have hcomp : IsIso ((f ⁻¹ᵁ (⊤ : Y.Opens)).ι ≫ f) := by
    rw [← h1]
    infer_instance
  exact IsIso.of_isIso_comp_left ((f ⁻¹ᵁ (⊤ : Y.Opens)).ι) f

private theorem isIso_app_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (U : Y.Opens) :
    IsIso (f.app U) := by
  let e : X ≅ Y := asIso f
  have heq1 : e.inv ⁻¹ᵁ (f ⁻¹ᵁ U) = U := by
    change (e.inv ≫ e.hom) ⁻¹ᵁ U = U
    rw [e.inv_hom_id]
    rfl
  let g : Γ(X, f ⁻¹ᵁ U) ⟶ Γ(Y, U) := e.inv.app (f ⁻¹ᵁ U) ≫ Y.presheaf.map (eqToHom heq1.symm).op
  refine ⟨⟨g, ?_, ?_⟩⟩
  · change f.app U ≫ e.inv.app (f ⁻¹ᵁ U) ≫ Y.presheaf.map (eqToHom heq1.symm).op = 𝟙 _
    rw [← Category.assoc, ← Scheme.Hom.comp_app]
    have h : (e.inv ≫ f).app U = Y.presheaf.map (eqToHom heq1).op :=
      (Scheme.Hom.congr_app e.inv_hom_id U).trans (by
        rw [Scheme.Hom.id_app]
        exact (Category.id_comp _).trans (congrArg Y.presheaf.map (Subsingleton.elim _ _)))
    rw [h]
    exact (Y.presheaf.map_comp _ _).symm.trans
      ((congrArg Y.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans (Y.presheaf.map_id _))
  · change (e.inv.app (f ⁻¹ᵁ U) ≫ Y.presheaf.map (eqToHom heq1.symm).op) ≫ f.app U = 𝟙 _
    rw [Category.assoc, f.naturality, ← Category.assoc, ← Scheme.Hom.comp_app]
    have heq2 : (f ≫ e.inv) ⁻¹ᵁ (f ⁻¹ᵁ U) = f ⁻¹ᵁ U := by
      change (e.hom ≫ e.inv) ⁻¹ᵁ (f ⁻¹ᵁ U) = f ⁻¹ᵁ U
      rw [e.hom_inv_id]; rfl
    have h : (f ≫ e.inv).app (f ⁻¹ᵁ U) = X.presheaf.map (eqToHom heq2).op :=
      (Scheme.Hom.congr_app e.hom_inv_id (f ⁻¹ᵁ U)).trans (by
        rw [Scheme.Hom.id_app]
        exact (Category.id_comp _).trans (congrArg X.presheaf.map (Subsingleton.elim _ _)))
    rw [h]
    exact (X.presheaf.map_comp _ _).symm.trans
      ((congrArg X.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans (X.presheaf.map_id _))

private theorem finite_preimage_singleton_of_forall_not_subset {X Y : Scheme.{u}} (c : X ⟶ Y)
    [IsProper c] [AlgebraicGeometry.IsNoetherian X] (hdim : topologicalKrullDim X ≤ 1)
    {y : Y} (hno : ∀ v ∈ irreducibleComponents X, ¬ v ⊆ c ⁻¹' {y}) :
    (c ⁻¹' {y}).Finite := by
  have : NoetherianSpace X := IsNoetherian.noetherianSpace
  by_cases hy : IsClosed ({y} : Set Y)
  · exact finite_of_isClosed_of_forall_not_subset hdim (hy.preimage c.continuous) hno
  · have hmem : ∀ x ∈ c ⁻¹' {y}, closure ({x} : Set X) ∈ irreducibleComponents X := by
      intro x hx
      have hxnot : ¬ IsClosed ({x} : Set X) := by
        intro hxc
        have hcl : IsClosed (c '' ({x} : Set X)) := c.isClosedMap _ hxc
        rw [Set.image_singleton, show c x = y from hx] at hcl
        exact hy hcl
      let T : IrreducibleCloseds X :=
        ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
      have hnotmin : ¬ IsMin T := by
        intro hmin
        apply hxnot
        have hne : ∃ w ∈ closure ({x} : Set X), w ≠ x := by
          by_contra h
          push Not at h
          have heq : closure ({x} : Set X) = {x} :=
            Set.Subset.antisymm (fun w hw => h w hw) subset_closure
          exact hxnot (heq ▸ isClosed_closure)
        obtain ⟨w, hw, hwx⟩ := hne
        let W : IrreducibleCloseds X :=
          ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
        have hWT : W ≤ T := closure_minimal (Set.singleton_subset_iff.mpr hw) isClosed_closure
        have hTW : T ≤ W := hmin hWT
        have hxW : x ∈ closure ({w} : Set X) := hTW (subset_closure (Set.mem_singleton x))
        exact (hwx (Specializes.antisymm (specializes_iff_mem_closure.mpr hw)
          (specializes_iff_mem_closure.mpr hxW)).eq.symm).elim
      have hmax : IsMax T := ((Order.krullDim_le_one_iff.1 hdim) T).resolve_left hnotmin
      obtain ⟨v, hv, hTv⟩ :=
        exists_mem_irreducibleComponents_subset_of_isIrreducible _ T.isIrreducible
      let V : IrreducibleCloseds X := ⟨v, hv.1, isClosed_of_mem_irreducibleComponents v hv⟩
      have hVT : V ≤ T := hmax (show T ≤ V from hTv)
      have heq : closure ({x} : Set X) = v := Set.Subset.antisymm hTv hVT
      rwa [heq]
    have hinj : Set.InjOn (fun x : X => closure ({x} : Set X)) (c ⁻¹' {y}) := by
      intro x₁ _ x₂ _ h12
      dsimp only at h12
      exact (Specializes.antisymm
        (specializes_iff_mem_closure.mpr (h12 ▸ subset_closure (Set.mem_singleton x₁)))
        (specializes_iff_mem_closure.mpr (h12.symm ▸ subset_closure (Set.mem_singleton x₂)))).eq.symm
    exact Set.Finite.of_finite_image
      ((NoetherianSpace.finite_irreducibleComponents (α := X)).subset (by
        rintro _ ⟨x, hx, rfl⟩
        exact hmem x hx))
      hinj

/-- A proper morphism between proper curves over a field which is an isomorphism on sections over
every open of the target and contracts no irreducible component is an isomorphism. -/
theorem isIso_of_isProper_of_isIso_app_of_no_contracted_component (K : Type u) [Field K]
    {X Y : Scheme.{u}} (q : X ⟶ Spec (.of K)) [IsProper q] [RelativeDimensionLE 1 q]
    (p : Y ⟶ Spec (.of K)) [IsProper p] (c : X ⟶ Y) (hc : c ≫ p = q)
    (hcapp : ∀ U : Y.Opens, IsIso (c.app U))
    (hno : ∀ v ∈ irreducibleComponents X, ¬ (c '' v).Subsingleton) :
    IsIso c := by
  have : IsProper (c ≫ p) := by rw [hc]; infer_instance
  have : IsProper c := IsProper.of_comp c p
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType q
  have hdim : topologicalKrullDim X ≤ 1 := by
    have h := (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (d := 1) q).mp
      inferInstance
    exact_mod_cast h
  have hfin : ∀ y : Y, (c ⁻¹' {y}).Finite := fun y =>
    finite_preimage_singleton_of_forall_not_subset c hdim fun v hv hsub =>
      hno v hv fun _ ⟨x₁, hx₁, h1⟩ _ ⟨x₂, hx₂, h2⟩ => by
        rw [← h1, ← h2, show c x₁ = y from hsub hx₁, show c x₂ = y from hsub hx₂]
  have : IsFinite c := isFinite_of_isProper_of_finite_fibres c hfin
  have : IsIso (c ∣_ (⊤ : Y.Opens)) :=
    Stacks.GlueSquishFactor.isIso_of_isAffineHom_of_isIso_app c fun V _ _ => hcapp V
  exact isIso_of_isIso_morphismRestrict_top c

/-- A proper morphism over a base `S` from a proper relative-dimension-at-most-one family, which
stays an isomorphism on sections after every base change and contracts no irreducible component on
any geometric fibre, is an isomorphism. -/
theorem isIso_of_no_contracted_component_on_fibres {C Y S : Scheme.{u}} (π : C ⟶ S) [IsProper π]
    [RelativeDimensionLE 1 π] (p : Y ⟶ S) [IsProper p] (c : C ⟶ Y) (hc : c ≫ p = π)
    (hcapp : ∀ {T : Scheme.{u}} (g : T ⟶ S) (W : (pullback p g).Opens),
      IsIso ((pullback.map π g p g c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)).app W))
    (hno : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
      (v : Set ↥(pullback π s)), v ∈ irreducibleComponents ↥(pullback π s) →
        ¬ ((pullback.map π s p s c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)) ''
            v).Subsingleton) :
    IsIso c := by
  have : IsProper (c ≫ p) := by rw [hc]; infer_instance
  have : IsProper c := IsProper.of_comp c p
  have hfin : ∀ y : Y, (c ⁻¹' {y}).Finite := by
    intro y
    let s0 : S := p y
    let k : Type u := S.residueField s0
    let K : Type u := AlgebraicClosure k
    let t : Spec (.of K) ⟶ S :=
      Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ S.fromSpecResidueField s0
    have ht : t (IsLocalRing.closedPoint K) = s0 := by
      change S.fromSpecResidueField s0
        (Spec.map (CommRingCat.ofHom (algebraMap k K)) (IsLocalRing.closedPoint K)) = s0
      exact Scheme.fromSpecResidueField_apply s0 _
    obtain ⟨y', hy'1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := t)
      y (IsLocalRing.closedPoint K) (by simpa [s0] using ht.symm)
    set ct : pullback π t ⟶ pullback p t :=
      pullback.map π t p t c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp) with hct_def
    have hct_snd : ct ≫ pullback.snd p t = pullback.snd π t := by
      simp [hct_def]
    have hct_fst : ct ≫ pullback.fst p t = pullback.fst π t ≫ c := by
      simp [hct_def]
    have : IsIso ct :=
      isIso_of_isProper_of_isIso_app_of_no_contracted_component K (pullback.snd π t)
        (pullback.snd p t) ct hct_snd (hcapp t) (hno K t)
    have hpb : IsPullback ct (pullback.fst π t) (pullback.fst p t) c := by
      refine IsPullback.of_right ?_ hct_fst (IsPullback.of_hasPullback p t).flip
      rw [hct_snd, hc]
      exact (IsPullback.of_hasPullback π t).flip
    have hsub : (c ⁻¹' {y}).Subsingleton := by
      intro x₁ hx₁ x₂ hx₂
      let e := hpb.isoPullback
      obtain ⟨z₁, hz₁1, hz₁2⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.fst p t)
        (g := c) y' x₁ (by rw [hy'1, show c x₁ = y from hx₁])
      obtain ⟨z₂, hz₂1, hz₂2⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.fst p t)
        (g := c) y' x₂ (by rw [hy'1, show c x₂ = y from hx₂])
      have hct1 : ct (e.inv z₁) = y' := by
        rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst, hz₁1]
      have hct2 : ct (e.inv z₂) = y' := by
        rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst, hz₂1]
      have heq : e.inv z₁ = e.inv z₂ :=
        (Scheme.homeoOfIso (asIso ct)).injective (hct1.trans hct2.symm)
      have hx1 : pullback.fst π t (e.inv z₁) = x₁ := by
        rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_snd, hz₁2]
      have hx2 : pullback.fst π t (e.inv z₂) = x₂ := by
        rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_snd, hz₂2]
      rw [← hx1, ← hx2, heq]
    exact hsub.finite
  have : IsFinite c := isFinite_of_isProper_of_finite_fibres c hfin
  have happ : ∀ U : Y.Opens, IsIso (c.app U) := by
    intro U
    set c1 : pullback π (𝟙 S) ⟶ pullback p (𝟙 S) :=
      pullback.map π (𝟙 S) p (𝟙 S) c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp) with hc1_def
    have : IsIso (pullback.fst π (𝟙 S)) :=
      ⟨⟨pullback.lift (𝟙 _) π (by simp), by ext <;> simp [pullback.condition], by simp⟩⟩
    have : IsIso (pullback.fst p (𝟙 S)) :=
      ⟨⟨pullback.lift (𝟙 _) p (by simp), by ext <;> simp [pullback.condition], by simp⟩⟩
    have hcomm : c1 ≫ pullback.fst p (𝟙 S) = pullback.fst π (𝟙 S) ≫ c := by
      simp [hc1_def]
    have hcomp : c = inv (pullback.fst π (𝟙 S)) ≫ c1 ≫ pullback.fst p (𝟙 S) := by
      rw [hcomm, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [hcomp, Scheme.Hom.comp_app, Scheme.Hom.comp_app]
    have h1 : IsIso ((pullback.fst p (𝟙 S)).app U) := isIso_app_of_isIso (pullback.fst p (𝟙 S)) U
    have h2 : IsIso (c1.app (pullback.fst p (𝟙 S) ⁻¹ᵁ U)) := hcapp (𝟙 S) _
    have h3 : IsIso ((inv (pullback.fst π (𝟙 S))).app ((c1 ≫ pullback.fst p (𝟙 S)) ⁻¹ᵁ U)) :=
      isIso_app_of_isIso (inv (pullback.fst π (𝟙 S))) _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2) h3
  have : IsIso (c ∣_ (⊤ : Y.Opens)) :=
    Stacks.GlueSquishFactor.isIso_of_isAffineHom_of_isIso_app c fun V _ _ => happ V
  exact isIso_of_isIso_morphismRestrict_top c

/-- If a proper morphism of proper curves over a field is an isomorphism on sections over every
open and contracts a unique irreducible component `E₀`, then `E₀` maps to a closed point `y₀`, is
the entire fibre over `y₀`, and the morphism is an isomorphism away from `y₀`. -/
theorem contraction_fibre_unique_component (K : Type u) [Field K]
    {X Y : Scheme.{u}} (q : X ⟶ Spec (.of K)) [IsProper q] [RelativeDimensionLE 1 q]
    (p : Y ⟶ Spec (.of K)) [IsProper p] (c : X ⟶ Y) (hc : c ≫ p = q)
    (hcapp : ∀ U : Y.Opens, IsIso (c.app U))
    {E₀ : Set X} (hE₀ : E₀ ∈ irreducibleComponents X)
    (hE₀sub : (c '' E₀).Subsingleton)
    (hother : ∀ v ∈ irreducibleComponents X, v ≠ E₀ → ¬ (c '' v).Subsingleton) :
    ∃ (y₀ : Y) (hy₀ : IsClosed ({y₀} : Set Y)),
      c '' E₀ = {y₀} ∧ c ⁻¹' {y₀} = E₀ ∧
      IsIso (c ∣_ (⟨{y₀}ᶜ, hy₀.isOpen_compl⟩ : Y.Opens)) ∧ Surjective c := by
  have : IsProper (c ≫ p) := by rw [hc]; infer_instance
  have : IsProper c := IsProper.of_comp c p
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType q
  have : NoetherianSpace X := IsNoetherian.noetherianSpace
  have hdim : topologicalKrullDim X ≤ 1 := by
    have h := (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (d := 1) q).mp
      inferInstance
    exact_mod_cast h
  have hsurj : Surjective c := ⟨fun y =>
    (Stacks.AlgebraicGeometry.Scheme.Hom.isConnected_preimage_singleton_of_isIso_app
      c hcapp y).nonempty⟩
  obtain ⟨x₀, hx₀⟩ := hE₀.1.nonempty
  let y₀ : Y := c x₀
  have himg : c '' E₀ = {y₀} := Set.Subset.antisymm
    (fun _ ⟨x, hx, hxc⟩ => by
      rw [Set.mem_singleton_iff, ← hxc]
      exact hE₀sub (Set.mem_image_of_mem c hx) (Set.mem_image_of_mem c hx₀))
    (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem c hx₀))
  have hy₀ : IsClosed ({y₀} : Set Y) := by
    rw [← himg]
    exact c.isClosedMap E₀ (isClosed_of_mem_irreducibleComponents E₀ hE₀)
  have hpre : c ⁻¹' {y₀} = E₀ := by
    refine Set.Subset.antisymm ?_ (fun x hx => by
      change c x ∈ ({y₀} : Set Y)
      rw [← himg]
      exact Set.mem_image_of_mem c hx)
    set R : Set X := (c ⁻¹' {y₀}) \ E₀ with hR_def
    have hRsub : R ⊆ ⋃ v ∈ (irreducibleComponents X \ {E₀}), (c ⁻¹' {y₀} ∩ v) := by
      intro z hz
      obtain ⟨v, hv, hzv⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {z}
        isIrreducible_singleton
      have hzv' : z ∈ v := hzv (Set.mem_singleton z)
      have hvne : v ≠ E₀ := fun h => hz.2 (h ▸ hzv')
      exact Set.mem_biUnion ⟨hv, hvne⟩ ⟨hz.1, hzv'⟩
    have hpiece_pt : ∀ v ∈ irreducibleComponents X, v ≠ E₀ →
        ∀ z ∈ c ⁻¹' {y₀} ∩ v, IsClosed ({z} : Set X) := by
      intro v hv hvne z hz
      by_contra hznot
      let T : IrreducibleCloseds X :=
        ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
      have hnotmin : ¬ IsMin T := by
        intro hmin
        apply hznot
        have hne : ∃ w ∈ closure ({z} : Set X), w ≠ z := by
          by_contra h
          push Not at h
          have heq : closure ({z} : Set X) = {z} :=
            Set.Subset.antisymm (fun w hw => h w hw) subset_closure
          exact hznot (heq ▸ isClosed_closure)
        obtain ⟨w, hw, hwz⟩ := hne
        let W : IrreducibleCloseds X :=
          ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
        have hWT : W ≤ T := closure_minimal (Set.singleton_subset_iff.mpr hw) isClosed_closure
        have hTW : T ≤ W := hmin hWT
        exact (hwz (Specializes.antisymm (specializes_iff_mem_closure.mpr hw)
          (specializes_iff_mem_closure.mpr (hTW (subset_closure (Set.mem_singleton z))))).eq.symm).elim
      have hmax : IsMax T := ((Order.krullDim_le_one_iff.1 hdim) T).resolve_left hnotmin
      let V : IrreducibleCloseds X := ⟨v, hv.1, isClosed_of_mem_irreducibleComponents v hv⟩
      have hTV : T ≤ V :=
        closure_minimal (Set.singleton_subset_iff.mpr hz.2)
          (isClosed_of_mem_irreducibleComponents v hv)
      have hVT : V ≤ T := hmax hTV
      have hvsub : v ⊆ c ⁻¹' {y₀} :=
        Set.Subset.trans hVT (closure_minimal (Set.singleton_subset_iff.mpr hz.1)
          (hy₀.preimage c.continuous))
      exact hother v hv hvne fun _ ⟨a, ha, h1⟩ _ ⟨b, hb, h2⟩ => by
        rw [← h1, ← h2, show c a = y₀ from hvsub ha, show c b = y₀ from hvsub hb]
    have hRfin : R.Finite := by
      refine Set.Finite.subset ?_ hRsub
      refine ((NoetherianSpace.finite_irreducibleComponents (α := X)).subset
        Set.sdiff_subset).biUnion fun v hv => ?_
      exact Stacks.ResolutionOfSurfaces.Set.Finite.of_isClosed_of_forall_isClosed_singleton
        ((hy₀.preimage c.continuous).inter (isClosed_of_mem_irreducibleComponents v hv.1))
        (hpiece_pt v hv.1 hv.2)
    have hRclosed : IsClosed R := by
      have hpt : ∀ z ∈ R, IsClosed ({z} : Set X) := fun z hz => by
        obtain ⟨v, hv, hzv⟩ := Set.mem_iUnion₂.mp (hRsub hz)
        exact hpiece_pt v hv.1 hv.2 z hzv
      have hbi : (⋃ z ∈ R, ({z} : Set X)) = R := Set.biUnion_of_singleton R
      rw [← hbi]
      exact hRfin.isClosed_biUnion hpt
    have hconn : _root_.IsPreconnected (c ⁻¹' {y₀}) :=
      (Stacks.AlgebraicGeometry.Scheme.Hom.isConnected_preimage_singleton_of_isIso_app
        c hcapp y₀).isPreconnected
    have hE₀closed : IsClosed E₀ := isClosed_of_mem_irreducibleComponents E₀ hE₀
    have hcov : c ⁻¹' {y₀} ⊆ E₀ ∪ R := fun z hz => by
      by_cases hzE : z ∈ E₀
      · exact Or.inl hzE
      · exact Or.inr ⟨hz, hzE⟩
    have hE₀ne : (c ⁻¹' {y₀} ∩ E₀).Nonempty := ⟨x₀, by
      change c x₀ ∈ ({y₀} : Set Y); exact Set.mem_singleton y₀, hx₀⟩
    have hRempty : R = ∅ := by
      by_contra hRne
      obtain ⟨z, hz⟩ := Set.ne_empty_iff_nonempty.mp hRne
      have hdisj : c ⁻¹' {y₀} ∩ (E₀ ∩ R) = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, hwE, -, hwNE⟩
        exact hwNE hwE
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hconn) E₀ R hE₀closed hRclosed
          hcov hdisj with hsub1 | hsub2
      · exact hz.2 (hsub1 hz.1)
      · exact (hsub2 hE₀ne.choose_spec.1).2 hE₀ne.choose_spec.2
    intro z hz
    by_contra hzE
    have : z ∈ R := ⟨hz, hzE⟩
    rw [hRempty] at this
    exact this
  let U : Y.Opens := ⟨{y₀}ᶜ, hy₀.isOpen_compl⟩
  have : IsProper (c ∣_ U) := by
    have hfac : c ∣_ U = (pullbackRestrictIsoRestrict c U).inv ≫ pullback.snd c U.ι := by
      rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict c U, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    rw [hfac]
    infer_instance
  have hfinU : ∀ y : U, ((c ∣_ U) ⁻¹' {y}).Finite := by
    intro y
    have hyne : y.1 ≠ y₀ := y.2
    have hfinY : (c ⁻¹' {y.1}).Finite := by
      refine finite_preimage_singleton_of_forall_not_subset c hdim fun v hv hsub => ?_
      by_cases hvE : v = E₀
      · subst hvE
        have : c x₀ = y.1 := hsub hx₀
        exact hyne this.symm
      · exact hother v hv hvE fun _ ⟨a, ha, h1⟩ _ ⟨b, hb, h2⟩ => by
          rw [← h1, ← h2, show c a = y.1 from hsub ha, show c b = y.1 from hsub hb]
    refine hfinY.preimage (Subtype.val_injective.injOn) |>.subset ?_
    intro x hx
    change c x.1 = y.1
    have h := congrArg Subtype.val (show (c ∣_ U) x = y from hx)
    rw [morphismRestrict_base_coe c U x] at h
    exact h
  have : IsFinite (c ∣_ U) := isFinite_of_isProper_of_finite_fibres (c ∣_ U) hfinU
  have happU : ∀ V : U.toScheme.Opens, IsIso ((c ∣_ U).app V) := by
    intro V
    rw [morphismRestrict_app]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hcapp (U.ι ''ᵁ V))
      (X.presheaf.mapIso (eqToIso (image_morphismRestrict_preimage c U V)).op).isIso_hom
  have : IsIso ((c ∣_ U) ∣_ (⊤ : U.toScheme.Opens)) :=
    Stacks.GlueSquishFactor.isIso_of_isAffineHom_of_isIso_app (c ∣_ U) fun V _ _ => happU V
  have : IsIso (c ∣_ U) := isIso_of_isIso_morphismRestrict_top (c ∣_ U)
  exact ⟨y₀, hy₀, himg, hpre, inferInstance, hsurj⟩

/-- On a geometric fibre over an algebraically closed field, contracting either no component or a
unique irreducible component having `1` or `2` nodes (by a morphism that is an isomorphism on
sections over every open) produces a curve that is at worst nodal of relative dimension one. -/
theorem isAtWorstNodalOfRelativeDimensionOne_contraction_fibre (K : Type u) [Field K]
    [IsAlgClosed K] {X Y : Scheme.{u}} (q : X ⟶ Spec (.of K)) [PrestableFamily q]
    (hgenus : Stack.GenusZero q)
    (p : Y ⟶ Spec (.of K)) [IsProper p] (c : X ⟶ Y) (hc : c ≫ p = q)
    (hcapp : ∀ U : Y.Opens, IsIso (c.app U))
    (hdich :
      (∀ v ∈ irreducibleComponents X, ¬ (c '' v).Subsingleton) ∨
      (∃ E₀ ∈ irreducibleComponents X, (c '' E₀).Subsingleton ∧
        (∀ v ∈ irreducibleComponents X, v ≠ E₀ → ¬ (c '' v).Subsingleton) ∧
        (∃ x ∈ E₀, x ∉ q.smoothLocus) ∧
        ({x : X | x ∈ E₀ ∧ x ∉ q.smoothLocus}.ncard ≤ 2))) :
    Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne p := by
  let : X.Over (Spec (.of K)) := ⟨q⟩
  let : Y.Over (Spec (.of K)) := ⟨p⟩
  have : IsProper (c ≫ p) := by rw [hc]; infer_instance
  have : IsProper c := IsProper.of_comp c p
  have : IsProper (X ↘ Spec (.of K)) := inferInstanceAs (IsProper q)
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper p)
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType q)
  have : LocallyOfFiniteType (Y ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType p)
  have hXaw : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    (Stack.atWorstNodal_spec_iff q).mp (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := q))
  obtain ⟨hXnodal, hXequi, hXcomp⟩ :=
    (Stacks.Curves.isAtWorstNodalOfRelativeDimensionOne_iff_hasAtWorstNodalSingularities K X).mp
      hXaw
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton q
  have : Nonempty X := inferInstance
  have hXloc : ∀ x : X, Stacks.topologicalKrullDimAt X x = (1 : WithBot ℕ∞) :=
    (Stacks.Curves.forall_topologicalKrullDimAt_eq_iff_forall_irreducibleComponents K q 1).mpr
      hXcomp
  have hXdim : topologicalKrullDim X = 1 := by
    have hloc : ∀ x : X, Stacks.TopologicalSpace.localKrullDim X x = (1 : WithBot ℕ∞) := fun x => by
      simpa only [← Stacks.TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim] using hXloc x
    rw [Stacks.TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
    simp [hloc]
  have hXdim_le : topologicalKrullDim X ≤ 1 := le_of_eq hXdim
  have : AlgebraicGeometry.IsReduced X :=
    Stacks.Curves.isReduced_of_hasAtWorstNodalSingularities K X hXnodal
  have : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop) := by
    have hbij : Function.Bijective (X ↘ Spec (.of K)).appTop :=
      X.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace K
    have : IsIso (X ↘ Spec (.of K)).appTop :=
      (ConcreteCategory.isIso_iff_bijective (X ↘ Spec (.of K)).appTop).mpr hbij
    infer_instance
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType q
  have : NoetherianSpace X := IsNoetherian.noetherianSpace
  have hXgenus : Stacks.AlgebraicGeometry.genus q = 0 :=
    Stack.genus_eq_zero_of_h1_subsingleton q (Stack.A0 q hgenus)
  rw [show p = (Y ↘ Spec (.of K)) from rfl,
    Stacks.Curves.isAtWorstNodalOfRelativeDimensionOne_iff_hasAtWorstNodalSingularities K Y]
  rcases hdich with hno | ⟨E₀, hE₀, hE₀sub, hother, ⟨q₀_init, hq₀_E₀, hq₀_ns⟩, hnodes_le⟩
  · have : IsIso c :=
      isIso_of_isProper_of_isIso_app_of_no_contracted_component K q p c hc hcapp hno
    have hYnodal : Stacks.Curves.HasAtWorstNodalSingularities K Y :=
      Stacks.Curves.hasAtWorstNodalSingularities_of_isIso q p hXdim (inv c) (𝟙 _)
        (by simp [hc]) hXnodal
    have hYloc : ∀ y : Y, Stacks.topologicalKrullDimAt Y y = (1 : WithBot ℕ∞) := fun y => by
      have heq := Stacks.topologicalKrullDimAt_eq_of_homeomorph (Scheme.homeoOfIso (asIso c)).symm y
      exact heq.trans (hXloc _)
    have hYcomp : ∀ Z ∈ irreducibleComponents Y, topologicalKrullDim Z = (1 : WithBot ℕ∞) :=
      (Stacks.Curves.forall_topologicalKrullDimAt_eq_iff_forall_irreducibleComponents K p 1).mp
        hYloc
    exact ⟨hYnodal, fun Z hZ W hW => (hYcomp Z hZ).trans (hYcomp W hW).symm, hYcomp⟩
  · obtain ⟨y₀, hy₀, himg, hpre, hisoU, hsurj⟩ :=
      contraction_fibre_unique_component K q p c hc hcapp hE₀ hE₀sub hother
    have : IsIso (c ∣_ (⟨{y₀}ᶜ, hy₀.isOpen_compl⟩ : Y.Opens)) := hisoU
    have : Surjective c := hsurj
    -- Build the 0-pointed curve wrapper to reuse `A2_exists_other_irreducibleComponent`.
    let C₀ : PointedPrestableFamily (Spec (.of K)) 0 :=
      { total := X
        toBase := q
        marking := Fin.elim0
        marking_comp_toBase := fun i => Fin.elim0 i
        pairwise_disjoint_range := fun i => Fin.elim0 i
        range_marking_subset_smoothLocus := fun i => Fin.elim0 i }
    have hother_comp : ∀ {x : X}, x ∈ E₀ → x ∉ q.smoothLocus →
        ∃ D ∈ irreducibleComponents X, D ≠ E₀ ∧ x ∈ D := fun {x} hxE hxns =>
      Stack.A2_exists_other_irreducibleComponent (C := C₀) hgenus hE₀ hxE hxns
    -- Let `S_nodes := {x : X | x ∈ E₀ ∧ x ∉ q.smoothLocus}`.
    set S_nodes : Set X := {x : X | x ∈ E₀ ∧ x ∉ q.smoothLocus} with hSnodes_def
    have hE₀closed : IsClosed E₀ := isClosed_of_mem_irreducibleComponents E₀ hE₀
    let C : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨E₀, hE₀closed⟩
    have hC_supp : (C.support : Set X) = E₀ := by
      rw [Scheme.IdealSheafData.support_vanishingIdeal]
      rfl
    have hC_eq_closure : C =
        Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {hE₀.1.genericPoint}) := by
      change Scheme.IdealSheafData.vanishingIdeal ⟨E₀, hE₀closed⟩ =
        Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {hE₀.1.genericPoint})
      congr 1
      apply TopologicalSpace.Closeds.ext
      ext x
      change x ∈ E₀ ↔ x ∈ closure ({hE₀.1.genericPoint} : Set X)
      rw [hE₀.1.closure_genericPoint hE₀closed]
    have hC_int : AlgebraicGeometry.IsIntegral C.subscheme := by
      rw [hC_eq_closure]
      exact Hironaka.Resolution.isIntegral_subscheme_vanishingIdeal_closure hE₀.1.genericPoint
    have : AlgebraicGeometry.IsReduced C.subscheme := inferInstance
    have hC_dim : topologicalKrullDim C.subscheme = 1 := by
      have heq := IsHomeomorph.topologicalKrullDim_eq _
        (Stacks.Chow.subschemeHomeoSupport C).isHomeomorph
      have hsupp_eq : (C.support : Set X) = E₀ := hC_supp
      rw [heq]
      convert hXcomp E₀ hE₀
    have hC_equi : Stacks.TopologicalSpace.Equidimensional C.subscheme := by
      intro Z hZ W hW
      have hZu : Z = Set.univ := by
        rw [irreducibleComponents_eq_singleton (X := C.subscheme)] at hZ
        exact hZ
      have hWu : W = Set.univ := by
        rw [irreducibleComponents_eq_singleton (X := C.subscheme)] at hW
        exact hW
      rw [hZu, hWu]
    have hC_genus : Stacks.AlgebraicGeometry.genus (C.subschemeι ≫ q) = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [← hXgenus]
      exact Stacks.AlgebraicGeometry.genus_le_of_isFinite_of_isClosedImmersion_over_dense_open
        K q C.subschemeι hXdim_le ⊤ (by simp) inferInstance
    set I : X.IdealSheafData :=
      Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal C with hI_def
    have hComp_supp : ((Stacks.AlgebraicGeometry.complementaryCurveIdeal C).support : Set X) =
        ⋃ A : {A : Set X // A ∈ irreducibleComponents X ∧ ¬ A ⊆ (C.support : Set X)},
          (A.val : Set X) :=
      Stacks.Curves.coe_support_complementaryCurveIdeal_eq_iUnion hXnodal C
    have hI_supp : (I.support : Set X) = S_nodes := by
      ext x
      have h1 : (I.support : Set X) =
          (C.support : Set X) ∩
            ((Stacks.AlgebraicGeometry.complementaryCurveIdeal C).support : Set X) := by
        rw [hI_def, Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal,
          Scheme.IdealSheafData.support_sup]
        rfl
      rw [h1, hC_supp, hComp_supp]
      constructor
      · rintro ⟨hxE, hxComp⟩
        obtain ⟨⟨D, hD, hDnE⟩, hxD⟩ := Set.mem_iUnion.mp hxComp
        have hDE : D ≠ E₀ := fun h => hDnE (hC_supp.symm ▸ h.le)
        refine ⟨hxE, fun hsm => hDE ?_⟩
        exact Stack.eq_of_mem_smoothLocus_irreducibleComponents q hsm hD hE₀ hxD hxE
      · rintro ⟨hxE, hxns⟩
        obtain ⟨D, hD, hDE, hxD⟩ := hother_comp hxE hxns
        refine ⟨hxE, Set.mem_iUnion.mpr ⟨⟨D, hD, fun hsub => ?_⟩, hxD⟩⟩
        rw [hC_supp] at hsub
        exact hDE (hsub.antisymm (hD.2 hE₀.1 hsub))
    -- Nonemptiness of complementaryCurve C and dimension 1 on Y.
    obtain ⟨D₀, hD₀, hD₀ne, hq₀_D₀⟩ := hother_comp hq₀_E₀ hq₀_ns
    have hComp_ne : Nonempty (Stacks.AlgebraicGeometry.complementaryCurve C) := by
      have hq₀_comp : q₀_init ∈
          ((Stacks.AlgebraicGeometry.complementaryCurveIdeal C).support : Set X) := by
        rw [hComp_supp]
        exact Set.mem_iUnion.mpr ⟨⟨D₀, hD₀, fun hsub => by
          rw [hC_supp] at hsub
          exact hD₀ne (hsub.antisymm (hD₀.2 hE₀.1 hsub))⟩, hq₀_D₀⟩
      rw [← Scheme.IdealSheafData.range_subschemeι] at hq₀_comp
      obtain ⟨z, -⟩ := hq₀_comp
      exact ⟨z⟩
    -- Every irreducible component of `Y` has dimension 1.
    have hYcomp : ∀ Z ∈ irreducibleComponents Y, topologicalKrullDim Z = (1 : WithBot ℕ∞) := by
      intro Z hZ
      set η : Y := hZ.1.genericPoint with hη_def
      have hηZ : IsGenericPoint η Z :=
        hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
      have hη_ne : η ≠ y₀ := by
        intro hηeq
        have hZeq : Z = {y₀} := by
          rw [← hZ.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ), ← hη_def,
            hηeq, hy₀.closure_eq]
        have hD₀img_irr : IsIrreducible (c '' D₀) := hD₀.1.image c c.continuous.continuousOn
        have hy₀_mem : y₀ ∈ c '' D₀ := by
          have : c q₀_init = y₀ := by
            have := Set.mem_image_of_mem c hq₀_E₀
            rw [himg] at this
            exact this
          exact ⟨q₀_init, hq₀_D₀, this⟩
        have hsub : Z ⊆ c '' D₀ := by
          rw [hZeq, Set.singleton_subset_iff]
          exact hy₀_mem
        have hEq : c '' D₀ = Z := (hZ.2 hD₀img_irr hsub).antisymm hsub
        exact hother D₀ hD₀ hD₀ne (by rw [hEq, hZeq]; exact Set.subsingleton_singleton)
      let U : Y.Opens := ⟨{y₀}ᶜ, hy₀.isOpen_compl⟩
      have hηU : η ∈ U := hη_ne
      obtain ⟨Z', hZ', hηZ', hdimZ'⟩ :=
        Stacks.AlgebraicGeometry.exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt
          K Y p η
      have hZZ' : Z ⊆ Z' :=
        hηZ ▸ closure_minimal (Set.singleton_subset_iff.mpr hηZ')
          (isClosed_of_mem_irreducibleComponents Z' hZ')
      have hZ'eq : Z' = Z := (hZZ'.antisymm (hZ.2 hZ'.1 hZZ')).symm
      rw [← hZ'eq, hdimZ']
      have h1 : Stacks.topologicalKrullDimAt Y η =
          Stacks.topologicalKrullDimAt U.toScheme ⟨η, hηU⟩ :=
        Stacks.Topology.IsOpenEmbedding.topologicalKrullDimAt_eq U.ι.isOpenEmbedding ⟨η, hηU⟩
      have h2 : Stacks.topologicalKrullDimAt U.toScheme ⟨η, hηU⟩ =
          Stacks.topologicalKrullDimAt (c ⁻¹ᵁ U).toScheme
            ((Scheme.homeoOfIso (asIso (c ∣_ U))).symm ⟨η, hηU⟩) :=
        (Stacks.topologicalKrullDimAt_eq_of_homeomorph
          (Scheme.homeoOfIso (asIso (c ∣_ U))).symm ⟨η, hηU⟩)
      have h3 : Stacks.topologicalKrullDimAt (c ⁻¹ᵁ U).toScheme
            ((Scheme.homeoOfIso (asIso (c ∣_ U))).symm ⟨η, hηU⟩) =
          Stacks.topologicalKrullDimAt X
            ((c ⁻¹ᵁ U).ι ((Scheme.homeoOfIso (asIso (c ∣_ U))).symm ⟨η, hηU⟩)) :=
        (Stacks.Topology.IsOpenEmbedding.topologicalKrullDimAt_eq (c ⁻¹ᵁ U).ι.isOpenEmbedding
          _).symm
      rw [h1, h2, h3, hXloc]
    have hYequi : Stacks.TopologicalSpace.Equidimensional Y :=
      fun Z hZ W hW => (hYcomp Z hZ).trans (hYcomp W hW).symm
    -- Show `I.subscheme` is reduced and `S_nodes` is finite of cardinality 1 or 2.
    have hI_red : AlgebraicGeometry.IsReduced I.subscheme := by
      have : ∀ a : I.subscheme, _root_.IsReduced (I.subscheme.presheaf.stalk a) := by
        intro a
        have ha : I.subschemeι a ∈ (I.support : Set X) := by
          rw [← Scheme.IdealSheafData.range_subschemeι]
          exact ⟨a, rfl⟩
        have ha1 : I.subschemeι a ∈ (C.support : Set X) := by
          rw [hI_supp] at ha; rw [hC_supp]; exact ha.1
        have ha2 : I.subschemeι a ∈
            ((Stacks.AlgebraicGeometry.complementaryCurveIdeal C).support : Set X) := by
          have h1 : (I.support : Set X) =
              (C.support : Set X) ∩
                ((Stacks.AlgebraicGeometry.complementaryCurveIdeal C).support : Set X) := by
            rw [hI_def, Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal,
              Scheme.IdealSheafData.support_sup]; rfl
          rw [h1] at ha
          exact ha.2
        have hst := Stacks.Curves.stalk_intersectionWithComplementaryCurveIdeal_eq_maximalIdeal
          hXequi hXdim hXnodal C hC_equi hC_dim ha1 ha2
        have hfld := Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isField_stalk_subscheme_of_stalk_eq_maximalIdeal
          I a hst
        let : Field (I.subscheme.presheaf.stalk a) := hfld.toField
        infer_instance
      exact AlgebraicGeometry.isReduced_of_isReduced_stalk I.subscheme
    have hSnodes_closed : IsClosed S_nodes := hI_supp ▸ I.support.isClosed
    have hSnodes_fin : S_nodes.Finite := by
      refine finite_of_isClosed_of_forall_not_subset hXdim_le hSnodes_closed fun v hv hsub => ?_
      by_cases hvE : v = E₀
      · have hEsub : E₀ ⊆ S_nodes := hvE ▸ hsub
        have h1 : E₀ ⊆ ((Stacks.AlgebraicGeometry.complementaryCurveIdeal C).support : Set X) := by
          intro x hx
          have hxI : x ∈ (I.support : Set X) := hI_supp.symm ▸ hEsub hx
          have h2 : (I.support : Set X) =
              (C.support : Set X) ∩
                ((Stacks.AlgebraicGeometry.complementaryCurveIdeal C).support : Set X) := by
            rw [hI_def, Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal,
              Scheme.IdealSheafData.support_sup]; rfl
          exact (h2 ▸ hxI).2
        rw [hComp_supp] at h1
        have hfinS : {A : Set X | A ∈ irreducibleComponents X ∧ ¬ A ⊆ (C.support : Set X)}.Finite :=
          (NoetherianSpace.finite_irreducibleComponents (α := X)).subset fun A hA => hA.1
        have hsub' : E₀ ⊆ ⋃ A ∈ {A : Set X | A ∈ irreducibleComponents X ∧ ¬ A ⊆ (C.support : Set X)},
            A := fun x hx => by
          obtain ⟨⟨A, hA⟩, hxA⟩ := Set.mem_iUnion.mp (h1 hx)
          exact Set.mem_biUnion hA hxA
        have hbi : ∃ A ∈ {A : Set X | A ∈ irreducibleComponents X ∧ ¬ A ⊆ (C.support : Set X)},
            E₀ ⊆ A := by
          have hcl : ∀ A ∈ {A : Set X | A ∈ irreducibleComponents X ∧ ¬ A ⊆ (C.support : Set X)},
              IsClosed A := fun A hA => isClosed_of_mem_irreducibleComponents A hA.1
          have hfin_ind : ∀ (s : Finset (Set X)), (∀ A ∈ s, IsClosed A) → E₀ ⊆ ⋃ A ∈ s, A →
              ∃ A ∈ s, E₀ ⊆ A := by
            intro s
            induction s using Finset.cons_induction with
            | empty =>
              intro _ hcov
              obtain ⟨x, hx⟩ := hE₀.1.nonempty
              simpa using hcov hx
            | cons a s has ih =>
              intro hcls hcov
              have hcov' : E₀ ⊆ a ∪ (⋃ b ∈ s, b) := by
                simpa [Finset.mem_cons] using hcov
              have h1cl : IsClosed a := hcls a (Finset.mem_cons_self a s)
              have h2cl : IsClosed (⋃ b ∈ s, b) :=
                s.finite_toSet.isClosed_biUnion fun b hb =>
                  hcls b (Finset.mem_cons_of_mem hb)
              rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hE₀.1.isPreirreducible)
                  a (⋃ b ∈ s, b) h1cl h2cl hcov' with ha | hs
              · exact ⟨a, Finset.mem_cons_self a s, ha⟩
              · obtain ⟨b, hbs, hEb⟩ := ih (fun b hb => hcls b (Finset.mem_cons_of_mem hb)) hs
                exact ⟨b, Finset.mem_cons_of_mem hbs, hEb⟩
          obtain ⟨A, hA, hEA⟩ := hfin_ind hfinS.toFinset
            (fun A hA => hcl A (hfinS.mem_toFinset.mp hA))
            (by simpa [Set.Finite.mem_toFinset] using hsub')
          exact ⟨A, hfinS.mem_toFinset.mp hA, hEA⟩
        obtain ⟨A, ⟨hA, hAnC⟩, hEA⟩ := hbi
        have hEq : A = E₀ := (hE₀.2 hA.1 hEA).antisymm hEA
        exact hAnC (hC_supp.symm ▸ hEq.le)
      · exact hvE ((hsub.trans fun x hx => hx.1).antisymm
          (hv.2 hE₀.1 (hsub.trans fun x hx => hx.1)))
    have hSnodes_pos : 1 ≤ S_nodes.ncard :=
      Nat.succ_le_of_lt (Set.ncard_pos hSnodes_fin |>.mpr ⟨q₀_init, hq₀_E₀, hq₀_ns⟩)
    -- Helper: fibre equivalence `c x₁ = c x₂ ↔ x₁ = x₂ ∨ (x₁ ∈ E₀ ∧ x₂ ∈ E₀)`.
    have hc_eq_iff : ∀ x₁ x₂ : X, c x₁ = c x₂ ↔ x₁ = x₂ ∨ (x₁ ∈ E₀ ∧ x₂ ∈ E₀) := by
      intro x₁ x₂
      constructor
      · intro h12
        by_cases h1 : x₁ ∈ E₀
        · right
          refine ⟨h1, ?_⟩
          have hy1 : c x₁ = y₀ := by
            have := Set.mem_image_of_mem c h1
            rw [himg] at this; exact this
          have hy2 : x₂ ∈ c ⁻¹' {y₀} := by change c x₂ = y₀; rw [← h12, hy1]
          rwa [hpre] at hy2
        · left
          have h1U : c x₁ ∈ ({y₀}ᶜ : Set Y) := by
            intro hc1
            exact h1 (hpre ▸ (show x₁ ∈ c ⁻¹' {y₀} from hc1))
          have h2U : c x₂ ∈ ({y₀}ᶜ : Set Y) := h12 ▸ h1U
          let U : Y.Opens := ⟨{y₀}ᶜ, hy₀.isOpen_compl⟩
          let a₁ : (c ⁻¹ᵁ U).toScheme := ⟨x₁, h1U⟩
          let a₂ : (c ⁻¹ᵁ U).toScheme := ⟨x₂, h2U⟩
          have himg12 : (c ∣_ U) a₁ = (c ∣_ U) a₂ := Subtype.ext (by
            simpa [morphismRestrict_base_coe] using h12)
          exact congrArg Subtype.val ((Scheme.homeoOfIso (asIso (c ∣_ U))).injective himg12)
      · rintro (rfl | ⟨h1, h2⟩)
        · rfl
        · exact hE₀sub (Set.mem_image_of_mem c h1) (Set.mem_image_of_mem c h2)
    have hYnodal : Stacks.Curves.HasAtWorstNodalSingularities K Y := by
      have h12 : S_nodes.ncard = 1 ∨ S_nodes.ncard = 2 := by omega
      rcases h12 with hcard1 | hcard2
      · -- Subcase 1: rational tail (`S_nodes = {q₀}`).
        obtain ⟨q₀, hSnodes_eq⟩ := Set.ncard_eq_one.mp hcard1
        have hq₀_cl : IsClosed ({q₀} : Set X) := hSnodes_eq ▸ hSnodes_closed
        have hq₀_memE : q₀ ∈ E₀ := (hSnodes_eq ▸ Set.mem_singleton q₀).1
        obtain ⟨a₀, ha₀⟩ : q₀ ∈ Set.range C.subschemeι := by
          rw [Scheme.IdealSheafData.range_subschemeι, hC_supp]; exact hq₀_memE
        have hI_eq_van : I =
            Scheme.IdealSheafData.vanishingIdeal ⟨{C.subschemeι a₀}, ha₀.symm ▸ hq₀_cl⟩ := by
          have : AlgebraicGeometry.IsIntegral
              (Scheme.IdealSheafData.vanishingIdeal
                ⟨{C.subschemeι a₀}, ha₀.symm ▸ hq₀_cl⟩).subscheme :=
            Stacks.AlgebraicGeometry.isIntegral_subscheme_vanishingIdeal (ha₀.symm ▸ hq₀_cl)
          refine Stacks.AlgebraicGeometry.Scheme.IdealSheafData.eq_of_isReduced_subscheme_of_support_eq
            I _ hI_red inferInstance ?_
          ext x
          change x ∈ (I.support : Set X) ↔ x ∈ ({C.subschemeι a₀} : Set X)
          rw [hI_supp, hSnodes_eq, ha₀]
        have ha₀_cl : IsClosed ({a₀} : Set C.subscheme) := by
          have hpre_eq : C.subschemeι ⁻¹' ({q₀} : Set X) = {a₀} := by
            ext z
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            exact ⟨fun hz => C.subschemeι.isClosedEmbedding.injective (hz.trans ha₀.symm),
              fun hz => hz ▸ ha₀⟩
          rw [← hpre_eq]
          exact hq₀_cl.preimage C.subschemeι.continuous
        have hΓeval_iso : IsIso (C.subscheme.Γevaluation a₀) := by
          have hfin_res :
              let : Algebra K (C.subscheme.residueField a₀) :=
                ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop ≫
                  C.subscheme.Γevaluation a₀).hom.toAlgebra
              Module.Finite K (C.subscheme.residueField a₀) :=
            Stacks.Curves.module_finite_residueField_of_isClosed (C.subschemeι ≫ q) a₀ ha₀_cl
          have hcomp_iso :
              IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop ≫
                C.subscheme.Γevaluation a₀) := by
            let : Algebra K (C.subscheme.residueField a₀) :=
              ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop ≫
                C.subscheme.Γevaluation a₀).hom.toAlgebra
            have : Module.Finite K (C.subscheme.residueField a₀) := hfin_res
            have hbij : Function.Bijective (algebraMap K (C.subscheme.residueField a₀)) :=
              IsAlgClosed.algebraMap_bijective_of_isIntegral
            exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij
          have : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop) :=
            Stacks.AlgebraicGeometry.isIso_globalSections_of_isAlgClosed
              (f := C.subschemeι ≫ q)
          have hassoc : ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop) ≫
              C.subscheme.Γevaluation a₀ =
              (Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop ≫
                C.subscheme.Γevaluation a₀ := Category.assoc _ _ _
          have : IsIso (((Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop) ≫
              C.subscheme.Γevaluation a₀) := hassoc ▸ hcomp_iso
          exact IsIso.of_isIso_comp_left ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop)
            (C.subscheme.Γevaluation a₀)
        have hTail : Stacks.AlgebraicGeometry.IsRationalTail K X C :=
          (Stacks.AlgebraicGeometry.isRationalTail_iff K X C).mpr
            ⟨hC_int, hC_supp.symm ▸ hE₀, hComp_ne, a₀, ha₀.symm ▸ hq₀_cl, hI_eq_van,
              hΓeval_iso, hC_genus⟩
        let c₀ : X ⟶ Stacks.AlgebraicGeometry.complementaryCurve C :=
          Stacks.Curves.canonicalContraction K X hXdim hXnodal C hTail
        have hc₀_tail : Stacks.AlgebraicGeometry.IsContractionOfRationalTail hTail c₀ :=
          Stacks.Curves.isContractionOfRationalTail_canonicalContraction K X hXdim hXnodal C hTail
        let p₀ : Stacks.AlgebraicGeometry.complementaryCurve C ⟶ Spec (.of K) :=
          Stacks.AlgebraicGeometry.complementaryCurveι C ≫ q
        have hc₀_over : c₀ ≫ p₀ = q := by
          have hbot := Stacks.Curves.tail_inf_complementaryCurveIdeal_eq_bot K X hXdim hXnodal C hTail
          have h1 : Stacks.AlgebraicGeometry.complementaryCurveι C ≫ (c₀ ≫ p₀) =
              Stacks.AlgebraicGeometry.complementaryCurveι C ≫ q := by
            rw [← Category.assoc, hc₀_tail.1, Category.id_comp]
          have h2 : C.subschemeι ≫ (c₀ ≫ p₀) = C.subschemeι ≫ q := by
            obtain ⟨pt, hpt_fac, hpt_tail⟩ := hc₀_tail.2
            rw [← Category.assoc, hpt_tail, Category.assoc, show pt ≫ p₀ =
              (pt ≫ Stacks.AlgebraicGeometry.complementaryCurveι C) ≫ q from
                (Category.assoc _ _ _).symm, hpt_fac]
            have : IsIso (C.subscheme.Γevaluation hTail.attachingPoint) :=
              hTail.isIso_Γevaluation_attachingPoint
            have hcan : Stacks.AlgebraicGeometry.canonicalMapToAttachingPoint hTail ≫
                C.subscheme.fromSpecResidueField hTail.attachingPoint ≫ C.subschemeι ≫ q =
                C.subschemeι ≫ q := by
              have hcomp_eq : C.subscheme.fromSpecResidueField hTail.attachingPoint ≫
                  (C.subschemeι ≫ q) =
                  Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop ≫
                    C.subscheme.Γevaluation hTail.attachingPoint) :=
                Stacks.AlgebraicGeometry.fromSpecResidueField_comp hTail.attachingPoint _
              refine ext_of_isAffine ?_
              have hcan_app : (Stacks.AlgebraicGeometry.canonicalMapToAttachingPoint hTail).appTop =
                  (Scheme.ΓSpecIso (C.subscheme.residueField hTail.attachingPoint)).hom ≫
                    inv (C.subscheme.Γevaluation hTail.attachingPoint) := by
                change (C.subscheme.toSpecΓ ≫
                  Spec.map (inv (C.subscheme.Γevaluation hTail.attachingPoint))).appTop = _
                rw [Scheme.Hom.comp_appTop, Spec.map_appTop, Scheme.toSpecΓ_appTop]
                simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
              rw [Scheme.Hom.comp_appTop, hcomp_eq, Spec.map_appTop, hcan_app]
              simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id, Category.comp_id,
                Iso.hom_inv_id_assoc]
            simpa only [Category.assoc] using hcan
          exact (Stacks.AlgebraicGeometry.Scheme.IdealSheafData.existsUnique_hom_of_inf_eq_bot
            hbot (C.subschemeι ≫ q) (Stacks.AlgebraicGeometry.complementaryCurveι C ≫ q)
            (by rw [← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι,
              ← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι])).unique
            ⟨h2, h1⟩ ⟨rfl, rfl⟩
        have : IsProper p₀ := inferInstance
        have : IsProper (c₀ ≫ p₀) := by rw [hc₀_over]; infer_instance
        have : IsProper c₀ := IsProper.of_comp c₀ p₀
        have : Surjective c₀ := ⟨fun z => ⟨Stacks.AlgebraicGeometry.complementaryCurveι C z, by
          rw [← Scheme.Hom.comp_apply, hc₀_tail.1]; rfl⟩⟩
        have hc₀_app : ∀ U, IsIso (c₀.app U) :=
          Stacks.Curves.isIso_app_of_isContractionOfRationalTail hTail hc₀_tail
        -- Show `c₀ x₁ = c₀ x₂ ↔ x₁ = x₂ ∨ (x₁ ∈ E₀ ∧ x₂ ∈ E₀)`.
        have hc₀_eq_iff : ∀ x₁ x₂ : X, c₀ x₁ = c₀ x₂ ↔ x₁ = x₂ ∨ (x₁ ∈ E₀ ∧ x₂ ∈ E₀) := by
          have hcomp_cov : ∀ x : X, x ∉ E₀ →
              x ∈ Set.range (Stacks.AlgebraicGeometry.complementaryCurveι C) := by
            intro x hx
            obtain ⟨v, hv, hxv⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
              isIrreducible_singleton
            have hxv' : x ∈ v := hxv (Set.mem_singleton x)
            have hvne : v ≠ E₀ := fun h => hx (h ▸ hxv')
            rw [Scheme.IdealSheafData.range_subschemeι, hComp_supp]
            exact Set.mem_iUnion.mpr ⟨⟨v, hv, fun hsub => by
              rw [hC_supp] at hsub
              exact hvne (hsub.antisymm (hv.2 hE₀.1 hsub))⟩, hxv'⟩
          have hq₀_comp : q₀ ∈ Set.range (Stacks.AlgebraicGeometry.complementaryCurveι C) := by
            have hq₀_I : q₀ ∈ (I.support : Set X) := by
              rw [hI_supp, hSnodes_eq]; exact Set.mem_singleton q₀
            have h1 : (I.support : Set X) =
                (C.support : Set X) ∩
                  ((Stacks.AlgebraicGeometry.complementaryCurveIdeal C).support : Set X) := by
              rw [hI_def, Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal,
                Scheme.IdealSheafData.support_sup]; rfl
            rw [Scheme.IdealSheafData.range_subschemeι]
            exact (h1 ▸ hq₀_I).2
          obtain ⟨z₀, hz₀⟩ := hq₀_comp
          have hc₀_E₀ : ∀ x ∈ E₀, c₀ x = z₀ := by
            intro x hx
            obtain ⟨a, rfl⟩ : x ∈ Set.range C.subschemeι := by
              rw [Scheme.IdealSheafData.range_subschemeι, hC_supp]; exact hx
            have hconst := Stacks.Curves.base_const_of_isContractionOfRationalTail hc₀_tail a a₀
            change c₀ (C.subschemeι a) = z₀
            rw [show c₀ (C.subschemeι a) = (C.subschemeι ≫ c₀).base a from rfl, hconst]
            change c₀ (C.subschemeι a₀) = z₀
            rw [ha₀, ← hz₀, ← Scheme.Hom.comp_apply, hc₀_tail.1]
            rfl
          intro x₁ x₂
          constructor
          · intro h12
            by_cases h1 : x₁ ∈ E₀
            · by_cases h2 : x₂ ∈ E₀
              · exact Or.inr ⟨h1, h2⟩
              · obtain ⟨w₂, rfl⟩ := hcomp_cov x₂ h2
                have hw₂ : c₀ (Stacks.AlgebraicGeometry.complementaryCurveι C w₂) = w₂ := by
                  rw [← Scheme.Hom.comp_apply, hc₀_tail.1]; rfl
                have hEqw : w₂ = z₀ := hw₂.symm.trans (h12.symm.trans (hc₀_E₀ x₁ h1))
                exfalso
                exact h2 (hEqw.symm ▸ hz₀.symm ▸ hq₀_memE)
            · obtain ⟨w₁, rfl⟩ := hcomp_cov x₁ h1
              have hw₁ : c₀ (Stacks.AlgebraicGeometry.complementaryCurveι C w₁) = w₁ := by
                rw [← Scheme.Hom.comp_apply, hc₀_tail.1]; rfl
              by_cases h2 : x₂ ∈ E₀
              · have hEqw : w₁ = z₀ := hw₁.symm.trans (h12.trans (hc₀_E₀ x₂ h2))
                exfalso
                exact h1 (hEqw.symm ▸ hz₀.symm ▸ hq₀_memE)
              · obtain ⟨w₂, rfl⟩ := hcomp_cov x₂ h2
                have hw₂ : c₀ (Stacks.AlgebraicGeometry.complementaryCurveι C w₂) = w₂ := by
                  rw [← Scheme.Hom.comp_apply, hc₀_tail.1]; rfl
                left
                exact congrArg _ (hw₁.symm.trans (h12.trans hw₂))
          · rintro (rfl | ⟨h1, h2⟩)
            · rfl
            · rw [hc₀_E₀ x₁ h1, hc₀_E₀ x₂ h2]
        obtain ⟨⟨e, he_comp, -⟩, hcancel, -⟩ := schemeIsoOfMutualFactorsThrough c c₀ hcapp hc₀_app
          (fun x₁ x₂ h => (hc₀_eq_iff x₁ x₂).mpr ((hc_eq_iff x₁ x₂).mp h))
          (fun x₁ x₂ h => (hc_eq_iff x₁ x₂).mpr ((hc₀_eq_iff x₁ x₂).mp h))
        have he_over : e.hom ≫ p₀ = p := hcancel (by rw [← Category.assoc, he_comp, hc₀_over, hc])
        have hcomp_nodal :
            letI : (Stacks.AlgebraicGeometry.complementaryCurve C).Over (Spec (.of K)) := ⟨p₀⟩
            Stacks.Curves.HasAtWorstNodalSingularities K
              (Stacks.AlgebraicGeometry.complementaryCurve C) :=
          Stacks.Curves.hasAtWorstNodalSingularities_complementaryCurve_of_attachingPoint
            K X hXdim hXnodal C hTail fun y _ hy =>
              Or.inl (Stacks.Curves.smoothAt_complementaryCurve_attachingPoint K X hXdim hXnodal
                C hTail y hy)
        have hcomp_dim : topologicalKrullDim (Stacks.AlgebraicGeometry.complementaryCurve C) = 1 := by
          have hYdim : topologicalKrullDim Y = 1 := by
            have hYloc : ∀ y : Y, Stacks.topologicalKrullDimAt Y y = (1 : WithBot ℕ∞) :=
              (Stacks.Curves.forall_topologicalKrullDimAt_eq_iff_forall_irreducibleComponents K p 1).mpr
                hYcomp
            have hloc : ∀ y : Y, Stacks.TopologicalSpace.localKrullDim Y y = (1 : WithBot ℕ∞) :=
              fun y => by
                simpa only [← Stacks.TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim] using
                  hYloc y
            have : Nonempty Y := ⟨y₀⟩
            rw [Stacks.TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
            simp [hloc]
          rw [← hYdim]
          exact (IsHomeomorph.topologicalKrullDim_eq _
            (Scheme.homeoOfIso e).isHomeomorph).symm
        exact Stacks.Curves.hasAtWorstNodalSingularities_of_isIso p₀ p hcomp_dim e.hom (𝟙 _)
          (by simp [he_over]) hcomp_nodal
      · -- Subcase 2: rational bridge (`S_nodes.ncard = 2`).
        have : Finite I.subscheme := by
          have := hSnodes_fin.fintype
          have : Finite (I.support : Set X) := by
            rw [hI_supp]; exact Finite.of_fintype _
          exact (Stacks.Chow.subschemeHomeoSupport I).toEquiv.finite_iff.mpr inferInstance
        have hpt_closed : ∀ a : I.subscheme, IsClosed ({a} : Set I.subscheme) := by
          intro a
          have hxI : I.subschemeι a ∈ S_nodes := by
            rw [← hI_supp, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨a, rfl⟩
          have hxcl : IsClosed ({I.subschemeι a} : Set X) := by
            by_contra hnot
            let T : IrreducibleCloseds X :=
              ⟨closure {I.subschemeι a}, isIrreducible_singleton.closure, isClosed_closure⟩
            have hnotmin : ¬ IsMin T := by
              intro hmin
              apply hnot
              have hne : ∃ w ∈ closure ({I.subschemeι a} : Set X), w ≠ I.subschemeι a := by
                by_contra h
                push Not at h
                have heq : closure ({I.subschemeι a} : Set X) = {I.subschemeι a} :=
                  Set.Subset.antisymm (fun w hw => h w hw) subset_closure
                exact hnot (heq ▸ isClosed_closure)
              obtain ⟨w, hw, hwx⟩ := hne
              let W : IrreducibleCloseds X :=
                ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
              have hWT : W ≤ T := closure_minimal (Set.singleton_subset_iff.mpr hw) isClosed_closure
              have hTW : T ≤ W := hmin hWT
              exact (hwx (Specializes.antisymm (specializes_iff_mem_closure.mpr hw)
                (specializes_iff_mem_closure.mpr
                  (hTW (subset_closure (Set.mem_singleton (I.subschemeι a)))))).eq.symm).elim
            have hmax : IsMax T := ((Order.krullDim_le_one_iff.1 hXdim_le) T).resolve_left hnotmin
            let V : IrreducibleCloseds X := ⟨E₀, hE₀.1, hE₀closed⟩
            have hTV : T ≤ V := closure_minimal (Set.singleton_subset_iff.mpr hxI.1) hE₀closed
            have hVT : V ≤ T := hmax hTV
            have hEsub : E₀ ⊆ S_nodes :=
              Set.Subset.trans hVT
                (closure_minimal (Set.singleton_subset_iff.mpr hxI) hSnodes_closed)
            -- `E₀` is infinite (dim 1), contradicting `S_nodes.Finite`!
            obtain ⟨W, -, hWinf, -, hWE₀, -⟩ :=
              Stack.exists_infinite_open_subset_irreducibleComponent q hE₀
                (T := (∅ : Set X)) isClosed_empty Set.finite_empty
            exact (hWinf.mono (hWE₀.trans hEsub)) hSnodes_fin
          have hpre_eq : I.subschemeι ⁻¹' ({I.subschemeι a} : Set X) = {a} := by
            ext b
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            exact ⟨fun hb => I.subschemeι.isClosedEmbedding.injective hb, fun hb => hb ▸ rfl⟩
          rw [← hpre_eq]
          exact hxcl.preimage I.subschemeι.continuous
        have : DiscreteTopology I.subscheme :=
          DiscreteTopology.of_finite_of_isClosed_singleton hpt_closed
        have hcard_cc : Nat.card (_root_.ConnectedComponents I.subscheme) = 2 := by
          have hbij : Function.Bijective (_root_.ConnectedComponents.mk :
              I.subscheme → _root_.ConnectedComponents I.subscheme) := by
            refine ⟨fun a b hab => ?_, _root_.ConnectedComponents.surjective_coe⟩
            have h := _root_.ConnectedComponents.coe_eq_coe.mp hab
            rw [connectedComponent_eq_singleton, connectedComponent_eq_singleton] at h
            exact Set.singleton_eq_singleton_iff.mp h
          rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
          have heq_card : Nat.card I.subscheme = Nat.card (I.support : Set X) :=
            Nat.card_congr (Stacks.Chow.subschemeHomeoSupport I).toEquiv
          rw [heq_card, hI_supp, Nat.card_coe_set_eq, hcard2]
        have : GeometricallyReduced (I.subschemeι ≫ q) :=
          Stacks.AlgebraicGeometry.geometricallyReduced_of_isReduced (I.subschemeι ≫ q)
        have : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop) :=
          Stacks.AlgebraicGeometry.isIso_globalSections_of_isAlgClosed (f := C.subschemeι ≫ q)
        have hfinrank2 :
            let : Algebra K Γ(I.subscheme, ⊤) :=
              ((Scheme.ΓSpecIso (.of K)).inv ≫
                (Scheme.IdealSheafData.inclusion (le_sup_left : C ≤ I) ≫
                  (C.subschemeι ≫ q)).appTop).hom.toAlgebra
            Module.finrank K Γ(I.subscheme, ⊤) = 2 := by
          have hfac : Scheme.IdealSheafData.inclusion (le_sup_left : C ≤ I) ≫
              (C.subschemeι ≫ q) = I.subschemeι ≫ q := by
            rw [← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
          rw [hfac]
          exact (Stacks.AlgebraicGeometry.finrank_structureSheafCohomology_zero_eq_finrank_globalSections
              K (I.subschemeι ≫ q)).symm.trans
            ((Stacks.AlgebraicGeometry.ProperSectionsGeom.finrank_structureSheafCohomology_zero_eq_card_connectedComponents
              K (I.subschemeι ≫ q)).trans hcard_cc)
        have hBridge : Stacks.AlgebraicGeometry.IsRationalBridge K X C :=
          Stacks.AlgebraicGeometry.isRationalBridge_of_finrank_globalSections_intersection_eq_two
            hXdim_le C hC_dim hComp_ne K (C.subschemeι ≫ q)
            (by
              have : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := by ext x; rfl
              rw [this, Spec.map_id, Category.comp_id]; rfl)
            hfinrank2 hC_genus
        set s := Stacks.Curves.bridgePushoutSituation hXdim hXnodal hBridge with hs_def
        obtain ⟨c₀, hc₀⟩ := Stacks.Curves.exists_contraction_pushoutScheme_bridge hXdim hXnodal hBridge
        obtain ⟨p₀, hc₀_over, hp₀_prop, hdimY₀, -⟩ :=
          Stacks.Curves.exists_isProper_structureMorphism_contraction_bridge hXdim hXnodal hc₀
        have : IsProper p₀ := hp₀_prop
        have : IsProper (c₀ ≫ p₀) := by rw [hc₀_over]; infer_instance
        have : IsProper c₀ := IsProper.of_comp c₀ p₀
        have hc₀_app : ∀ U, IsIso (c₀.app U) := by
          intro U
          have : IsIso (Stacks.AlgebraicGeometry.structureSheafToPushforward c₀) :=
            (Stacks.Curves.isIso_structureSheafToPushforward_and_isZero_rightDerived_one_contraction_bridge
              K X hXdim hXnodal C hBridge c₀ hc₀).1
          have h1 : IsIso ((Stacks.AlgebraicGeometry.structureSheafToPushforward c₀).app U) :=
            inferInstance
          have : IsIso ((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).map
              (c₀.app U)) := by
            rw [← Stacks.AlgebraicGeometry.structureSheafToPushforward_app]
            exact h1
          exact isIso_of_reflects_iso (c₀.app U)
            (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        have : Surjective c₀ := ⟨fun y =>
          (Stacks.AlgebraicGeometry.Scheme.Hom.isConnected_preimage_singleton_of_isIso_app
            c₀ hc₀_app y).nonempty⟩
        -- Show `c₀ x₁ = c₀ x₂ ↔ x₁ = x₂ ∨ (x₁ ∈ E₀ ∧ x₂ ∈ E₀)`.
        obtain ⟨e₀, he₀_inl, he₀_over⟩ :=
          Stacks.Curves.exists_iso_pushoutScheme_of_isContractionOfRationalBridge hXdim hXnodal hc₀
            hc₀_over
        have hc₀_eq_iff : ∀ x₁ x₂ : X, c₀ x₁ = c₀ x₂ ↔ x₁ = x₂ ∨ (x₁ ∈ E₀ ∧ x₂ ∈ E₀) := by
          obtain ⟨-, a, b, hpo, hac, hbc⟩ := id hc₀
          let eSpec : Spec Γ(C.subscheme, ⊤) ≅ Spec (.of K) :=
            Scheme.Spec.mapIso
              (asIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.subschemeι ≫ q).appTop)).op
          have hsubΓ : Subsingleton ↥(Spec Γ(C.subscheme, ⊤)) :=
            (Scheme.homeoOfIso eSpec).toEquiv.subsingleton
          have hneΓ : Nonempty ↥(Spec Γ(C.subscheme, ⊤)) :=
            ⟨eSpec.inv (IsLocalRing.closedPoint K)⟩
          obtain ⟨pY_spec⟩ := hneΓ
          let pY : s.Y := pY_spec
          have hpY_eq : ∀ u : s.Y, u = pY := fun u => hsubΓ.elim u pY_spec
          let z₀ : Stacks.AlgebraicGeometry.pushoutScheme s :=
            Stacks.AlgebraicGeometry.pushoutInr s pY
          have hz₀_range : Set.range (Stacks.AlgebraicGeometry.pushoutInr s) = {z₀} := by
            ext w
            simp only [Set.mem_range, Set.mem_singleton_iff]
            exact ⟨fun ⟨u, hu⟩ => by rw [← hu, hpY_eq u], fun hw => ⟨pY, hw.symm⟩⟩
          have hz₀_cl : IsClosed ({z₀} : Set (Stacks.AlgebraicGeometry.pushoutScheme s)) := by
            rw [← hz₀_range]
            exact (Stacks.AlgebraicGeometry.pushoutInr s).isClosedEmbedding.isClosed_range
          let V₀ : (Stacks.AlgebraicGeometry.pushoutScheme s).Opens := ⟨{z₀}ᶜ, hz₀_cl.isOpen_compl⟩
          have hV₀_inr : Stacks.AlgebraicGeometry.pushoutInr s ⁻¹ᵁ V₀ = ⊥ := by
            ext u
            change Stacks.AlgebraicGeometry.pushoutInr s u ∈ ({z₀}ᶜ : Set _) ↔ False
            simp [hpY_eq u, z₀]
          have : IsIso (Stacks.AlgebraicGeometry.pushoutInl s ∣_ V₀) :=
            Stacks.AlgebraicGeometry.pushoutInl_isIso_morphismRestrict s V₀ hV₀_inr
          have h_inl_e : ∀ w : Stacks.AlgebraicGeometry.complementaryCurve C,
              e₀.hom (Stacks.AlgebraicGeometry.pushoutInl s w) =
                c₀ (Stacks.AlgebraicGeometry.complementaryCurveι C w) := fun w => by
            have h := congrArg (fun φ : Stacks.AlgebraicGeometry.complementaryCurve C ⟶ _ => φ w)
              he₀_inl
            exact h
          have hcomp_cov : ∀ x : X, x ∉ E₀ →
              x ∈ Set.range (Stacks.AlgebraicGeometry.complementaryCurveι C) := by
            intro x hx
            obtain ⟨v, hv, hxv⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
              isIrreducible_singleton
            have hxv' : x ∈ v := hxv (Set.mem_singleton x)
            have hvne : v ≠ E₀ := fun h => hx (h ▸ hxv')
            rw [Scheme.IdealSheafData.range_subschemeι, hComp_supp]
            exact Set.mem_iUnion.mpr ⟨⟨v, hv, fun hsub => by
              rw [hC_supp] at hsub
              exact hvne (hsub.antisymm (hv.2 hE₀.1 hsub))⟩, hxv'⟩
          have hc₀_E₀_const : ∀ x₁ ∈ E₀, ∀ x₂ ∈ E₀, c₀ x₁ = c₀ x₂ := by
            intro x₁ h1 x₂ h2
            obtain ⟨a₁, rfl⟩ : x₁ ∈ Set.range C.subschemeι := by
              rw [Scheme.IdealSheafData.range_subschemeι, hC_supp]; exact h1
            obtain ⟨a₂, rfl⟩ : x₂ ∈ Set.range C.subschemeι := by
              rw [Scheme.IdealSheafData.range_subschemeι, hC_supp]; exact h2
            rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hbc,
              Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
              hsubΓ.elim (C.subscheme.toSpecΓ a₁) (C.subscheme.toSpecΓ a₂)]
          have hinl_pre : ∀ w : Stacks.AlgebraicGeometry.complementaryCurve C,
              Stacks.AlgebraicGeometry.pushoutInl s w = z₀ ↔
                (Stacks.AlgebraicGeometry.complementaryCurveι C) w ∈ E₀ := by
            intro w
            constructor
            · intro hw
              have hpb_sq := Stacks.AlgebraicGeometry.pushoutSquare_isPullback s
              let epb := hpb_sq.isoPullback
              obtain ⟨u, hu1, hu2⟩ := Scheme.Pullback.exists_preimage_pullback
                (f := Stacks.AlgebraicGeometry.pushoutInl s)
                (g := Stacks.AlgebraicGeometry.pushoutInr s) w pY hw
              have hwi : s.i (epb.inv u) = w := by
                rw [← Scheme.Hom.comp_apply, hpb_sq.isoPullback_inv_fst, hu1]
              rw [← hwi]
              have hmem : (Stacks.AlgebraicGeometry.complementaryCurveι C) (s.i (epb.inv u)) =
                  I.subschemeι (epb.inv u) := by
                have h := congrArg (fun φ : I.subscheme ⟶ X => φ (epb.inv u))
                  (Scheme.IdealSheafData.inclusion_subschemeι
                    (le_sup_right : Stacks.AlgebraicGeometry.complementaryCurveIdeal C ≤ I))
                exact h
              rw [hmem]
              have hI_mem : I.subschemeι (epb.inv u) ∈ (I.support : Set X) := by
                rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨epb.inv u, rfl⟩
              exact (hI_supp ▸ hI_mem).1
            · intro hwE
              have hwI : (Stacks.AlgebraicGeometry.complementaryCurveι C) w ∈ (I.support : Set X) := by
                have h1 : (I.support : Set X) =
                    (C.support : Set X) ∩
                      ((Stacks.AlgebraicGeometry.complementaryCurveIdeal C).support : Set X) := by
                  rw [hI_def, Stacks.AlgebraicGeometry.intersectionWithComplementaryCurveIdeal,
                    Scheme.IdealSheafData.support_sup]; rfl
                rw [h1, hC_supp]
                exact ⟨hwE, by rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨w, rfl⟩⟩
              obtain ⟨z, hz⟩ : (Stacks.AlgebraicGeometry.complementaryCurveι C) w ∈
                  Set.range I.subschemeι := by
                rw [Scheme.IdealSheafData.range_subschemeι]; exact hwI
              have hsi_eq : s.i z = w := by
                apply (Stacks.AlgebraicGeometry.complementaryCurveι C).isClosedEmbedding.injective
                have h := congrArg (fun φ : I.subscheme ⟶ X => φ z)
                  (Scheme.IdealSheafData.inclusion_subschemeι
                    (le_sup_right : Stacks.AlgebraicGeometry.complementaryCurveIdeal C ≤ I))
                exact h.trans hz
              have hwsq : Stacks.AlgebraicGeometry.pushoutInl s (s.i z) =
                  Stacks.AlgebraicGeometry.pushoutInr s (s.j z) :=
                congrArg (fun φ : s.Z ⟶ Stacks.AlgebraicGeometry.pushoutScheme s => φ z)
                  (Stacks.AlgebraicGeometry.pushoutAlongClosedImmersionAndIntegral s).isPushout.w
              rw [← hsi_eq, hwsq, hpY_eq (s.j z)]
          have hz₀_img : e₀.hom z₀ = c₀ q₀_init := by
            have hq₀_comp : q₀_init ∈
                Set.range (Stacks.AlgebraicGeometry.complementaryCurveι C) := by
              rw [Scheme.IdealSheafData.range_subschemeι, hComp_supp]
              exact Set.mem_iUnion.mpr ⟨⟨D₀, hD₀, fun hsub => by
                rw [hC_supp] at hsub
                exact hD₀ne (hsub.antisymm (hD₀.2 hE₀.1 hsub))⟩, hq₀_D₀⟩
            obtain ⟨w₀, hw₀⟩ := hq₀_comp
            have hw₀_z₀ : Stacks.AlgebraicGeometry.pushoutInl s w₀ = z₀ :=
              (hinl_pre w₀).mpr (hw₀.symm ▸ hq₀_E₀)
            rw [← hw₀_z₀, h_inl_e w₀, hw₀]
          intro x₁ x₂
          constructor
          · intro h12
            by_cases h1 : x₁ ∈ E₀
            · by_cases h2 : x₂ ∈ E₀
              · exact Or.inr ⟨h1, h2⟩
              · obtain ⟨w₂, rfl⟩ := hcomp_cov x₂ h2
                have hEq : Stacks.AlgebraicGeometry.pushoutInl s w₂ = z₀ :=
                  (Scheme.homeoOfIso e₀).injective
                    ((h_inl_e w₂).trans (h12.symm.trans ((hc₀_E₀_const x₁ h1 q₀_init hq₀_E₀).trans
                      hz₀_img.symm)))
                exact (h2 ((hinl_pre w₂).mp hEq)).elim
            · obtain ⟨w₁, rfl⟩ := hcomp_cov x₁ h1
              by_cases h2 : x₂ ∈ E₀
              · have hEq : Stacks.AlgebraicGeometry.pushoutInl s w₁ = z₀ :=
                  (Scheme.homeoOfIso e₀).injective
                    ((h_inl_e w₁).trans (h12.trans ((hc₀_E₀_const x₂ h2 q₀_init hq₀_E₀).trans
                      hz₀_img.symm)))
                exact (h1 ((hinl_pre w₁).mp hEq)).elim
              · obtain ⟨w₂, rfl⟩ := hcomp_cov x₂ h2
                have hinl_eq : Stacks.AlgebraicGeometry.pushoutInl s w₁ =
                    Stacks.AlgebraicGeometry.pushoutInl s w₂ :=
                  (Scheme.homeoOfIso e₀).injective
                    ((h_inl_e w₁).trans (h12.trans (h_inl_e w₂).symm))
                have hw₁V : Stacks.AlgebraicGeometry.pushoutInl s w₁ ∈ V₀ := fun heq =>
                  h1 ((hinl_pre w₁).mp heq)
                have hw₂V : Stacks.AlgebraicGeometry.pushoutInl s w₂ ∈ V₀ := hinl_eq ▸ hw₁V
                let a₁ : (Stacks.AlgebraicGeometry.pushoutInl s ⁻¹ᵁ V₀).toScheme := ⟨w₁, hw₁V⟩
                let a₂ : (Stacks.AlgebraicGeometry.pushoutInl s ⁻¹ᵁ V₀).toScheme := ⟨w₂, hw₂V⟩
                have ha_eq : (Stacks.AlgebraicGeometry.pushoutInl s ∣_ V₀) a₁ =
                    (Stacks.AlgebraicGeometry.pushoutInl s ∣_ V₀) a₂ :=
                  Subtype.ext (by simpa [morphismRestrict_base_coe] using hinl_eq)
                have hw_eq : w₁ = w₂ := congrArg Subtype.val
                  ((Scheme.homeoOfIso (asIso (Stacks.AlgebraicGeometry.pushoutInl s ∣_ V₀))).injective
                    ha_eq)
                exact Or.inl (congrArg _ hw_eq)
          · rintro (rfl | ⟨h1, h2⟩)
            · rfl
            · exact hc₀_E₀_const x₁ h1 x₂ h2
        obtain ⟨⟨e, he_comp, -⟩, hcancel, -⟩ := schemeIsoOfMutualFactorsThrough c c₀ hcapp hc₀_app
          (fun x₁ x₂ h => (hc₀_eq_iff x₁ x₂).mpr ((hc_eq_iff x₁ x₂).mp h))
          (fun x₁ x₂ h => (hc_eq_iff x₁ x₂).mpr ((hc₀_eq_iff x₁ x₂).mp h))
        have he_over : e.hom ≫ p₀ = p :=
          hcancel (by rw [← Category.assoc, he_comp, hc₀_over, hc]; rfl)
        have hY₀nodal :
            letI : (Stacks.AlgebraicGeometry.pushoutScheme s).Over (Spec (.of K)) := ⟨p₀⟩
            Stacks.Curves.HasAtWorstNodalSingularities K
              (Stacks.AlgebraicGeometry.pushoutScheme s) :=
          Stacks.Curves.hasAtWorstNodalSingularities_of_isContractionOfRationalBridge
            hXdim hXnodal hc₀ hc₀_over
        exact Stacks.Curves.hasAtWorstNodalSingularities_of_isIso p₀ p hdimY₀ e.hom (𝟙 _)
          (by simp [he_over]) hY₀nodal
    exact ⟨hYnodal, hYequi, hYcomp⟩

/-- A proper, flat, locally finitely presented family `p : Y ⟶ S` receiving a surjection `c` from
a genus-zero prestable family `π : C ⟶ S`, which stays an isomorphism on sections after every base
change and on each geometric fibre contracts either no component or a unique component with `1` or
`2` nodes, is itself a prestable family of curves. -/
theorem prestableFamily_of_contraction {C Y S : Scheme.{u}} (π : C ⟶ S) [PrestableFamily π]
    (hgenus : Stack.GenusZero π) (p : Y ⟶ S) (c : C ⟶ Y) (hc : c ≫ p = π)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] [Surjective c]
    (hcapp : ∀ {T : Scheme.{u}} (g : T ⟶ S) (W : (pullback p g).Opens),
      IsIso ((pullback.map π g p g c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)).app W))
    (hdich : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      let cs := pullback.map π s p s c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)
      (∀ v ∈ irreducibleComponents ↥(pullback π s), ¬ (cs '' v).Subsingleton) ∨
      (∃ E₀ ∈ irreducibleComponents ↥(pullback π s), (cs '' E₀).Subsingleton ∧
        (∀ v ∈ irreducibleComponents ↥(pullback π s), v ≠ E₀ → ¬ (cs '' v).Subsingleton) ∧
        (∃ x ∈ E₀, x ∉ (pullback.snd π s).smoothLocus) ∧
        ({x : ↥(pullback π s) | x ∈ E₀ ∧ x ∉ (pullback.snd π s).smoothLocus}.ncard ≤ 2))) :
    PrestableFamily p := by
  have : GeometricallyConnected (c ≫ p) := by rw [hc]; infer_instance
  have : GeometricallyConnected p := GeometricallyConnected.of_comp_surjective c p
  have haw : AtWorstNodalOfRelativeDimensionOne p := by
    rw [TauCeti.AlgebraicGeometry.atWorstNodalOfRelativeDimensionOne_iff_flat_and_fiberToSpecResidueField]
    refine ⟨inferInstance, inferInstance, fun s => ?_⟩
    rw [Stack.atWorstNodal_spec_iff]
    let k : Type u := S.residueField s
    let K : Type u := AlgebraicClosure k
    let g : Spec (.of K) ⟶ Spec (S.residueField s) :=
      Spec.map (CommRingCat.ofHom (algebraMap k K))
    have : Flat g := by
      change Flat (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      rw [AlgebraicGeometry.Flat.SpecMap_iff]
      exact RingHom.flat_algebraMap_iff.mpr inferInstance
    have : Surjective g := ⟨fun y => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
    have : QuasiCompact g := inferInstance
    refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
      (P := @Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne.{u})
      (K := Scheme.fpqcPrecoverage)
      (AlgebraicGeometry.Scheme.Hom.singleton_mem_fpqcPrecoverage g) ?_
    intro U g' _ hg'
    cases hg'
    let t : Spec (.of K) ⟶ S := g ≫ S.fromSpecResidueField s
    -- Identify `pullback (p.fiberToSpecResidueField s) g` with `pullback p t`.
    have hpb1 : IsPullback (pullback.fst (p.fiberToSpecResidueField s) g ≫ p.fiberι s)
        (pullback.snd (p.fiberToSpecResidueField s) g) p t :=
      (IsPullback.of_hasPullback (p.fiberToSpecResidueField s) g).paste_horiz
        (IsPullback.of_hasPullback p (S.fromSpecResidueField s))
    let e : pullback (p.fiberToSpecResidueField s) g ≅ pullback p t := hpb1.isoPullback
    have he_snd : e.hom ≫ pullback.snd p t = pullback.snd (p.fiberToSpecResidueField s) g :=
      hpb1.isoPullback_hom_snd
    have hnodal_t : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne
        (pullback.snd p t) := by
      set ct := pullback.map π t p t c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp) with hct
      have hct_snd : ct ≫ pullback.snd p t = pullback.snd π t := by simp [hct]
      exact isAtWorstNodalOfRelativeDimensionOne_contraction_fibre K (pullback.snd π t)
        (Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π t) hgenus)
        (pullback.snd p t) ct hct_snd (hcapp t) (hdich K t)
    have : MorphismProperty.RespectsIso
        (@Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [← he_snd]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne.{u}) e.hom
      (pullback.snd p t)).mpr hnodal_t
  exact ⟨haw⟩

/-- Given a genus-zero prestable map `F` with `n + 1` markings and a contraction `(Y, p, c)` over
`S` (proper, flat, locally finitely presented, surjective, an isomorphism on sections after every
base change) whose contracted components on each geometric fibre are precisely the contracted
components containing the last marking and having three special points (and never the entire
fibre), `p` is a prestable family and `c` satisfies all geometric-fibre clauses of a forgotten-mark
contraction. -/
theorem contraction_forgotten_mark_fibre_properties {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (hgenus : Stack.GenusZero F.curve.toBase)
    {Y : Scheme.{u}} (p : Y ⟶ S) (c : F.curve.total ⟶ Y) (hc : c ≫ p = F.curve.toBase)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] [Surjective c]
    (hcapp : ∀ {T : Scheme.{u}} (g : T ⟶ S) (W : (pullback p g).Opens),
      IsIso ((pullback.map F.curve.toBase g p g c (𝟙 _) (𝟙 _)
        (by simpa using hc.symm) (by simp)).app W))
    (hchar : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (v : Set ↥(F.pullback t).curve.total) (hv : v ∈ irreducibleComponents ↥(F.pullback t).curve.total),
      ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
          (by simpa using hc.symm) (by simp)) '' v).Subsingleton ↔
        ((F.pullback t).IsContractedComponent v ∧
          {(F.pullback t).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v ∧
          specialPointCount (F.pullback t).curve hv.1.genericPoint = 3))
    (hnotall : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (v : Set ↥(F.pullback t).curve.total), v ∈ irreducibleComponents ↥(F.pullback t).curve.total →
      ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
          (by simpa using hc.symm) (by simp)) '' v).Subsingleton →
        ∃ w ∈ irreducibleComponents ↥(F.pullback t).curve.total, w ≠ v) :
    PrestableFamily p ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
        let Fₜ := F.pullback t
        let rₜ : Fₜ.curve.total ⟶ pullback p t :=
          pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
            (by simpa using hc.symm) (by simp)
        let exceptional : Prop := ∃ (E : Set Fₜ.curve.total)
          (hE : Fₜ.IsContractedComponent E),
          {Fₜ.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E ∧
          specialPointCount Fₜ.curve hE.mem_irreducibleComponents.1.genericPoint = 3
        (IsIso rₜ ∨ exceptional) ∧ (exceptional ↔ ¬ IsIso rₜ) ∧
        ∀ (E : Set Fₜ.curve.total) (hE : Fₜ.IsContractedComponent E),
          {Fₜ.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E →
          specialPointCount Fₜ.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
          ∃ (p₀ : ↥(pullback p t)) (hp₀ : IsClosed ({p₀} : Set ↥(pullback p t))),
            rₜ ⁻¹' {p₀} = E ∧ (rₜ '' E).Subsingleton ∧
            IsIso (pullback.snd rₜ (Scheme.Opens.ι
              (⟨{p₀}ᶜ, hp₀.isOpen_compl⟩ : (pullback p t).Opens))) := by
  have huniq : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      {E₁ E₂ : Set ↥(F.pullback t).curve.total}
      (hE₁ : E₁ ∈ irreducibleComponents ↥(F.pullback t).curve.total)
      (hE₂ : E₂ ∈ irreducibleComponents ↥(F.pullback t).curve.total),
      {(F.pullback t).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E₁ →
      {(F.pullback t).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E₂ →
      E₁ = E₂ := by
    intro K _ _ t E₁ E₂ hE₁ hE₂ hm₁ hm₂
    have hsm : (F.pullback t).curve.marking (Fin.last n) (IsLocalRing.closedPoint K) ∈
        (F.pullback t).curve.toBase.smoothLocus :=
      (F.pullback t).curve.range_marking_subset_smoothLocus (Fin.last n) (Set.mem_range_self _)
    exact Stack.eq_of_mem_smoothLocus_irreducibleComponents (F.pullback t).curve.toBase hsm
      hE₁ hE₂ (hm₁ (Set.mem_singleton _)) (hm₂ (Set.mem_singleton _))
  have hdich : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      let cs := pullback.map F.curve.toBase s p s c (𝟙 _) (𝟙 _)
        (by simpa using hc.symm) (by simp)
      (∀ v ∈ irreducibleComponents ↥(pullback F.curve.toBase s), ¬ (cs '' v).Subsingleton) ∨
      (∃ E₀ ∈ irreducibleComponents ↥(pullback F.curve.toBase s), (cs '' E₀).Subsingleton ∧
        (∀ v ∈ irreducibleComponents ↥(pullback F.curve.toBase s), v ≠ E₀ → ¬ (cs '' v).Subsingleton) ∧
        (∃ x ∈ E₀, x ∉ (pullback.snd F.curve.toBase s).smoothLocus) ∧
        ({x : ↥(pullback F.curve.toBase s) |
            x ∈ E₀ ∧ x ∉ (pullback.snd F.curve.toBase s).smoothLocus}.ncard ≤ 2)) := by
    intro K _ _ t
    by_cases hex : ∃ E₀ ∈ irreducibleComponents ↥(F.pullback t).curve.total,
        ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
            (by simpa using hc.symm) (by simp)) '' E₀).Subsingleton
    · right
      obtain ⟨E₀, hE₀, hE₀sub⟩ := hex
      obtain ⟨hE₀c, hE₀m, hE₀sp⟩ := (hchar K t E₀ hE₀).mp hE₀sub
      have hother : ∀ v ∈ irreducibleComponents ↥(F.pullback t).curve.total, v ≠ E₀ →
          ¬ ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
              (by simpa using hc.symm) (by simp)) '' v).Subsingleton := by
        intro v hv hvne hvsub
        obtain ⟨-, hvm, -⟩ := (hchar K t v hv).mp hvsub
        exact hvne (huniq K t hv hE₀ hvm hE₀m)
      have hNoeth : AlgebraicGeometry.IsNoetherian (F.pullback t).curve.total :=
        isNoetherian_of_finiteType (F.pullback t).curve.toBase
      have hnodes_ne : ∃ x ∈ E₀, x ∉ (F.pullback t).curve.toBase.smoothLocus := by
        by_contra hno
        push Not at hno
        obtain ⟨w, hw, hwne⟩ := hnotall K t E₀ hE₀ hE₀sub
        have hI : ConnectedSpace ↥(F.pullback t).curve.total :=
          GeometricallyConnected.connectedSpace_of_subsingleton (F.pullback t).curve.toBase
        have : NoetherianSpace ↥(F.pullback t).curve.total := IsNoetherian.noetherianSpace
        set T' : Set ↥(F.pullback t).curve.total :=
          ⋃₀ (irreducibleComponents ↥(F.pullback t).curve.total \ {E₀}) with hT'_def
        have hT'cl : IsClosed T' :=
          ((NoetherianSpace.finite_irreducibleComponents).subset Set.sdiff_subset).isClosed_sUnion
            fun D hD => isClosed_of_mem_irreducibleComponents D hD.1
        have hE₀cl : IsClosed E₀ := isClosed_of_mem_irreducibleComponents E₀ hE₀
        have hdisj : E₀ ∩ T' = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hxE, hxT⟩
          obtain ⟨D, ⟨hD, hDE⟩, hxD⟩ := Set.mem_sUnion.mp hxT
          have hsm : x ∈ (F.pullback t).curve.toBase.smoothLocus := hno x hxE
          exact hDE (Set.mem_singleton_iff.mpr
            (Stack.eq_of_mem_smoothLocus_irreducibleComponents _ hsm hD hE₀ hxD hxE))
        have hcov : E₀ ∪ T' = Set.univ := by
          ext x
          simp only [Set.mem_union, Set.mem_univ, iff_true]
          obtain ⟨D, hD, hxD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
            isIrreducible_singleton
          by_cases hDE : D = E₀
          · exact Or.inl (hDE ▸ hxD (Set.mem_singleton x))
          · exact Or.inr (Set.mem_sUnion.mpr ⟨D, ⟨hD, hDE⟩, hxD (Set.mem_singleton x)⟩)
        have hT'ne : T'.Nonempty := by
          obtain ⟨y, hy⟩ := hw.1.nonempty
          exact ⟨y, Set.mem_sUnion.mpr ⟨w, ⟨hw, hwne⟩, hy⟩⟩
        have hclopen := isPreconnected_univ (α := ↥(F.pullback t).curve.total)
        rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hclopen) E₀ T' hE₀cl hT'cl
            (by rw [hcov]) (by simpa using hdisj) with h1 | h2
        · obtain ⟨y, hy⟩ := hT'ne
          have : y ∈ E₀ ∩ T' := ⟨h1 trivial, hy⟩
          rw [hdisj] at this; exact this
        · obtain ⟨y, hy⟩ := hE₀.1.nonempty
          have : y ∈ E₀ ∩ T' := ⟨hy, h2 trivial⟩
          rw [hdisj] at this; exact this
      have hnodes_le :
          {x : ↥(F.pullback t).curve.total |
            x ∈ E₀ ∧ x ∉ (F.pullback t).curve.toBase.smoothLocus}.ncard ≤ 2 := by
        set Sp : Set ↥(F.pullback t).curve.total :=
          {y | y ∈ E₀ ∧ (y ∉ (F.pullback t).curve.toBase.smoothLocus ∨
            ∃ i, y ∈ Set.range ((F.pullback t).curve.marking i))} with hSp_def
        have hSp_card : Sp.ncard = 3 := by
          have h := Stack.specialPointCount_eq_ncard_of_component (C := (F.pullback t).curve)
            (hgenus K t) hE₀
          exact h.symm.trans hE₀sp
        have hSp_fin : Sp.Finite := Set.finite_of_ncard_ne_zero (by omega)
        let m₀ : ↥(F.pullback t).curve.total :=
          (F.pullback t).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)
        have hm₀_Sp : m₀ ∈ Sp :=
          ⟨hE₀m (Set.mem_singleton _), Or.inr ⟨Fin.last n, Set.mem_range_self _⟩⟩
        have hsub : {x : ↥(F.pullback t).curve.total |
            x ∈ E₀ ∧ x ∉ (F.pullback t).curve.toBase.smoothLocus} ⊆ Sp \ {m₀} := by
          intro x ⟨hxE, hxns⟩
          refine ⟨⟨hxE, Or.inl hxns⟩, fun hxm => ?_⟩
          rw [Set.mem_singleton_iff] at hxm
          exact hxns (hxm ▸ (F.pullback t).curve.range_marking_subset_smoothLocus
            (Fin.last n) (Set.mem_range_self _))
        have hle := Set.ncard_le_ncard hsub (hSp_fin.sdiff)
        rw [Set.ncard_sdiff_singleton_of_mem hm₀_Sp, hSp_card] at hle
        exact hle
      exact ⟨E₀, hE₀, hE₀sub, hother, hnodes_ne, hnodes_le⟩
    · left
      exact fun v hv hvsub => hex ⟨v, hv, hvsub⟩
  refine ⟨prestableFamily_of_contraction F.curve.toBase hgenus p c hc hcapp hdich, ?_⟩
  intro K _ _ t
  set Fₜ := F.pullback t with hFₜ_def
  set rₜ : Fₜ.curve.total ⟶ pullback p t :=
    pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp) with hrₜ_def
  have hrₜ_snd : rₜ ≫ pullback.snd p t = Fₜ.curve.toBase := by
    rw [hrₜ_def]
    change pullback.lift _ _ _ ≫ pullback.snd p t = pullback.snd F.curve.toBase t
    rw [pullback.lift_snd, Category.comp_id]
  have hthird : ∀ (E : Set Fₜ.curve.total) (hE : Fₜ.IsContractedComponent E),
      {Fₜ.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E →
      specialPointCount Fₜ.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
      ∃ (p₀ : ↥(pullback p t)) (hp₀ : IsClosed ({p₀} : Set ↥(pullback p t))),
        rₜ ⁻¹' {p₀} = E ∧ (rₜ '' E).Subsingleton ∧
        IsIso (pullback.snd rₜ (Scheme.Opens.ι
          (⟨{p₀}ᶜ, hp₀.isOpen_compl⟩ : (pullback p t).Opens))) := by
    intro E hE hm hsp
    have hEmem := hE.mem_irreducibleComponents
    have hEsub : (rₜ '' E).Subsingleton := (hchar K t E hEmem).mpr ⟨hE, hm, hsp⟩
    have hother : ∀ v ∈ irreducibleComponents Fₜ.curve.total, v ≠ E → ¬ (rₜ '' v).Subsingleton := by
      intro v hv hvne hvsub
      obtain ⟨-, hvm, -⟩ := (hchar K t v hv).mp hvsub
      exact hvne (huniq K t hv hEmem hvm hm)
    obtain ⟨p₀, hp₀, himg, hpre, hisoU, -⟩ :=
      contraction_fibre_unique_component K Fₜ.curve.toBase (pullback.snd p t) rₜ hrₜ_snd
        (hcapp t) hEmem hEsub hother
    have : IsIso (rₜ ∣_ (⟨{p₀}ᶜ, hp₀.isOpen_compl⟩ : (pullback p t).Opens)) := hisoU
    have hpb_iso : IsIso (pullback.snd rₜ (Scheme.Opens.ι
        (⟨{p₀}ᶜ, hp₀.isOpen_compl⟩ : (pullback p t).Opens))) := by
      rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict rₜ]
      infer_instance
    exact ⟨p₀, hp₀, hpre, himg ▸ Set.subsingleton_singleton, hpb_iso⟩
  have hiff : (∃ (E : Set Fₜ.curve.total) (hE : Fₜ.IsContractedComponent E),
      {Fₜ.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E ∧
      specialPointCount Fₜ.curve hE.mem_irreducibleComponents.1.genericPoint = 3) ↔ ¬ IsIso rₜ := by
    constructor
    · rintro ⟨E, hE, hm, hsp⟩ hiso
      have hEmem := hE.mem_irreducibleComponents
      have hEsub : (rₜ '' E).Subsingleton := (hchar K t E hEmem).mpr ⟨hE, hm, hsp⟩
      obtain ⟨U, -, hUinf, -, hUE, -⟩ :=
        Stack.exists_infinite_open_subset_irreducibleComponent Fₜ.curve.toBase hEmem
          (T := (∅ : Set Fₜ.curve.total)) isClosed_empty Set.finite_empty
      have hEinf : E.Infinite := hUinf.mono hUE
      have hinj : Function.Injective rₜ := (Scheme.homeoOfIso (asIso rₜ)).injective
      exact hEinf ((hEsub.finite).preimage hinj.injOn |>.subset (Set.subset_preimage_image rₜ E))
    · intro hnotiso
      by_contra hnoex
      apply hnotiso
      refine isIso_of_isProper_of_isIso_app_of_no_contracted_component K Fₜ.curve.toBase
        (pullback.snd p t) rₜ hrₜ_snd (hcapp t) fun v hv hvsub => ?_
      obtain ⟨hvc, hvm, hvsp⟩ := (hchar K t v hv).mp hvsub
      exact hnoex ⟨v, hvc, hvm, hvsp⟩
  refine ⟨?_, hiff, hthird⟩
  by_cases h : IsIso rₜ
  · exact Or.inl h
  · exact Or.inr (hiff.mpr h)

end HodgeAtoms
