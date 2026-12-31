module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Topology.KrullDimension
public import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Normalization.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1_mv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.normalization_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral
import Oka.Topology.Sheaves.Cohomology.Dimension
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.AffineOfNoProperComponent
import StacksFrontier.Topology.Dimension.Krull
import StacksFrontier.Topology.Dimension.KrullSupplement
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.Topology.KrullDimension.Irreducible
import Mathlib.RingTheory.Artinian.Ring

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

/-- For a proper reduced scheme `C'` of pure dimension one over an algebraically closed field `K`
whose normalization `ν' : N' ⟶ C'` at the generic points is finite and has vanishing `H¹` on
every irreducible component open, the restriction of `ν'_* 𝒪_{N'}` to any open `V ⊆ C'` has
vanishing `H¹`. Extracted from `stabilization_fiber_unit_chart` to keep compilation within the
per-file ceiling. -/
theorem stabilizationChart_pushforward_h1_zero
    (K : Type) [Field K] [IsAlgClosed K] (C' : Scheme.{0}) (π' : C' ⟶ Spec (.of K))
    [IsProper π'] [LocallyOfFiniteType π'] [QuasiCompact π'] [hRed : AlgebraicGeometry.IsReduced C']
    [QuasiCompact (Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
      C'.fromSpecResidueField Z.property.1.genericPoint))]
    [QuasiSeparated (Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
      C'.fromSpecResidueField Z.property.1.genericPoint))]
    [IsFinite (Scheme.Hom.fromNormalization (Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
      C'.fromSpecResidueField Z.property.1.genericPoint)))]
    [AlgebraicGeometry.IsNoetherian (Scheme.Hom.normalization (Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
      C'.fromSpecResidueField Z.property.1.genericPoint)))]
    (hDim : ∀ Z ∈ irreducibleComponents C',
      topologicalKrullDim {x : C' // x ∈ Z} = 1)
    (hcomp_h1 : ∀ Z ∈ irreducibleComponents
      (Scheme.Hom.normalization (Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
        C'.fromSpecResidueField Z.property.1.genericPoint))),
      Subsingleton (Scheme.Modules.Cohomology
        (X := ((Scheme.Hom.normalization (Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
          C'.fromSpecResidueField Z.property.1.genericPoint))).irreducibleComponentOpen Z).toScheme)
        (SheafOfModules.unit _) 1))
    (V : C'.Opens) :
    Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.restrictFunctor V.ι).obj
        ((Scheme.Modules.pushforward
          (Scheme.Hom.fromNormalization (Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
            C'.fromSpecResidueField Z.property.1.genericPoint)))).obj
          (SheafOfModules.unit
            (Scheme.Hom.normalization (Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
              C'.fromSpecResidueField Z.property.1.genericPoint))).ringCatSheaf))) 1) := by
  classical
  let g' := Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
    C'.fromSpecResidueField Z.property.1.genericPoint)
  let N' := Scheme.Hom.normalization g'
  let ν' : N' ⟶ C' := Scheme.Hom.fromNormalization g'
  haveI : IsLocallyNoetherian C' := LocallyOfFiniteType.isLocallyNoetherian π'
  haveI : CompactSpace C' := QuasiCompact.compactSpace_of_compactSpace π'
  haveI : AlgebraicGeometry.IsNoetherian C' := {}
  haveI : TauCeti.AlgebraicGeometry.IsNormalScheme N' :=
    generic_coproduct_normalization_isNormal C'
  have hnormalN' : ∀ x : N', IsDomain (N'.presheaf.stalk x) ∧
      IsIntegrallyClosed (N'.presheaf.stalk x) :=
    fun x => ⟨inferInstance, inferInstance⟩
  have hcompdisj : ∀ Z ∈ irreducibleComponents N', ∀ W ∈ irreducibleComponents N',
      Z ≠ W → Disjoint Z W := by
    intro Z hZ W hW hne
    have hopenW : IsOpen W :=
      (irreducible_component_open_integral N' hnormalN' W hW).1
    apply Set.disjoint_left.mpr
    intro x hxZ hxW
    have hsub : Z ⊆ W := by
      have hdense := subset_closure_inter_of_isPreirreducible_of_isOpen
        hZ.1.isPreirreducible hopenW ⟨x, hxZ, hxW⟩
      exact hdense.trans
        ((isClosed_of_mem_irreducibleComponents W hW).closure_subset_iff.mpr
          Set.inter_subset_right)
    exact hne (hZ.eq_of_le hW.1 hsub)
  have hPcar : ∀ Z : irreducibleComponents N',
      ((N'.irreducibleComponentOpen Z.1) : Set N') = Z.1 := by
    intro Z
    ext x
    constructor
    · intro hx
      obtain ⟨W, hW, hxW⟩ : ∃ W ∈ irreducibleComponents N', x ∈ W := by
        have hcover : (⋃₀ irreducibleComponents N') = Set.univ :=
          sUnion_irreducibleComponents
        have hx' : x ∈ ⋃₀ irreducibleComponents N' :=
          hcover.symm ▸ Set.mem_univ x
        obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hx'
        exact ⟨W, hW, hxW⟩
      by_cases hWZ : W = Z.1
      · exact hWZ.symm ▸ hxW
      · exfalso
        exact hx (Set.mem_sUnion.mpr ⟨W, ⟨hW, hWZ⟩, hxW⟩)
    · intro hx hxU
      obtain ⟨W, ⟨hW, hWZ⟩, hxW⟩ := Set.mem_sUnion.mp hxU
      exact (Set.disjoint_left.mp
        (hcompdisj Z.1 Z.2 W hW (fun h => hWZ h.symm))) hx hxW
  have hdisjP : ∀ Z W : irreducibleComponents N', Z ≠ W →
      Disjoint (N'.irreducibleComponentOpen Z.1)
        (N'.irreducibleComponentOpen W.1) := by
    intro Z W hne
    rw [disjoint_iff_inf_le]
    intro x hx
    have hx1 : x ∈ ((N'.irreducibleComponentOpen Z.1 : N'.Opens) : Set N') := hx.1
    have hx2 : x ∈ ((N'.irreducibleComponentOpen W.1 : N'.Opens) : Set N') := hx.2
    rw [hPcar Z] at hx1
    rw [hPcar W] at hx2
    exact ((Set.disjoint_left.mp
      (hcompdisj Z.1 Z.2 W.1 W.2 (fun h => hne (Subtype.ext h)))) hx1 hx2).elim
  have hcoverP : ⨆ Z : irreducibleComponents N',
      N'.irreducibleComponentOpen Z.1 = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨W, hW, hxW⟩ : ∃ W ∈ irreducibleComponents N', x ∈ W := by
      have hcover : (⋃₀ irreducibleComponents N') = Set.univ :=
        sUnion_irreducibleComponents
      have hx' : x ∈ ⋃₀ irreducibleComponents N' :=
        hcover.symm ▸ Set.mem_univ x
      obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hx'
      exact ⟨W, hW, hxW⟩
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW⟩, ?_⟩
    have hx' : x ∈ ((N'.irreducibleComponentOpen (⟨W, hW⟩ : irreducibleComponents N').1 :
        N'.Opens) : Set N') := by
      rw [hPcar ⟨W, hW⟩]
      exact hxW
    exact hx'
  haveI : Finite (irreducibleComponents N') :=
    finite_irreducibleComponents_of_isNoetherian.to_subtype
  have hpiece : ∀ Z : irreducibleComponents N',
      Subsingleton (Scheme.Modules.cohomologyOn
        (SheafOfModules.unit N'.ringCatSheaf) 1
        (ν' ⁻¹ᵁ V ⊓ N'.irreducibleComponentOpen Z.1)) := by
    intro Z
    set P : N'.Opens := N'.irreducibleComponentOpen Z.1 with hPdef
    set W : Scheme := P.toScheme with hWdef
    set Q : N'.Opens := ν' ⁻¹ᵁ V ⊓ P with hQdef
    set QW : W.Opens := P.ι ⁻¹ᵁ Q with hQWdef
    haveI : AlgebraicGeometry.IsReduced N' := by
      have hst : ∀ x : N', _root_.IsReduced (N'.presheaf.stalk x) :=
        fun x => inferInstance
      exact isReduced_of_isReduced_stalk N'
    have hPclosed : IsClosed ((P : Set N')) := by
      have hcompl : (P : Set N')ᶜ =
          ⋃ (W' : irreducibleComponents N') (_ : W' ≠ Z),
            ((N'.irreducibleComponentOpen W'.1) : Set N') := by
        ext x
        constructor
        · intro hx
          obtain ⟨W', hW', hxW'⟩ : ∃ W' ∈ irreducibleComponents N', x ∈ W' := by
            have hcover : (⋃₀ irreducibleComponents N') = Set.univ :=
              sUnion_irreducibleComponents
            have hx' : x ∈ ⋃₀ irreducibleComponents N' :=
              hcover.symm ▸ Set.mem_univ x
            obtain ⟨W', hW', hxW'⟩ := Set.mem_sUnion.mp hx'
            exact ⟨W', hW', hxW'⟩
          have hWZ : (⟨W', hW'⟩ : irreducibleComponents N') ≠ Z := by
            intro h
            exact hx (hPcar Z ▸ congrArg Subtype.val h ▸ hxW')
          refine Set.mem_iUnion₂.mpr ⟨⟨W', hW'⟩, hWZ, ?_⟩
          rw [hPcar ⟨W', hW'⟩]
          exact hxW'
        · intro hx
          obtain ⟨W', hWZ, hxW'⟩ := Set.mem_iUnion₂.mp hx
          rw [hPcar W'] at hxW'
          intro hxZ
          have hxZ' : x ∈ Z.1 := hPcar Z ▸ hxZ
          exact (Set.disjoint_left.mp
            (hcompdisj Z.1 Z.2 W'.1 W'.2 (fun h => hWZ (Subtype.ext h.symm)))) hxZ' hxW'
      rw [← isOpen_compl_iff, hcompl]
      exact isOpen_iUnion fun (W' : irreducibleComponents N') =>
        isOpen_iUnion fun _ => (N'.irreducibleComponentOpen W'.1).isOpen
    have hrange : (QW.ι ≫ P.ι).opensRange = Q := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := hx
        have hyQ : (QW.ι ≫ P.ι) y ∈ Q := y.2
        rwa [hy] at hyQ
      · intro hxQ
        have hxP : x ∈ P := hxQ.2
        exact ⟨⟨⟨x, hxP⟩, hxQ⟩, rfl⟩
    have isoB : Q.toScheme ≅ QW.toScheme := by
      have h := Scheme.Hom.isoOpensRange (QW.ι ≫ P.ι)
      rw [hrange] at h
      exact h.symm
    have htrans : ∀ {A B : Scheme} (ψ : A ≅ B),
        Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit A.ringCatSheaf) 1) ↔
        Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit B.ringCatSheaf) 1) := by
      intro A B ψ
      have e1 := (Scheme.Modules.cohomologyFunctor B 1).mapIso
        (pushforwardUnitIsoOfIso ψ)
      have e2 := Scheme.Hom.cohomologyPushforwardIsoOfIsAffineHom ψ.hom
        (SheafOfModules.unit A.ringCatSheaf) 1
      exact e2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.symm.trans
        e1.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr
    by_cases hQbot : Q = ⊥
    · rw [hQbot]
      exact TopCat.Sheaf.subsingleton_H'_bot _ 1
    · have hQne : (Q : Set N').Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hempty
        apply hQbot
        ext x
        simp [hempty]
      obtain ⟨x, hxQ⟩ := hQne
      haveI : Nonempty QW := ⟨⟨⟨x, hxQ.2⟩, hxQ⟩⟩
      have hgoal : Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit QW.toScheme.ringCatSheaf) 1) := by
        by_cases htop : QW = ⊤
        · have ψtop : QW.toScheme ≅ W := by
            rw [htop]
            exact Scheme.topIso W
          exact (htrans ψtop).mpr (hcomp_h1 Z.1 Z.2)
        · letI : W.Over (Spec (.of K)) := ⟨P.ι ≫ ν' ≫ π'⟩
          have hintW : AlgebraicGeometry.IsIntegral W := by
            haveI : IrreducibleSpace W := by
              have hirr : IsIrreducible ((P : Set N')) := by
                rw [hPcar Z]
                exact Z.2.1
              exact Subtype.irreducibleSpace hirr
            haveI : AlgebraicGeometry.IsReduced W := isReduced_of_isOpenImmersion P.ι
            exact isIntegral_of_irreducibleSpace_of_isReduced W
          haveI : AlgebraicGeometry.IsIntegral W := hintW
          have hpropW : IsProper (W ↘ Spec (.of K)) := by
            haveI : IsClosedImmersion P.ι :=
              IsClosedImmersion.of_isPreimmersion P.ι (by
                rw [Scheme.Opens.range_ι]; exact hPclosed)
            show IsProper (P.ι ≫ ν' ≫ π')
            infer_instance
          haveI : IsProper (W ↘ Spec (.of K)) := hpropW
          have hdimW : topologicalKrullDim W ≤ 1 := by
            refine (Stacks.topologicalKrullDim_le_of_subset (S := (P : Set N')) (T := Set.univ)
              (Set.subset_univ _)).trans ?_
            rw [IsHomeomorph.topologicalKrullDim_eq _
              (Homeomorph.Set.univ N').isHomeomorph]
            have hpureC' : TauCeti.IsPureDimensional 1 C' :=
              TauCeti.isPureDimensional_iff.mpr hDim
            have hdimC' : topologicalKrullDim C' ≤ 1 :=
              pure_dimension_one_bound C' hpureC'
            haveI : Surjective ν' := by
              rw [surjective_iff]
              exact finite_normalization_geometry.normalization_surjective K C' π' hRed
                inferInstance inferInstance
            haveI : IsDominant ν' := inferInstance
            rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_isFinite_of_isDominant ν']
            exact hdimC'
          rcases AlgebraicGeometry.Scheme.isCurveOver_or_isFinite_of_topologicalKrullDim_le_one (k := K) hdimW with hcurve | hfinW
          · have haff : IsAffineOpen QW := by
              have hdim : topologicalKrullDim QW.toScheme ≤ 1 := by
                rw [← hcurve.topologicalKrullDim_eq_one]
                exact (Stacks.topologicalKrullDim_le_of_subset (S := (QW : Set W)) (T := Set.univ)
                  (Set.subset_univ _)).trans_eq
                  (IsHomeomorph.topologicalKrullDim_eq _
                    (Homeomorph.Set.univ W).isHomeomorph)
              haveI : QuasiCompact (QW.ι ≫ (W ↘ Spec (.of K))) := by
                have hloc : IsLocallyNoetherian W :=
                  LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of K))
                have hcomp : CompactSpace W :=
                  QuasiCompact.compactSpace_of_compactSpace (W ↘ Spec (.of K))
                have hnoeth : AlgebraicGeometry.IsNoetherian W := ⟨⟩
                infer_instance
              refine Stacks.AffineNoProperComponent.isAffine_of_topologicalKrullDim_le_one_of_forall_not_isProper
                K (QW.ι ≫ (W ↘ Spec (.of K))) hdim fun Z _ hP => ?_
              have hZ : Z.val = Set.univ :=
                Set.eq_univ_of_univ_subset (Z.property.2
                  (IrreducibleSpace.isIrreducible_univ QW.toScheme)
                  (Set.subset_univ _))
              have hsurj : Surjective
                  (Stacks.AffineNoProperComponent.componentIdealSheafData Z).subschemeι := by
                rw [surjective_iff, ← Set.range_eq_univ,
                  Stacks.AffineNoProperComponent.range_subschemeι_componentIdealSheafData, hZ]
              have huc : UniversallyClosed (QW.ι ≫ (W ↘ Spec (.of K))) :=
                UniversallyClosed.of_comp_surjective
                  (Stacks.AffineNoProperComponent.componentIdealSheafData Z).subschemeι
                  (QW.ι ≫ (W ↘ Spec (.of K)))
              have hprop : IsProper (QW.ι ≫ (W ↘ Spec (.of K))) := ⟨⟩
              have hpropι : IsProper QW.ι := IsProper.of_comp QW.ι (W ↘ Spec (.of K))
              have hcl : IsClosed ((QW : Set W)) := by
                have h := QW.ι.isClosedMap.isClosed_range
                rwa [Scheme.Opens.range_ι] at h
              obtain ⟨x⟩ := (inferInstance : Nonempty QW)
              have huniv : (QW : Set W) = Set.univ :=
                (IsClopen.eq_univ ⟨hcl, QW.isOpen⟩ ⟨x.val, x.property⟩)
              exact htop (SetLike.coe_injective (by simpa using huniv))
            haveI : IsAffine QW.toScheme := haff
            exact AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ_of_isAffine
              (SheafOfModules.unit QW.toScheme.ringCatSheaf) 0
          · exfalso
            haveI : IsFinite (W ↘ Spec (.of K)) := hfinW
            have hdim0 : topologicalKrullDim W ≤ 0 := by
              haveI : IsAffine W := isAffine_of_isAffineHom (W ↘ Spec (.of K))
              haveI : DiscreteTopology W := by
                have hart : IsArtinianRing Γ(W, ⊤) := by
                  letI : Algebra K Γ(W, ⊤) :=
                    RingHom.toAlgebra
                      ((CommRingCat.Hom.hom ((W ↘ Spec (.of K)).appTop)).comp
                        (CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of K)).inv))
                  haveI : Module.Finite K Γ(W, ⊤) := by
                    have hφ : RingHom.Finite (A := K) (B := Γ(W, ⊤))
                        ((CommRingCat.Hom.hom ((W ↘ Spec (.of K)).appTop)).comp
                          (CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of K)).inv)) :=
                      RingHom.Finite.comp
                        ((W ↘ Spec (.of K)).finite_app ⊤ (isAffineOpen_top _))
                        (RingHom.Finite.of_surjective _
                          (ConcreteCategory.bijective_of_isIso _).2)
                    exact hφ
                  exact IsArtinianRing.of_finite K Γ(W, ⊤)
                let e : W ≃ₜ PrimeSpectrum Γ(W, ⊤) := Scheme.homeoOfIso W.isoSpec
                exact e.isEmbedding.discreteTopology
              exact topologicalKrullDim_zero_of_discreteTopology W
            haveI : Nonempty W := ⟨⟨x, hxQ.2⟩⟩
            have hdim0' : topologicalKrullDim W = 0 :=
              le_antisymm hdim0 Stacks.topologicalKrullDim_nonneg
            haveI : Subsingleton W :=
              TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp hdim0'
            obtain ⟨y⟩ := (inferInstance : Nonempty QW)
            obtain ⟨z, hz⟩ : ∃ z : W, z ∉ QW := by
              by_contra h
              push_neg at h
              exact htop (eq_top_iff.mpr (fun x _ => h x))
            have hyW : (y.1 : W) ∈ QW := y.2
            have hzz : (y.1 : W) = z := Subsingleton.elim _ _
            exact hz (hzz ▸ hyW)
      have hsubQ : Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit Q.toScheme.ringCatSheaf) 1) :=
        (htrans isoB).mpr hgoal
      have hisoA := Scheme.Modules.cohomologyOnOpensRangeIso Q.ι
        (SheafOfModules.unit N'.ringCatSheaf) 1
      rw [Scheme.Opens.opensRange_ι] at hisoA
      have hisoU : Scheme.Modules.restrict (SheafOfModules.unit N'.ringCatSheaf) Q.ι ≅
          SheafOfModules.unit Q.toScheme.ringCatSheaf :=
        (Scheme.Modules.restrictFunctorIsoPullback Q.ι).app _ ≪≫
          Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso Q.ι
      exact (hisoA.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr).mpr
        (((Scheme.Modules.cohomologyFunctor Q.toScheme 1).mapIso
          hisoU).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp hsubQ)
  have hMV := subsingleton_cohomologyOn_one_of_disjoint_cover
    (SheafOfModules.unit N'.ringCatSheaf)
    (fun Z : irreducibleComponents N' => N'.irreducibleComponentOpen Z.1)
    hdisjP hcoverP (ν' ⁻¹ᵁ V) hpiece
  have hisoU : Scheme.Modules.restrict (SheafOfModules.unit N'.ringCatSheaf)
      (ν' ⁻¹ᵁ V).ι ≅
      SheafOfModules.unit (ν' ⁻¹ᵁ V).toScheme.ringCatSheaf :=
    (Scheme.Modules.restrictFunctorIsoPullback _).app _ ≪≫
      Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso _
  have hiso1 : (Scheme.Modules.restrictFunctor V.ι).obj
      ((Scheme.Modules.pushforward ν').obj (SheafOfModules.unit N'.ringCatSheaf)) ≅
      (Scheme.Modules.pushforward (ν' ∣_ V)).obj
        (SheafOfModules.unit (ν' ⁻¹ᵁ V).toScheme.ringCatSheaf) :=
    (Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso ν' V).app _ ≪≫
      (Scheme.Modules.pushforward (ν' ∣_ V)).mapIso hisoU
  have hiso2 := Scheme.Hom.cohomologyPushforwardIsoOfIsAffineHom (ν' ∣_ V)
    (SheafOfModules.unit (ν' ⁻¹ᵁ V).toScheme.ringCatSheaf) 1
  have hisoA := Scheme.Modules.cohomologyOnOpensRangeIso (ν' ⁻¹ᵁ V).ι
    (SheafOfModules.unit N'.ringCatSheaf) 1
  rw [Scheme.Opens.opensRange_ι] at hisoA
  exact (hisoA.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.trans
    (((Scheme.Modules.cohomologyFunctor (ν' ⁻¹ᵁ V).toScheme 1).mapIso
      hisoU).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.trans
    (hiso2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.symm.trans
    (((Scheme.Modules.cohomologyFunctor V.toScheme 1).mapIso
      hiso1).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.symm)))).mp hMV

end HodgeAtoms
