module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bundle_rank_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_resolution_independence
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful
import StacksFrontier.CategoryTheory.Sites.Modules.PrincipalPartsSequence
import StacksFrontier.AlgebraicGeometry.Adequate.AdequateFunctors.DomainRestriction

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

/-- The alternating sum of the componentwise Chern character operations on the terms of an
exact bounded complex of finite locally free modules vanishes. -/
theorem grrAltClopenChern_exact_bounded_zero
    {k : Type u} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    (hY : IsSeparatedDMFiniteType Y)
    (K : StackBoundedLocallyFreeComplex Y.X)
    (hKexact : ∀ n : ℤ, K.etale.ExactAt n)
    (R : StackBundleRankPartition Y hY
      (fun a : Finset.Icc K.lower K.upper => K.term a.val))
    (j : ℕ) (m : ℤ) (x : rationalChowGroup Y.X m) :
    (∑ a : Finset.Icc K.lower K.upper,
      ((a.val : ℤ).negOnePow) • (stackClopenChernTodd R a j m).1 x) = 0 := by
  classical
  let L : ℤ := K.lower
  let U : ℤ := K.upper
  let I : Finset ℤ := Finset.Icc L U
  by_cases hLU : L ≤ U
  · let N : ℕ := (U - L).toNat
    have hN : (N : ℤ) = U - L := by
      dsimp only [N]
      exact Int.toNat_of_nonneg (sub_nonneg.mpr hLU)
    -- A carrier-level differential between any two terms of `K`.
    let cDiff (a b : ℤ) : (K.term a).carrier ⟶ (K.term b).carrier :=
      (K.termIso a).hom ≫ K.complex.d a b ≫ (K.termIso b).inv
    have cDiff_comp (a b c : ℤ) : cDiff a b ≫ cDiff b c = 0 := by
      dsimp only [cDiff]
      calc
        ((K.termIso a).hom ≫ K.complex.d a b ≫ (K.termIso b).inv) ≫
            ((K.termIso b).hom ≫ K.complex.d b c ≫ (K.termIso c).inv)
            = (K.termIso a).hom ≫ K.complex.d a b ≫
                ((K.termIso b).inv ≫ (K.termIso b).hom) ≫
                K.complex.d b c ≫ (K.termIso c).inv := by
              simp only [Category.assoc]
        _ = (K.termIso a).hom ≫ K.complex.d a b ≫
                K.complex.d b c ≫ (K.termIso c).inv := by
              simp only [Iso.inv_hom_id, Category.id_comp]
        _ = (K.termIso a).hom ≫
              ((K.complex.d a b ≫ K.complex.d b c) ≫ (K.termIso c).inv) := by
              simp only [Category.assoc]
        _ = 0 := by
              rw [K.complex.d_comp_d a b c, zero_comp, comp_zero]
    -- Functoriality of the Cartesian pullback on carrier morphisms.
    have pullMap_comp : ∀ {W Z : StackInGroupoids.{u}}
        (g : StackInGroupoids.Hom W Z) {M₀ M₁ M₂ : StackFiniteLocallyFreeModule Z}
        (φ : M₀.carrier ⟶ M₁.carrier) (ψ : M₁.carrier ⟶ M₂.carrier),
        stackFiniteLocallyFree_pullbackMap g (φ ≫ ψ) =
          stackFiniteLocallyFree_pullbackMap g φ ≫
            stackFiniteLocallyFree_pullbackMap g ψ := by
      intro W Z g M₀ M₁ M₂ φ ψ
      apply SheafOfModules.hom_ext
      simp only [SheafOfModules.comp_val, stackFiniteLocallyFree_pullbackMap_val]
      rw [Functor.map_comp]
      rfl
    have pullMap_zero : ∀ {W Z : StackInGroupoids.{u}}
        (g : StackInGroupoids.Hom W Z) {M₀ M₁ : StackFiniteLocallyFreeModule Z},
        stackFiniteLocallyFree_pullbackMap g (0 : M₀.carrier ⟶ M₁.carrier) = 0 := by
      intro W Z g M₀ M₁
      apply SheafOfModules.hom_ext
      simp only [stackFiniteLocallyFree_pullbackMap_val]
      rw [show SheafOfModules.Hom.val (0 : M₀.carrier ⟶ M₁.carrier) = 0 from rfl]
      rw [Functor.map_zero]
      rfl
    -- Exactness of `K.etale` at every degree.
    have hKsc (n : ℤ) : (K.etale.sc n).Exact :=
      (HomologicalComplex.exactAt_iff (K := K.etale) (i := n)).1 (hKexact n)
    -- Vanishing of terms outside the support interval.
    have hToEtaleZero_of_carrier (M : StackFiniteLocallyFreeModule Y.X)
        (hM : IsZero M.carrier) :
        IsZero (stackFiniteLocallyFree_toEtale M) := by
      rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero] at hM ⊢
      have h := congrArg (fun f : M.carrier ⟶ M.carrier =>
        stackFiniteLocallyFree_toEtaleMap f) hM
      simpa [stackFiniteLocallyFree_toEtaleMap_id,
        stackFiniteLocallyFree_toEtaleMap_zero] using h
    have hComplexZeroGE (i : ℤ) (hi : i < L) : IsZero (K.complex.X i) := by
      haveI : K.complex.IsStrictlyGE L := K.ge
      exact CochainComplex.isZero_of_isStrictlyGE K.complex L i hi
    have hComplexZeroLE (i : ℤ) (hi : U < i) : IsZero (K.complex.X i) := by
      haveI : K.complex.IsStrictlyLE U := K.le
      exact CochainComplex.isZero_of_isStrictlyLE K.complex U i hi
    have hTermCarrierZero (i : ℤ) (hi : i < L ∨ U < i) :
        IsZero (K.term i).carrier := by
      rcases hi with hi | hi
      · exact IsZero.of_iso (hComplexZeroGE i hi) (K.termIso i)
      · exact IsZero.of_iso (hComplexZeroLE i hi) (K.termIso i)
    have hTermEtaleZero (i : ℤ) (hi : i < L ∨ U < i) :
        IsZero (stackFiniteLocallyFree_toEtale (K.term i)) :=
      hToEtaleZero_of_carrier (K.term i) (hTermCarrierZero i hi)
    have hEtaleZero (i : ℤ) (hi : i < L ∨ U < i) : IsZero (K.etale.X i) :=
      IsZero.of_iso (hTermEtaleZero i hi) (K.etaleIso i).symm
    have hPullEtaleZero : ∀ {Z : StackInGroupoids.{u}}
        (g : StackInGroupoids.Hom Z Y.X) (hZ : IsDeligneMumford Z)
        (hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
        (i : ℤ), (i < L ∨ U < i) →
        IsZero (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback g (K.term i))) := by
      intro Z g hZ hflat i hi
      let M := stackFiniteLocallyFree_toEtale (K.term i)
      have hM : IsZero M := hTermEtaleZero i hi
      have hR1 : IsZero ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Y.X).hom).obj M) :=
        Functor.map_isZero _ hM
      let φ := inducedEtaleRingedToposMorphism g hY.1 hZ
      let Fmod := Sheaf.modulePullback
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          (structureSheafCommRing Z.toSchPseudofunctor) φ
      haveI : Fmod.IsLeftAdjoint :=
        (Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          (structureSheafCommRing Z.toSchPseudofunctor) φ).isLeftAdjoint
      have hFexact := representableFlat_modulePullback_exact g hY.1 hZ hflat
      haveI : PreservesFiniteLimits Fmod := hFexact.1
      haveI : PreservesFiniteColimits Fmod := hFexact.2
      have hR2 : IsZero (Fmod.obj
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison Y.X).hom).obj M)) :=
        Functor.map_isZero Fmod hR1
      have hR3 : IsZero (rationalSectionPullbackTarget g hZ hY.1 M) :=
        Functor.map_isZero
          (SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Z).inv) hR2
      obtain ⟨e⟩ :=
        stackFiniteLocallyFree_toEtale_pullback_iso g hY.1 hZ (K.term i)
      exact IsZero.of_iso hR3 e.symm
    -- The short complex on `Y` at any degree `n`.
    let SY (n : ℤ) :
        ShortComplex (SheafOfModules.{u + 1}
          (structureSheaf Y.X.toSchPseudofunctor)) :=
      ShortComplex.mk
        (stackFiniteLocallyFree_toEtaleMap (cDiff (n - 1) n))
        (stackFiniteLocallyFree_toEtaleMap (cDiff n (n + 1)))
        (by
          rw [← stackFiniteLocallyFree_toEtaleMap_comp, cDiff_comp,
            stackFiniteLocallyFree_toEtaleMap_zero])
    have hSYexact (n : ℤ) : (SY n).Exact := by
      have hprev : (ComplexShape.up ℤ).prev n = n - 1 :=
        ComplexShape.prev_eq' (ComplexShape.up ℤ)
          (i := n) (j := n - 1)
          (ComplexShape.up_mk (n - 1) n (by omega))
      have hnext : (ComplexShape.up ℤ).next n = n + 1 :=
        ComplexShape.next_eq' (ComplexShape.up ℤ)
          (i := n) (j := n + 1)
          (ComplexShape.up_mk n (n + 1) (by omega))
      have hscExact : (K.etale.sc' (n - 1) n (n + 1)).Exact :=
        (HomologicalComplex.exactAt_iff' (K := K.etale) (n - 1) n (n + 1)
          hprev hnext).1 (hKexact n)
      let τ1 : (SY n).X₁ ⟶ (K.etale.sc' (n - 1) n (n + 1)).X₁ := by
        dsimp only [SY, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        exact (K.etaleIso (n - 1)).hom
      let τ2 : (SY n).X₂ ⟶ (K.etale.sc' (n - 1) n (n + 1)).X₂ := by
        dsimp only [SY, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        exact (K.etaleIso n).hom
      let τ3 : (SY n).X₃ ⟶ (K.etale.sc' (n - 1) n (n + 1)).X₃ := by
        dsimp only [SY, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        exact (K.etaleIso (n + 1)).hom
      have hcomm1 : τ1 ≫ (K.etale.sc' (n - 1) n (n + 1)).f =
          (SY n).f ≫ τ2 := by
        dsimp only [τ1, τ2, SY, cDiff,
          HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        exact K.differential (n - 1) n
      have hcomm2 : τ2 ≫ (K.etale.sc' (n - 1) n (n + 1)).g =
          (SY n).g ≫ τ3 := by
        dsimp only [τ2, τ3, SY, cDiff,
          HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        exact K.differential n (n + 1)
      let φ : SY n ⟶ K.etale.sc' (n - 1) n (n + 1) :=
        ShortComplex.homMk τ1 τ2 τ3 hcomm1 hcomm2
      have h1 : IsIso φ.τ₁ := by
        dsimp only [φ]
        rw [ShortComplex.homMk_τ₁]
        dsimp only [τ1]
        change IsIso (K.etaleIso (n - 1)).hom
        exact inferInstance
      have h2 : IsIso φ.τ₂ := by
        dsimp only [φ]
        rw [ShortComplex.homMk_τ₂]
        dsimp only [τ2]
        change IsIso (K.etaleIso n).hom
        exact inferInstance
      have h3 : IsIso φ.τ₃ := by
        dsimp only [φ]
        rw [ShortComplex.homMk_τ₃]
        dsimp only [τ3]
        change IsIso (K.etaleIso (n + 1)).hom
        exact inferInstance
      haveI : Epi φ.τ₁ := inferInstance
      haveI : Mono φ.τ₃ := inferInstance
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hscExact
    -- The index map from `0..N` to the interval `[L,U]`.
    let idxLe : ∀ (i : ℕ), i ≤ N → I := fun i h =>
      ⟨L + (i : ℤ), by
        rw [Finset.mem_Icc]
        have hi : (i : ℤ) ≤ (N : ℤ) := by exact_mod_cast h
        constructor <;> omega⟩
    -- The component for one clopen piece.
    let partOp (b : Fin R.size) (a : I) (j : ℕ) (m : ℤ) :
        rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ)) :=
      let Ub := (R.partition.piece b).toStackOver Y
      let rb := (R.partition.piece b).inclusionOver Y
      let W := stackFiniteLocallyFree_pullback rb.left (K.term a.val)
      let res : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Ub.X m :=
        Eq.mp (congrArg
          (fun n => rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Ub.X n)
          (show m + ((0 : ℕ) : ℤ) = m from add_zero m))
          (rationalChowFlatPullback (R.good b) hY rb (R.flat b) 0
            (R.relDim b) m)
      let push := chowProperPushforward k (m - (j : ℤ)) (R.good b) hY rb
        (R.proper b)
      let ops := dmStackChernCharacter Ub (R.good b)
      push.comp ((ops.1 W (R.rank a b) (R.hasRank a b) j m).comp res)
    -- Vanishing on each clopen piece.
    have hPart (b : Fin R.size) :
        (∑ a : I, ((a.val : ℤ).negOnePow) • partOp b a j m) = 0 := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
      let Ub := (R.partition.piece b).toStackOver Y
      let rb := (R.partition.piece b).inclusionOver Y
      let gb : StackInGroupoids.Hom Ub.X Y.X := rb.left
      let hUb := R.good b
      let res : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Ub.X m :=
        Eq.mp (congrArg
          (fun n => rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Ub.X n)
          (show m + ((0 : ℕ) : ℤ) = m from add_zero m))
          (rationalChowFlatPullback (R.good b) hY rb (R.flat b) 0
            (R.relDim b) m)
      let push := chowProperPushforward k (m - (j : ℤ)) (R.good b) hY rb
        (R.proper b)
      -- The clopen inclusion is representable flat.
      have hOpen : representableOpenImmersion Y.X.toSchPseudofunctor
          Ub.X.toSchPseudofunctor gb :=
        R.partition.isOpen b
      have hRep : IsRepresentableWith
          (fun Z T (q : Z ⟶ yoneda.obj T) =>
            ∃ (V : Scheme.{u}) (e : yoneda.obj V ≅ Z)
              (p : V ⟶ T),
              e.hom ≫ q = yoneda.map p ∧
                AlgebraicGeometry.IsOpenImmersion p) gb := by
        rcases hOpen with ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        intro T t
        obtain ⟨Rspace, V, e, hV⟩ := h3 T t
        refine ⟨Rspace, V, e.symm,
          yoneda.preimage (e.inv ≫ Rspace.toBase), ?_, hV⟩
        rw [yoneda.map_preimage]
        rfl
      have hflat : IsRepresentableWith
          (HoldsViaSome @AlgebraicGeometry.Flat) gb :=
        isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion hRep
          (fun {S T} (p : S ⟶ T) [AlgebraicGeometry.IsOpenImmersion p] => by
            exact inferInstance)
      let Fmod := Sheaf.modulePullback
        (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing Ub.X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism gb hY.1 hUb.1)
      have hFmod_exact :=
        representableFlat_modulePullback_exact gb hY.1 hUb.1 hflat
      haveI : Fmod.IsLeftAdjoint :=
        (Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          (structureSheafCommRing Ub.X.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism gb hY.1 hUb.1)).isLeftAdjoint
      haveI : PreservesFiniteLimits Fmod := hFmod_exact.1
      haveI : PreservesFiniteColimits Fmod := hFmod_exact.2
      let RY := SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y.X).hom
      let RUb := SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Ub.X).hom
      haveI : PreservesFiniteLimits RY :=
        ((CategoryTheory.exactFunctor_iff RY).1
          (Stacks.SheafOfModules.ChangeOfRings.exactFunctor_restrictScalars
            (α := (structureSheafComparison Y.X).hom))).1
      haveI : PreservesFiniteColimits RY :=
        ((CategoryTheory.exactFunctor_iff RY).1
          (Stacks.SheafOfModules.ChangeOfRings.exactFunctor_restrictScalars
            (α := (structureSheafComparison Y.X).hom))).2
      haveI : PreservesFiniteLimits RUb :=
        ((CategoryTheory.exactFunctor_iff RUb).1
          (Stacks.SheafOfModules.ChangeOfRings.exactFunctor_restrictScalars
            (α := (structureSheafComparison Ub.X).hom))).1
      haveI : PreservesFiniteColimits RUb :=
        ((CategoryTheory.exactFunctor_iff RUb).1
          (Stacks.SheafOfModules.ChangeOfRings.exactFunctor_restrictScalars
            (α := (structureSheafComparison Ub.X).hom))).2
      -- The pulled-back short complex on `Ub` at any degree `n`.
      let toEtUb (a : ℤ) :
          SheafOfModules.{u + 1} (structureSheaf Ub.X.toSchPseudofunctor) :=
        stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback gb (K.term a))
      let toEtDiffUb (a c : ℤ) : toEtUb a ⟶ toEtUb c :=
        stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap gb (cDiff a c))
      have toEtDiffUb_comp (a c d : ℤ) :
          toEtDiffUb a c ≫ toEtDiffUb c d = 0 := by
        dsimp only [toEtDiffUb]
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, ← pullMap_comp,
          cDiff_comp, pullMap_zero,
          stackFiniteLocallyFree_toEtaleMap_zero]
      let UUseq (n : ℤ) :
          ShortComplex (SheafOfModules.{u + 1}
            (structureSheaf Ub.X.toSchPseudofunctor)) :=
        ShortComplex.mk (toEtDiffUb (n - 1) n) (toEtDiffUb n (n + 1))
          (toEtDiffUb_comp (n - 1) n (n + 1))
      have hUUexact (n : ℤ) : (UUseq n).Exact := by
        let Pseq := ((SY n).map RY).map Fmod
        have hPexact : Pseq.Exact := ((hSYexact n).map RY).map Fmod
        let Bseq := (UUseq n).map RUb
        let comp (i : ℤ) :
            Fmod.obj (RY.obj (stackFiniteLocallyFree_toEtale (K.term i))) ⟶
              RUb.obj (stackFiniteLocallyFree_toEtale
                (stackFiniteLocallyFree_pullback gb (K.term i))) :=
          stackFiniteLocallyFree_etalePullbackComparison gb hY.1 hUb.1
            (K.term i)
        have hcompIso (i : ℤ) : IsIso (comp i) :=
          stackFiniteLocallyFree_etalePullbackComparison_iso gb hY.1 hUb.1
            (K.term i)
        have hnat1 :
            Pseq.f ≫ comp n = comp (n - 1) ≫ Bseq.f := by
          change Fmod.map (RY.map
              (stackFiniteLocallyFree_toEtaleMap (cDiff (n - 1) n))) ≫ comp n =
            comp (n - 1) ≫ RUb.map
              (stackFiniteLocallyFree_toEtaleMap
                (stackFiniteLocallyFree_pullbackMap gb (cDiff (n - 1) n)))
          exact stackFiniteLocallyFree_etalePullbackComparison_naturality
            gb hY.1 hUb.1 (cDiff (n - 1) n)
        have hnat2 :
            Pseq.g ≫ comp (n + 1) = comp n ≫ Bseq.g := by
          change Fmod.map (RY.map
              (stackFiniteLocallyFree_toEtaleMap (cDiff n (n + 1)))) ≫ comp (n + 1) =
            comp n ≫ RUb.map
              (stackFiniteLocallyFree_toEtaleMap
                (stackFiniteLocallyFree_pullbackMap gb (cDiff n (n + 1))))
          exact stackFiniteLocallyFree_etalePullbackComparison_naturality
            gb hY.1 hUb.1 (cDiff n (n + 1))
        let φn : Pseq ⟶ Bseq :=
          ShortComplex.homMk (comp (n - 1)) (comp n) (comp (n + 1))
            hnat1.symm hnat2.symm
        have hτ1 : IsIso φn.τ₁ := by
          dsimp only [φn]
          rw [ShortComplex.homMk_τ₁]
          exact hcompIso (n - 1)
        have hτ2 : IsIso φn.τ₂ := by
          dsimp only [φn]
          rw [ShortComplex.homMk_τ₂]
          exact hcompIso n
        have hτ3 : IsIso φn.τ₃ := by
          dsimp only [φn]
          rw [ShortComplex.homMk_τ₃]
          exact hcompIso (n + 1)
        haveI : Epi φn.τ₁ := inferInstance
        haveI : Mono φn.τ₃ := inferInstance
        have hBexact : Bseq.Exact :=
          (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φn).1 hPexact
        exact (ShortComplex.exact_map_iff_of_faithful (UUseq n) RUb).1 hBexact
      -- The index map on all natural numbers, constant after `N`.
      let idxI : ℕ → I := fun i =>
        ⟨if i ≤ N then L + (i : ℤ) else U, by
          by_cases h : i ≤ N
          · rw [if_pos h, Finset.mem_Icc]
            have hi : (i : ℤ) ≤ (N : ℤ) := by exact_mod_cast h
            constructor <;> omega
          · rw [if_neg h, Finset.mem_Icc]
            exact ⟨hLU, le_refl U⟩⟩
      have hIdxLe (i : ℕ) (h : i ≤ N) : (idxI i).val = L + (i : ℤ) := by
        change (if i ≤ N then L + (i : ℤ) else U) = L + (i : ℤ)
        rw [if_pos h]
      have hIdxGt (i : ℕ) (h : ¬ i ≤ N) : (idxI i).val = U := by
        change (if i ≤ N then L + (i : ℤ) else U) = U
        rw [if_neg h]
      -- The constant-rank chain on `Ub`.
      let Eb : ℕ → StackFiniteLocallyFreeModule Ub.X := fun i =>
        stackFiniteLocallyFree_pullback gb (K.term (idxI i).val)
      let rank_b : ℕ → ℕ := fun i => R.rank (idxI i) b
      let db := fun i : ℕ =>
        stackFiniteLocallyFree_pullbackMap gb
          (cDiff (idxI i).val (idxI (i + 1)).val)
      have hr_b : ∀ (i : ℕ) (x : Ub.X.toSchPseudofunctor.CoGrothendieck)
          (t : x.base), ((Eb i).pullback x).rank t = rank_b i := by
        intro i x t
        exact R.hasRank (idxI i) b x t
      have hd_b : ∀ i : ℕ, db i ≫ db (i + 1) = 0 := by
        intro i
        dsimp only [db]
        rw [← pullMap_comp, cDiff_comp, pullMap_zero]
      -- A short exact complex with zero ends has zero middle term.
      have hMiddleZero :
          ∀ (S : ShortComplex (SheafOfModules.{u + 1}
            (structureSheaf Ub.X.toSchPseudofunctor))),
            S.Exact → IsZero S.X₁ → IsZero S.X₃ → IsZero S.X₂ := by
        intro S hS h1 h3
        have hf : S.f = 0 := h1.eq_of_src _ _
        have hg : S.g = 0 := h3.eq_of_tgt _ _
        have hmono : Mono S.g := (ShortComplex.exact_iff_mono S hf).1 hS
        rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero]
        have hcancel : (𝟙 S.X₂) ≫ S.g = (0 : S.X₂ ⟶ S.X₂) ≫ S.g := by
          rw [hg]
          simp
        exact (cancel_mono S.g).1 hcancel
      -- The hypotheses of `grrAltChern_exact_chain_zero`.
      have hbase_b : N = 0 → IsZero (stackFiniteLocallyFree_toEtale (Eb 0)) := by
        intro hN0
        have hS : (UUseq L).Exact := hUUexact L
        have hLm : L - 1 < L ∨ U < L - 1 := Or.inl (by omega)
        have hLp : L + 1 < L ∨ U < L + 1 := Or.inr (by omega)
        have hzeroL : IsZero (UUseq L).X₁ := by
          dsimp only [UUseq, toEtDiffUb, toEtUb]
          exact hPullEtaleZero gb hUb.1 hflat (L - 1) hLm
        have hzeroR : IsZero (UUseq L).X₃ := by
          dsimp only [UUseq, toEtDiffUb, toEtUb]
          exact hPullEtaleZero gb hUb.1 hflat (L + 1) hLp
        have hmid : IsZero (UUseq L).X₂ :=
          hMiddleZero (UUseq L) hS hzeroL hzeroR
        have hE0 : Eb 0 =
            stackFiniteLocallyFree_pullback gb (K.term L) := by
          dsimp only [Eb]
          rw [hIdxLe 0 (Nat.zero_le N)]
          simp
        rw [hE0]
        simpa [UUseq, toEtDiffUb, toEtUb] using hmid
      have hmono_b : 0 < N → Mono
          (stackFiniteLocallyFree_toEtaleMap (db 0)) := by
        intro hpos
        have hzeroL : IsZero (UUseq L).X₁ := by
          dsimp only [UUseq, toEtDiffUb, toEtUb]
          exact hPullEtaleZero gb hUb.1 hflat (L - 1) (Or.inl (by omega))
        have hf : (UUseq L).f = 0 := hzeroL.eq_of_src _ _
        have hmono := (ShortComplex.exact_iff_mono (UUseq L) hf).1
          (hUUexact L)
        have h0 : (idxI 0).val = L := by
          rw [hIdxLe 0 (Nat.zero_le N)]
          simp
        have h1 : (idxI 1).val = L + 1 := by
          rw [hIdxLe 1 (Nat.succ_le_of_lt hpos)]
          simp
        have h1' : (idxI (0 + 1)).val = L + 1 := by simpa using h1
        change Mono (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap gb
            (cDiff (idxI 0).val (idxI (0 + 1)).val)))
        rw [h0, h1']
        have hmono' : Mono (stackFiniteLocallyFree_toEtaleMap
            (stackFiniteLocallyFree_pullbackMap gb (cDiff L (L + 1)))) := by
          simpa [UUseq, toEtDiffUb, toEtUb] using hmono
        exact hmono'
      have hepi_b : 0 < N → Epi
          (stackFiniteLocallyFree_toEtaleMap (db (N - 1))) := by
        intro hpos
        have hzeroR : IsZero (UUseq U).X₃ := by
          dsimp only [UUseq, toEtDiffUb, toEtUb]
          exact hPullEtaleZero gb hUb.1 hflat (U + 1) (Or.inr (by omega))
        have hg : (UUseq U).g = 0 := hzeroR.eq_of_tgt _ _
        have hepi := (ShortComplex.exact_iff_epi (UUseq U) hg).1
          (hUUexact U)
        have hNm1 : L + ((N - 1 : ℕ) : ℤ) = U - 1 := by omega
        have hNcast : L + (N : ℤ) = U := by omega
        have h0 : (idxI (N - 1)).val = U - 1 := by
          rw [hIdxLe (N - 1) (by omega : N - 1 ≤ N)]
          exact hNm1
        have h1 : (idxI N).val = U := by
          rw [hIdxLe N (le_refl N)]
          exact hNcast
        have hNsucc : N - 1 + 1 = N := by omega
        have h1' : (idxI (N - 1 + 1)).val = U := by
          rw [hNsucc]
          exact h1
        change Epi (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap gb
            (cDiff (idxI (N - 1)).val (idxI (N - 1 + 1)).val)))
        rw [h0, h1']
        have hepi' : Epi (stackFiniteLocallyFree_toEtaleMap
            (stackFiniteLocallyFree_pullbackMap gb (cDiff (U - 1) U))) := by
          simpa [UUseq, toEtDiffUb, toEtUb] using hepi
        exact hepi'
      have hmiddle_b : ∀ k : ℕ, k + 1 < N →
          (ShortComplex.mk
            (stackFiniteLocallyFree_toEtaleMap (db k))
            (stackFiniteLocallyFree_toEtaleMap (db (k + 1)))
            (by
              rw [← stackFiniteLocallyFree_toEtaleMap_comp, hd_b k,
                stackFiniteLocallyFree_toEtaleMap_zero])).Exact := by
        intro k hk
        have hk_le : k ≤ N := by omega
        have hk1_le : k + 1 ≤ N := by omega
        have hk2_le : k + 2 ≤ N := by omega
        have hk_k : (idxI k).val = L + (k : ℤ) := hIdxLe k hk_le
        have hk_k1 : (idxI (k + 1)).val = L + ((k + 1 : ℕ) : ℤ) :=
          hIdxLe (k + 1) hk1_le
        have hk_k2 : (idxI (k + 2)).val = L + ((k + 2 : ℕ) : ℤ) :=
          hIdxLe (k + 2) hk2_le
        have hnm1 : L + ((k + 1 : ℕ) : ℤ) - 1 = L + (k : ℤ) := by omega
        have hnp1 : L + ((k + 1 : ℕ) : ℤ) + 1 = L + ((k + 2 : ℕ) : ℤ) := by
          push_cast
          ring
        have h := hUUexact (L + ((k + 1 : ℕ) : ℤ))
        have hEq :
            (ShortComplex.mk
              (stackFiniteLocallyFree_toEtaleMap (db k))
              (stackFiniteLocallyFree_toEtaleMap (db (k + 1)))
              (by
                rw [← stackFiniteLocallyFree_toEtaleMap_comp, hd_b k,
                  stackFiniteLocallyFree_toEtaleMap_zero])) =
              UUseq (L + ((k + 1 : ℕ) : ℤ)) := by
          have hk12 : k + 1 + 1 = k + 2 := by omega
          simp only [ShortComplex.mk.injEq, UUseq, toEtDiffUb, toEtUb, db]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hk_k, hnm1]
          · rw [hk_k1]
          · rw [hk12, hk_k2, hnp1]
          · rw [hk_k, hk_k1, hnm1]
          · rw [hk_k1, hk12, hk_k2, hnp1]
        rw [hEq]
        exact h
      have hGr := grrAltChern_exact_chain_zero hUb N Eb rank_b hr_b db hd_b
        hbase_b hmono_b hepi_b hmiddle_b j m
      -- The linear maps of the chain on `Ub`.
      let chU (i : ℕ) : rationalChowGroup Ub.X m →ₗ[ℚ]
          rationalChowGroup Ub.X (m - (j : ℤ)) :=
        (dmStackChernCharacter Ub hUb).1 (Eb i) (rank_b i) (hr_b i) j m
      have hGrApply :
          (∑ i ∈ Finset.Icc 0 N, ((i : ℤ).negOnePow) • chU i) (res x) = 0 := by
        have h := congrArg (fun L : rationalChowGroup Ub.X m →ₗ[ℚ]
            rationalChowGroup Ub.X (m - (j : ℤ)) => L (res x)) hGr
        simpa [chU, LinearMap.sum_apply, LinearMap.smul_apply] using h
      -- Reindex the sum over the integer interval to `0..N`.
      let eI : I ≃ Finset.Icc (0 : ℕ) N :=
        { toFun := fun a =>
            ⟨(a.val - L).toNat, by
              rw [Finset.mem_Icc]
              constructor
              · exact Nat.zero_le _
              · have ha := a.property
                rw [Finset.mem_Icc] at ha
                have hle : a.val - L ≤ U - L := by omega
                dsimp only [N]
                exact Int.toNat_le_toNat hle⟩
          invFun := fun i =>
            ⟨L + (i.val : ℤ), by
              rw [Finset.mem_Icc]
              have hi := i.property
              rw [Finset.mem_Icc] at hi
              have hiN : (i.val : ℤ) ≤ (N : ℤ) := by exact_mod_cast hi.2
              constructor <;> omega⟩
          left_inv := fun a => by
            apply Subtype.ext
            have ha := a.property
            rw [Finset.mem_Icc] at ha
            change L + (((a.val - L).toNat : ℕ) : ℤ) = a.val
            have hnonneg : 0 ≤ a.val - L := by omega
            rw [Int.toNat_of_nonneg hnonneg]
            omega
          right_inv := fun i => by
            apply Subtype.ext
            have hi := i.property
            rw [Finset.mem_Icc] at hi
            have hnonneg : 0 ≤ L + (i.val : ℤ) - L := by omega
            have hcast : (((L + (i.val : ℤ) - L).toNat : ℕ) : ℤ) = (i.val : ℤ) := by
              rw [Int.toNat_of_nonneg hnonneg]
              omega
            exact Nat.cast_injective hcast }
      have hReindex :
          (∑ a : I, ((a.val : ℤ).negOnePow) • partOp b a j m x)
          = ∑ i : Finset.Icc (0 : ℕ) N,
              ((L + (i.val : ℤ)).negOnePow) • push (chU i.val (res x)) := by
        refine Fintype.sum_equiv eI
          (fun a : I => ((a.val : ℤ).negOnePow) • partOp b a j m x)
          (fun i : Finset.Icc (0 : ℕ) N =>
            ((L + (i.val : ℤ)).negOnePow) • push (chU i.val (res x))) ?_
        intro a
        have hle : (eI a).val ≤ N := by
          have h := (eI a).property
          rw [Finset.mem_Icc] at h
          exact h.2
        have hval : L + ((eI a).val : ℤ) = a.val := by
          change L + ((a.val - L).toNat : ℤ) = a.val
          have ha := a.property
          rw [Finset.mem_Icc] at ha
          have hnonneg : 0 ≤ a.val - L := by omega
          rw [Int.toNat_of_nonneg hnonneg]
          omega
        have hidx : idxI (eI a).val = a := by
          apply Subtype.ext
          rw [hIdxLe (eI a).val hle]
          exact hval
        have hpartAux : partOp b (idxI (eI a).val) j m x =
            push (chU (eI a).val (res x)) := by
          dsimp only [partOp, chU, Eb, rank_b, gb]
          rfl
        have hpart : partOp b a j m x =
            push (chU (eI a).val (res x)) :=
          (congrArg (fun c : I => partOp b c j m x) hidx.symm).trans hpartAux
        rw [hval, hpart]
      have hReindex2 :
          (∑ i : Finset.Icc (0 : ℕ) N,
              ((L + (i.val : ℤ)).negOnePow) • push (chU i.val (res x)))
          = ∑ i ∈ Finset.Icc (0 : ℕ) N,
              ((L + (i : ℤ)).negOnePow) • push (chU i (res x)) := by
        rw [Finset.sum_coe_sort (Finset.Icc (0 : ℕ) N)
          (fun i : ℕ => ((L + (i : ℤ)).negOnePow) • push (chU i (res x)))]
      have hterm (i : ℕ) :
          ((L + (i : ℤ)).negOnePow) • push (chU i (res x))
          = L.negOnePow • push (((i : ℤ).negOnePow) • chU i (res x)) := by
        rw [map_zsmul_unit push ((i : ℤ).negOnePow) (chU i (res x)),
          ← mul_smul, ← Int.negOnePow_add L (i : ℤ)]
      have hsumzero :
          (∑ i ∈ Finset.Icc (0 : ℕ) N,
              ((L + (i : ℤ)).negOnePow) • push (chU i (res x))) = 0 := by
        calc
          (∑ i ∈ Finset.Icc (0 : ℕ) N,
              ((L + (i : ℤ)).negOnePow) • push (chU i (res x)))
              = ∑ i ∈ Finset.Icc (0 : ℕ) N,
                  L.negOnePow •
                    push (((i : ℤ).negOnePow) • chU i (res x)) :=
                Finset.sum_congr rfl fun i _ => hterm i
          _ = L.negOnePow •
                ∑ i ∈ Finset.Icc (0 : ℕ) N,
                  push (((i : ℤ).negOnePow) • chU i (res x)) := by
                rw [Finset.smul_sum]
          _ = L.negOnePow • push
                (∑ i ∈ Finset.Icc (0 : ℕ) N,
                  ((i : ℤ).negOnePow) • chU i (res x)) := by
                congr 1
                rw [map_sum]
          _ = L.negOnePow • push
                ((∑ i ∈ Finset.Icc (0 : ℕ) N,
                  ((i : ℤ).negOnePow) • chU i) (res x)) := by
                congr 1
                congr 1
                rw [LinearMap.sum_apply]
                exact (Finset.sum_congr rfl fun i _ =>
                  LinearMap.smul_apply _ _ _).symm
          _ = 0 := by
                rw [hGrApply]
                simp
      rw [hReindex, hReindex2]
      exact hsumzero
    have hSwap :
        (∑ a : I, ((a.val : ℤ).negOnePow) •
          (stackClopenChernTodd R a j m).1) =
          ∑ b : Fin R.size,
            ∑ a : I, ((a.val : ℤ).negOnePow) • partOp b a j m := by
      simp only [stackClopenChernTodd_def, Prod.fst_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
    calc
      (∑ a : I, ((a.val : ℤ).negOnePow) •
          (stackClopenChernTodd R a j m).1 x)
          = (∑ a : I, ((a.val : ℤ).negOnePow) •
              (stackClopenChernTodd R a j m).1) x := by
              simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      _ = (∑ b : Fin R.size,
            ∑ a : I, ((a.val : ℤ).negOnePow) • partOp b a j m) x := by
              rw [hSwap]
      _ = ∑ b : Fin R.size,
            ∑ a : I, ((a.val : ℤ).negOnePow) • partOp b a j m x := by
              simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      _ = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              have h := congrArg (fun L : rationalChowGroup Y.X m →ₗ[ℚ]
                  rationalChowGroup Y.X (m - (j : ℤ)) => L x) (hPart b)
              simpa [LinearMap.sum_apply, LinearMap.smul_apply] using h
  · have hI : Finset.Icc K.lower K.upper = ∅ := by
      apply Finset.Icc_eq_empty_of_lt
      simpa [L, U] using lt_of_not_ge hLU
    haveI : IsEmpty (Finset.Icc K.lower K.upper) :=
      Finset.isEmpty_coe_sort.mpr hI
    exact Fintype.sum_empty (fun a : Finset.Icc K.lower K.upper =>
      ((a.val : ℤ).negOnePow) • (stackClopenChernTodd R a j m).1 x)

end HodgeAtoms.Stack
