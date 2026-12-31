module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv
public import Hironaka.Algebra.RegularSmooth.Regular
public import TauCeti.RingTheory.RegularLocalRing.Normal
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.ResidueField

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry

/-- For a reduced quasi-compact scheme $D$ locally of finite type over $\operatorname{Spec} k$,
given that the canonical morphism from the coproduct of the residue field spectra of the generic
points of the irreducible components of $D$ to $D$ is quasi-compact and quasi-separated, and for
any open subset $U \subseteq D$ such that $D$ is regular at every point of $U$ (i.e. every stalk
$\mathcal{O}_{D,x}$ for $x \in U$ is a regular local ring), the restriction of the normalization
morphism $\nu : D^\nu \to D$ over $U$ is an isomorphism $\nu^{-1}(U) \to U$. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus.child2"]
theorem normalization_iso_over_regular_open
    {k : Type*} [Field k] {D : Scheme} (rho : D ⟶ Spec (.of k))
    [IsReduced D] [LocallyOfFiniteType rho] [QuasiCompact rho]
    (hqc : QuasiCompact (CategoryTheory.Limits.Sigma.desc fun Z :
      {Z // Z ∈ irreducibleComponents D} =>
        D.fromSpecResidueField (IsIrreducible.genericPoint Z.property.1)))
    (hqs : QuasiSeparated (CategoryTheory.Limits.Sigma.desc fun Z :
      {Z // Z ∈ irreducibleComponents D} =>
        D.fromSpecResidueField (IsIrreducible.genericPoint Z.property.1)))
    (U : D.Opens) (hreg : ∀ x ∈ U, D.IsRegularAt x) :
    CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict
      (@AlgebraicGeometry.Scheme.Hom.fromNormalization _ _
        (CategoryTheory.Limits.Sigma.desc fun Z : {Z // Z ∈ irreducibleComponents D} =>
          D.fromSpecResidueField (IsIrreducible.genericPoint Z.property.1))
        hqc hqs)
      U) := by
  set I := {Z // Z ∈ irreducibleComponents D}
  set S : I → Scheme := fun Z =>
    Spec (.of (D.residueField (IsIrreducible.genericPoint Z.property.1)))
  set f : (∐ S) ⟶ D :=
    Sigma.desc fun Z : I => D.fromSpecResidueField (IsIrreducible.genericPoint Z.property.1)
  have : QuasiCompact f := hqc
  have : QuasiSeparated f := hqs
  change IsIso (f.fromNormalization ∣_ U)
  have hNoeth : IsNoetherian D := {
    __ := LocallyOfFiniteType.isLocallyNoetherian rho
    __ := QuasiCompact.compactSpace_of_compactSpace rho }
  have hIfin : (irreducibleComponents D).Finite :=
    @finite_irreducibleComponents_of_isNoetherian D hNoeth
  -- Step 1: Every regular point lies in a unique irreducible component.
  have huniq : ∀ x ∈ U, ∃! Z : I, x ∈ Z.1 := by
    intro x hx
    refine ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩,
      mem_irreducibleComponent, ?_⟩
    have : IsRegularLocalRing (D.presheaf.stalk x) :=
      Scheme.isRegularAt_iff.mp (hreg x hx)
    have : IsDomain (D.presheaf.stalk x) := TauCeti.IsRegularLocalRing.isDomain
    obtain ⟨W, hWaff, hxW, _⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp D.isBasis_affineOpens (U := ⊤) (Set.mem_univ x)
    let := D.presheaf.algebra_section_stalk ⟨x, hxW⟩
    have := hWaff.isLocalization_stalk ⟨x, hxW⟩
    let q0 : Ideal Γ(D, W) := RingHom.ker (D.presheaf.germ W x hxW).hom
    have hq0_prime : q0.IsPrime := RingHom.ker_isPrime _
    let y : D := hWaff.fromSpec ⟨q0, hq0_prime⟩
    have hcomp_eq : ∀ C : I, x ∈ C.1 → C.1 = closure {y} := by
      intro C hxC
      have hCcl : IsClosed C.1 := isClosed_of_mem_irreducibleComponents C.1 C.2
      have hηC_cl : closure {C.2.1.genericPoint} = C.1 :=
        C.2.1.closure_genericPoint hCcl
      have hηCx : C.2.1.genericPoint ⤳ x :=
        specializes_iff_mem_closure.mpr (hηC_cl.symm ▸ hxC)
      have hηCW : C.2.1.genericPoint ∈ W := hηCx.mem_open W.isOpen hxW
      have hp_le : (hWaff.primeIdealOf ⟨C.2.1.genericPoint, hηCW⟩).asIdeal ≤
          (hWaff.primeIdealOf ⟨x, hxW⟩).asIdeal := by
        have hsp : (⟨C.2.1.genericPoint, hηCW⟩ : W) ⤳ ⟨x, hxW⟩ :=
          Topology.IsInducing.subtypeVal.specializes_iff.mp hηCx
        have hsp' : hWaff.primeIdealOf ⟨C.2.1.genericPoint, hηCW⟩ ⤳
            hWaff.primeIdealOf ⟨x, hxW⟩ :=
          hsp.map hWaff.isoSpec.hom.continuous
        exact (PrimeSpectrum.le_iff_specializes _ _).mpr hsp'
      have hq0_le : q0 ≤ (hWaff.primeIdealOf ⟨C.2.1.genericPoint, hηCW⟩).asIdeal := by
        intro a ha
        have ha0 : algebraMap Γ(D, W) (D.presheaf.stalk x) a = 0 := ha
        obtain ⟨⟨s, hs⟩, hsa⟩ :=
          (IsLocalization.map_eq_zero_iff (hWaff.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl
            (D.presheaf.stalk x) a).mp ha0
        have hs_not : s ∉ (hWaff.primeIdealOf ⟨C.2.1.genericPoint, hηCW⟩).asIdeal :=
          fun hmem => hs (hp_le hmem)
        have hmul : s * a ∈ (hWaff.primeIdealOf ⟨C.2.1.genericPoint, hηCW⟩).asIdeal := by
          rw [hsa]; exact Ideal.zero_mem _
        exact ((hWaff.primeIdealOf ⟨C.2.1.genericPoint, hηCW⟩).isPrime.mem_or_mem hmul).resolve_left
          hs_not
      have hy_spec : y ⤳ C.2.1.genericPoint := by
        have hsp : (⟨q0, hq0_prime⟩ : PrimeSpectrum Γ(D, W)) ⤳
            hWaff.primeIdealOf ⟨C.2.1.genericPoint, hηCW⟩ :=
          (PrimeSpectrum.le_iff_specializes _ _).mp hq0_le
        have hsp' := hsp.map hWaff.fromSpec.continuous
        rwa [hWaff.fromSpec_primeIdealOf ⟨C.2.1.genericPoint, hηCW⟩] at hsp'
      have hsub : C.1 ⊆ closure {y} := by
        rw [← hηC_cl]
        exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hy_spec))
          isClosed_closure
      exact C.2.eq_of_le isIrreducible_singleton.closure hsub
    intro Z hxZ
    exact Subtype.ext ((hcomp_eq Z hxZ).trans
      (hcomp_eq ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
        mem_irreducibleComponent).symm)
  -- Step 2: Locally around each x ∈ U, f.fromNormalization is an isomorphism.
  have hloc : ∀ x ∈ U, ∃ V : D.Opens, x ∈ V ∧ V ≤ U ∧ IsIso (f.fromNormalization ∣_ V) := by
    intro x hx
    obtain ⟨Z0, hxZ0, hZ0uniq⟩ := huniq x hx
    have hV : ∃ V : D.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U ∧
        (∀ Z : I, Z ≠ Z0 → Disjoint (V : Set D) Z.1) ∧ (V : Set D) ⊆ Z0.1 := by
      let other : Set (Set D) := {Z ∈ irreducibleComponents D | Z ≠ Z0.1}
      let bad : Set D := ⋃ Z ∈ other, Z
      have hother_fin : other.Finite := hIfin.subset fun _ h => h.1
      have hbad_cl : IsClosed bad :=
        hother_fin.isClosed_biUnion fun Z hZ =>
          isClosed_of_mem_irreducibleComponents Z hZ.1
      have hx_not_bad : x ∉ bad := by
        simp only [bad, Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro Z hZ hxZ
        exact hZ.2 (congrArg Subtype.val (hZ0uniq ⟨Z, hZ.1⟩ hxZ))
      let W0 : D.Opens := ⟨(U : Set D) \ bad, U.isOpen.sdiff hbad_cl⟩
      obtain ⟨V, hVaff, hxV, hVW⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp D.isBasis_affineOpens
          (U := W0) ⟨hx, hx_not_bad⟩
      refine ⟨V, hVaff, hxV, fun y hy => (hVW hy).1, ?_, ?_⟩
      · intro Z hne
        rw [Set.disjoint_left]
        intro y hyV hyZ
        exact (hVW hyV).2 (Set.mem_biUnion ⟨Z.2, fun h => hne (Subtype.ext h)⟩ hyZ)
      · intro y hyV
        have hcomp : ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩ = Z0 := by
          by_contra hne
          exact (hVW hyV).2 (Set.mem_biUnion
            ⟨irreducibleComponent_mem_irreducibleComponents y, fun h => hne (Subtype.ext h)⟩
            mem_irreducibleComponent)
        have : irreducibleComponent y = Z0.1 := congrArg Subtype.val hcomp
        exact this ▸ mem_irreducibleComponent
    obtain ⟨V, hVaff, hxV, hVU, hVdisj, hVsub⟩ := hV
    refine ⟨V, hxV, hVU, ?_⟩
    rw [isIso_morphismRestrict_iff_isIso_app _ hVaff, Scheme.Hom.fromNormalization_app _ hVaff]
    set η0 : D := Z0.2.1.genericPoint
    have hZ0cl : IsClosed Z0.1 := isClosed_of_mem_irreducibleComponents Z0.1 Z0.2
    have hη0_cl : closure {η0} = Z0.1 := Z0.2.1.closure_genericPoint hZ0cl
    have hηV : η0 ∈ V :=
      (specializes_iff_mem_closure.mpr (hη0_cl.symm ▸ hxZ0)).mem_open V.isOpen hxV
    have hp0_bot : (hVaff.primeIdealOf ⟨η0, hηV⟩).asIdeal = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      have ha_all : ∀ P : PrimeSpectrum Γ(D, V), a ∈ P.asIdeal := by
        intro P
        have hyV : hVaff.fromSpec P ∈ V := hVaff.range_fromSpec.subset ⟨P, rfl⟩
        have hyZ0 : hVaff.fromSpec P ∈ Z0.1 := hVsub hyV
        have hsp : η0 ⤳ hVaff.fromSpec P :=
          specializes_iff_mem_closure.mpr (hη0_cl.symm ▸ hyZ0)
        have hspV : (⟨η0, hηV⟩ : V) ⤳ ⟨hVaff.fromSpec P, hyV⟩ :=
          Topology.IsInducing.subtypeVal.specializes_iff.mp hsp
        have hPeq : hVaff.primeIdealOf ⟨hVaff.fromSpec P, hyV⟩ = P :=
          hVaff.fromSpec.isOpenEmbedding.injective (hVaff.fromSpec_primeIdealOf ⟨hVaff.fromSpec P, hyV⟩)
        have hsp' : hVaff.primeIdealOf ⟨η0, hηV⟩ ⤳ P := by
          rw [← hPeq]
          exact hspV.map hVaff.isoSpec.hom.continuous
        exact (PrimeSpectrum.le_iff_specializes _ _).mpr hsp' ha
      have ha_nil : a ∈ nilradical Γ(D, V) := by
        rw [nilradical_eq_sInf]
        exact Ideal.mem_sInf.mpr fun I hI => ha_all ⟨I, hI⟩
      have : IsReduced Γ(D, V) := inferInstance
      exact IsReduced.eq_zero a ha_nil
    have hbot_prime : (⊥ : Ideal Γ(D, V)).IsPrime :=
      hp0_bot ▸ (hVaff.primeIdealOf ⟨η0, hηV⟩).isPrime
    have : IsDomain Γ(D, V) := by
      have : Nontrivial Γ(D, V) :=
        ⟨⟨0, 1, fun h => hbot_prime.ne_top (eq_top_iff.mpr fun r _ => by
          rw [← mul_one r, ← h, mul_zero]; exact Ideal.zero_mem _)⟩⟩
      have : NoZeroDivisors Γ(D, V) := ⟨fun hab => by
        simpa [Ideal.mem_bot] using hbot_prime.mem_or_mem (show _ ∈ (⊥ : Ideal _) from hab)⟩
      exact NoZeroDivisors.to_isDomain _
    have : IsIntegrallyClosed Γ(D, V) := by
      refine hVaff.isIntegrallyClosed_iff_forall_stalk.mpr fun y hy => ?_
      have : IsRegularLocalRing (D.presheaf.stalk y) :=
        Scheme.isRegularAt_iff.mp (hreg y (hVU hy))
      have : IsRegularRing (D.presheaf.stalk y) :=
        TauCeti.isRegularRing_of_isRegularLocalRing
      exact TauCeti.IsRegularRing.isIntegrallyClosed (D.presheaf.stalk y)
    let := (f.app V).hom.toAlgebra
    have : IsFractionRing Γ(D, V) Γ(∐ S, f ⁻¹ᵁ V) := by
      let ι0 : S Z0 ⟶ ∐ S := Sigma.ι S Z0
      have : IsOpenImmersion ι0 := (sigmaOpenCover S).map_prop Z0
      have hpre : f ⁻¹ᵁ V = ι0.opensRange := by
        ext p
        obtain ⟨⟨Z, s⟩, rfl⟩ := (sigmaMk S).surjective p
        rw [sigmaMk_mk]
        constructor
        · intro hp
          have hηZV : Z.2.1.genericPoint ∈ V := by
            have hcomp : f (Sigma.ι S Z s) = D.fromSpecResidueField Z.2.1.genericPoint s := by
              rw [← Scheme.Hom.comp_apply]
              exact congrArg (fun g : S Z ⟶ D => g s) (Sigma.ι_comp_desc _ Z)
            change f (Sigma.ι S Z s) ∈ V at hp
            rwa [hcomp, Scheme.fromSpecResidueField_apply] at hp
          have hZeq : Z = Z0 := by
            by_contra hne
            have hZcl := isClosed_of_mem_irreducibleComponents Z.1 Z.2
            have hηZZ : Z.2.1.genericPoint ∈ Z.1 := by
              have hmem : Z.2.1.genericPoint ∈ closure {Z.2.1.genericPoint} :=
                subset_closure (Set.mem_singleton _)
              exact (Z.2.1.closure_genericPoint hZcl).subset hmem
            exact Set.disjoint_left.mp (hVdisj Z hne) hηZV hηZZ
          subst hZeq
          exact ⟨s, rfl⟩
        · rintro ⟨s', hs'⟩
          have hcomp : f (ι0 s') = D.fromSpecResidueField η0 s' := by
            rw [← Scheme.Hom.comp_apply]
            exact congrArg (fun g : S Z0 ⟶ D => g s') (Sigma.ι_comp_desc _ Z0)
          change f (Sigma.ι S Z s) ∈ V
          rw [← hs', hcomp, Scheme.fromSpecResidueField_apply]
          exact hηV
      have hcomp_eq : ι0 ≫ f = D.fromSpecResidueField η0 := Sigma.ι_comp_desc _ Z0
      have : IsIso (ι0.app (f ⁻¹ᵁ V)) := ι0.isIso_app (f ⁻¹ᵁ V) hpre.le
      have hopen_eq : (D.fromSpecResidueField η0) ⁻¹ᵁ V = ι0 ⁻¹ᵁ (f ⁻¹ᵁ V) := by
        rw [← Scheme.Hom.comp_preimage, hcomp_eq]
      let e1 : Γ(∐ S, f ⁻¹ᵁ V) ≅ Γ(S Z0, (D.fromSpecResidueField η0) ⁻¹ᵁ V) :=
        asIso (ι0.app (f ⁻¹ᵁ V)) ≪≫
          (S Z0).presheaf.mapIso (eqToIso hopen_eq).op
      let e2 : Γ(∐ S, f ⁻¹ᵁ V) ≅ D.residueField η0 :=
        e1 ≪≫ D.residueFieldSectionsIso η0 hηV
      have he2_comm : f.app V ≫ e2.hom = D.evaluation V η0 hηV := by
        have h1 : f.app V ≫ e1.hom = (D.fromSpecResidueField η0).app V := by
          dsimp only [e1, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.op_hom]
          rw [← Category.assoc, ← Scheme.Hom.comp_app]
          exact (Scheme.Hom.congr_app hcomp_eq.symm V).symm
        dsimp only [e2, Iso.trans_hom]
        rw [← Category.assoc, h1]
        exact Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom η0 hηV
      -- Show D.presheaf.stalk η0 is a fraction ring of Γ(D, V), so D.residue η0 is an iso.
      let := D.presheaf.algebra_section_stalk ⟨η0, hηV⟩
      have := hVaff.isLocalization_stalk ⟨η0, hηV⟩
      have hpc : (hVaff.primeIdealOf ⟨η0, hηV⟩).asIdeal.primeCompl = nonZeroDivisors Γ(D, V) := by
        ext r
        simp [hp0_bot, mem_nonZeroDivisors_iff_ne_zero]
      have : IsFractionRing Γ(D, V) (D.presheaf.stalk η0) := by
        unfold IsFractionRing
        rwa [← hpc]
      have hres_bij : Function.Bijective (D.residue η0).hom := by
        refine ⟨?_, IsLocalRing.residue_surjective⟩
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨⟨a, b⟩, hz_eq⟩ :=
          IsLocalization.mk'_surjective (nonZeroDivisors Γ(D, V)) z
        dsimp only at hz_eq
        subst hz_eq
        by_contra hne
        have ha0 : a ≠ 0 := by
          intro ha
          apply hne
          rw [ha, IsLocalization.mk'_zero]
        have ha_mem : a ∈ nonZeroDivisors Γ(D, V) :=
          mem_nonZeroDivisors_iff_ne_zero.mpr ha0
        have hu_a : IsUnit (algebraMap Γ(D, V) (D.presheaf.stalk η0) a) :=
          IsLocalization.map_units (D.presheaf.stalk η0) ⟨a, ha_mem⟩
        have hu_z : IsUnit (IsLocalization.mk' (D.presheaf.stalk η0) a b) :=
          isUnit_of_mul_isUnit_right (x := algebraMap Γ(D, V) (D.presheaf.stalk η0) b.1)
            (by rw [IsLocalization.mk'_spec' (M := nonZeroDivisors Γ(D, V))]; exact hu_a)
        have hmem_max : IsLocalization.mk' (D.presheaf.stalk η0) a b ∈
            IsLocalRing.maximalIdeal (D.presheaf.stalk η0) :=
          (IsLocalRing.residue_eq_zero_iff _).mp hz
        exact (IsLocalRing.notMem_maximalIdeal.mpr hu_z) hmem_max
      have : IsIso (D.residue η0) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr hres_bij
      let e3 : D.presheaf.stalk η0 ≅ Γ(∐ S, f ⁻¹ᵁ V) :=
        asIso (D.residue η0) ≪≫ e2.symm
      have he3_comm : D.presheaf.germ V η0 hηV ≫ e3.hom = f.app V := by
        dsimp only [e3, Iso.trans_hom, asIso_hom, Iso.symm_hom]
        rw [← Category.assoc, D.germ_residue η0 hηV, Iso.comp_inv_eq]
        exact he2_comm.symm
      exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors Γ(D, V))
        (AlgEquiv.ofRingEquiv (e := e3.commRingCatIsoToRingEquiv) fun a => by
          change e3.hom (D.presheaf.germ V η0 hηV a) = f.app V a
          rw [← CommRingCat.comp_apply, he3_comm])
    have hbij : Function.Bijective
        (algebraMap Γ(D, V) (integralClosure Γ(D, V) Γ(∐ S, f ⁻¹ᵁ V))) := by
      refine ⟨fun a b hab => IsFractionRing.injective Γ(D, V) _ (congrArg Subtype.val hab),
        fun ⟨s, hs⟩ => ?_⟩
      obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs
      exact ⟨a, Subtype.ext (IsScalarTower.algebraMap_apply _ _ _ a).symm⟩
    have : IsIso (CommRingCat.ofHom (algebraMap Γ(D, V)
        (integralClosure Γ(D, V) Γ(∐ S, f ⁻¹ᵁ V)))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    infer_instance
  -- Step 3: Glue the local isomorphisms over U using Zariski locality at the target.
  choose V hxV hVU hViso using fun x : U => hloc x.1 x.2
  let W : U → U.toScheme.Opens := fun x => U.ι ⁻¹ᵁ V x
  have hcov : ⨆ x : U, W x = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hxV y⟩
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) W hcov]
  intro x
  have hW_img : U.ι ''ᵁ W x = V x := by
    ext y
    constructor
    · rintro ⟨⟨z, hz⟩, hzW, rfl⟩
      exact hzW
    · intro hy
      exact ⟨⟨y, hVU x hy⟩, hy, rfl⟩
  rw [MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _)
    (morphismRestrictRestrict f.fromNormalization U (W x) ≪≫
      morphismRestrictEq f.fromNormalization hW_img)]
  exact hViso x

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry

end
