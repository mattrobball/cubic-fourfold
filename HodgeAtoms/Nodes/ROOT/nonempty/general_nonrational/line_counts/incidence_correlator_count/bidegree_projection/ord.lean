module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts_public.hOpenOfCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.L.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.hW_int
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWNoeth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical

lemma hFuncEqXDiv (m n : ℕ) (j : Fin (m + 1)) (r : Fin (n + 1))
    (hψ_cond : (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin n)).toRingHom) ≫
        ProjectiveSpace.chart j.castSucc) ≫ (P (m + 1)).hom =
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inr : Fin n → Fin (m + 1) ⊕ Fin n)).toRingHom) ≫
        ProjectiveSpace.chart r) ≫ (P n).hom) :
    let X := W (m + 1) n
    let pr1 : X ⟶ (P (m + 1)).left := pullback.fst (P (m + 1)).hom (P n).hom
    let Uj := ProjectiveSpace.U (m + 1) ℂ j.castSucc
    let R := MvPolynomial (Fin (m + 1) ⊕ Fin n) ℂ
    let ψ : Spec (CommRingCat.of R) ⟶ X :=
      pullback.lift
        (Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inl).toRingHom) ≫ ProjectiveSpace.chart j.castSucc)
        (Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr).toRingHom) ≫ ProjectiveSpace.chart r)
        hψ_cond
    haveI : IsOpenImmersion ψ := (hOpenOfCharts (m + 1) n j.castSucc r hψ_cond).1
    haveI : IsDominant ψ := by
      refine ⟨?_⟩
      rw [denseRange_iff_closure_range, ← dense_iff_closure_eq, dense_iff_inter_open]
      intro U hU hUne
      have hne : (Set.range ψ).Nonempty := ⟨ψ ⟨⊥, Ideal.isPrime_bot⟩, Set.mem_range_self _⟩
      obtain ⟨z, _, hzU, hzR⟩ := PreirreducibleSpace.isPreirreducible_univ U (Set.range ψ)
        hU ψ.isOpenEmbedding.isOpen_range (by simpa using hUne) (by simpa using hne)
      exact ⟨z, hzU, hzR⟩
    haveI : Nonempty (pr1 ⁻¹ᵁ Uj : X.Opens) :=
      ⟨⟨ψ ⟨⊥, Ideal.isPrime_bot⟩,
        ((hOpenOfCharts (m + 1) n j.castSucc r hψ_cond).2 ▸ Set.mem_range_self _).1⟩⟩
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap ψ) (X.germToFunctionField (pr1 ⁻¹ᵁ Uj)
        (pr1.app Uj (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1))))) =
      (Spec (CommRingCat.of R)).germToFunctionField ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (MvPolynomial.X (Sum.inl (Fin.last m)))) := by
  intro X pr1 Uj R ψ
  haveI : IsOpenImmersion ψ := (hOpenOfCharts (m + 1) n j.castSucc r hψ_cond).1
  have hψ_range := (hOpenOfCharts (m + 1) n j.castSucc r hψ_cond).2
  haveI : IsDominant ψ := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range, ← dense_iff_closure_eq, dense_iff_inter_open]
    intro U hU hUne
    have hne : (Set.range ψ).Nonempty := ⟨ψ ⟨⊥, Ideal.isPrime_bot⟩, Set.mem_range_self _⟩
    obtain ⟨z, _, hzU, hzR⟩ := PreirreducibleSpace.isPreirreducible_univ U (Set.range ψ)
      hU ψ.isOpenEmbedding.isOpen_range (by simpa using hUne) (by simpa using hne)
    exact ⟨z, hzU, hzR⟩
  haveI : Nonempty (pr1 ⁻¹ᵁ Uj : X.Opens) :=
    ⟨⟨ψ ⟨⊥, Ideal.isPrime_bot⟩, (hψ_range ▸ Set.mem_range_self _).1⟩⟩
  let f₁ : MvPolynomial (Fin (m + 1)) ℂ →+* R := (MvPolynomial.rename Sum.inl).toRingHom
  let xLast : R := MvPolynomial.X (Sum.inl (Fin.last m))
  rw [← ConcreteCategory.comp_apply, ψ.germToFunctionField_functionFieldMap (pr1 ⁻¹ᵁ Uj),
    ConcreteCategory.comp_apply]
  have hTop : ψ ⁻¹ᵁ (pr1 ⁻¹ᵁ Uj) = ⊤ := by
    apply le_antisymm le_top
    intro u _
    have hu := hψ_range ▸ Set.mem_range_self u
    exact hu.1
  have hRes : ∀ (U : (Spec (CommRingCat.of R)).Opens) (hU : U = ⊤) (s : Γ(Spec (CommRingCat.of R), U)),
      haveI : Nonempty U := hU ▸ inferInstance
      (Spec (CommRingCat.of R)).germToFunctionField U s =
        (Spec (CommRingCat.of R)).germToFunctionField ⊤
          ((Spec (CommRingCat.of R)).presheaf.map (eqToHom hU.symm).op s) := by
    rintro U rfl s
    simp
  rw [hRes _ hTop]
  congr 1
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 2)) ℂ
  let φRing : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j.castSucc) →+* R :=
    f₁.comp (MvPolynomial.awayXEquiv ℂ j.castSucc).symm.toRingHom
  have hFst : ψ ≫ pr1 = Spec.map (CommRingCat.ofHom φRing) ≫
      Proj.awayι 𝒜 (MvPolynomial.X j.castSucc)
        (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos := by
    change pullback.lift _ _ hψ_cond ≫ pullback.fst _ _ = _
    erw [pullback.lift_fst]
    rw [ProjectiveSpace.chart, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hAwayLe : ⊤ ≤ Proj.awayι 𝒜 (MvPolynomial.X j.castSucc)
      (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos ⁻¹ᵁ Uj := by
    intro u _
    change Proj.awayι 𝒜 (MvPolynomial.X j.castSucc) _ _ u ∈ ProjectiveSpace.U (m + 1) ℂ j.castSucc
    rw [ProjectiveSpace.U, ← Proj.opensRange_awayι]
    exact Set.mem_range_self _
  have hAppCongr : ∀ {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g) (U : B.Opens) (V : A.Opens)
      (h1 : V ≤ f ⁻¹ᵁ U), f.appLE U V h1 = g.appLE U V (h ▸ h1) := by
    rintro A B f _ rfl U V h1; rfl
  have hAwayApp : Proj.awayToSection 𝒜 (MvPolynomial.X j.castSucc) ≫
      (Proj.awayι 𝒜 (MvPolynomial.X j.castSucc)
        (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).appLE Uj ⊤ hAwayLe =
      (Scheme.ΓSpecIso _).inv := by
    rw [hAppCongr (Proj.basicOpenIsoSpec_inv_ι 𝒜 (MvPolynomial.X j.castSucc)
      (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).symm]
    rw [← Scheme.Hom.appLE_comp_appLE (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j.castSucc)
      (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).inv
      (Proj.basicOpen 𝒜 (MvPolynomial.X j.castSucc)).ι Uj ⊤ ⊤
      (Proj.basicOpen 𝒜 (MvPolynomial.X j.castSucc)).ι_preimage_self.ge le_top]
    have hTopIso : (Proj.basicOpen 𝒜 (MvPolynomial.X j.castSucc)).ι.appLE Uj ⊤
        (Proj.basicOpen 𝒜 (MvPolynomial.X j.castSucc)).ι_preimage_self.ge =
        (Proj.basicOpen 𝒜 (MvPolynomial.X j.castSucc)).topIso.inv := by
      simp only [Scheme.Opens.topIso_inv]
      rfl
    have hInvTop : (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j.castSucc)
        (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).inv.appLE ⊤ ⊤ le_top =
        (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j.castSucc)
          (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).inv.app ⊤ :=
      Scheme.Hom.appLE_eq_app _
    rw [hTopIso, hInvTop]
    have hIso := Proj.basicOpenToSpec_app_top 𝒜 (MvPolynomial.X j.castSucc)
    rw [← Proj.basicOpenIsoSpec_hom 𝒜 (MvPolynomial.X j.castSucc)
      (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos] at hIso
    have hInv := congrArg (fun g => (Scheme.ΓSpecIso _).inv ≫ g ≫
      (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j.castSucc)
        (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).inv.app ⊤) hIso
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at hInv
    have hCancel : (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j.castSucc)
        (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).hom.app ⊤ ≫
        (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j.castSucc)
          (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).inv.app ⊤ = 𝟙 _ := by
      change ((Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j.castSucc)
        (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).inv ≫
        (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j.castSucc)
          (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).hom).app ⊤ = 𝟙 _
      rw [Iso.inv_hom_id]; simp
    erw [hCancel, Category.comp_id] at hInv
    exact hInv.symm
  have hCompApp : (Spec (CommRingCat.of R)).presheaf.map (eqToHom hTop.symm).op
      (ψ.app (pr1 ⁻¹ᵁ Uj) (pr1.app Uj (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1))))) =
      ((ψ ≫ pr1).appLE Uj ⊤ hTop.ge) (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1))) := rfl
  rw [hCompApp]
  erw [hAppCongr hFst]
  have hSplit := (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom φRing))
    (Proj.awayι 𝒜 (MvPolynomial.X j.castSucc)
      (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos)
    Uj ⊤ ⊤ hAwayLe le_top).symm
  erw [hSplit]
  change ((Spec.map (CommRingCat.ofHom φRing)).appLE ⊤ ⊤ le_top)
    (((Proj.awayToSection 𝒜 (MvPolynomial.X j.castSucc) ≫
      (Proj.awayι 𝒜 (MvPolynomial.X j.castSucc)
        (MvPolynomial.X_mem_homogeneousSubmodule_one j.castSucc) Nat.one_pos).appLE Uj ⊤ hAwayLe))
      (MvPolynomial.awayXDiv ℂ j.castSucc (Fin.last (m + 1)))) = _
  rw [hAwayApp]
  have hNat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φRing))
    (MvPolynomial.awayXDiv ℂ j.castSucc (Fin.last (m + 1)))
  have hAppTop : (Spec.map (CommRingCat.ofHom φRing)).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom φRing)).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [hAppTop]
  refine hNat.symm.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).inv ?_)
  have hSucc : j.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)),
      Fin.succ_last]
  have h1 : (MvPolynomial.awayXEquiv ℂ j.castSucc).symm
      (MvPolynomial.awayXDiv ℂ j.castSucc (Fin.last (m + 1))) = MvPolynomial.X (Fin.last m) := by
    apply (MvPolynomial.awayXEquiv ℂ j.castSucc).injective
    rw [RingEquiv.apply_symm_apply]
    change _ = MvPolynomial.toAwayX ℂ j.castSucc (MvPolynomial.X (Fin.last m))
    rw [MvPolynomial.toAwayX_X, hSucc]
  change f₁ ((MvPolynomial.awayXEquiv ℂ j.castSucc).symm
    (MvPolynomial.awayXDiv ℂ j.castSucc (Fin.last (m + 1)))) = xLast
  rw [h1]
  simp [f₁, xLast]

lemma hOrdXDiv (m n : ℕ) (j : Fin (m + 1)) (x : W (m + 1) n)
    (hi : pullback.fst (P (m + 1)).hom (P n).hom x ∈ ProjectiveSpace.U (m + 1) ℂ j.castSucc) :
    haveI : Nonempty (pullback.fst (P (m + 1)).hom (P n).hom ⁻¹ᵁ
      ProjectiveSpace.U (m + 1) ℂ j.castSucc : (W (m + 1) n).Opens) := ⟨⟨x, hi⟩⟩
    (W (m + 1) n).ord
      ((W (m + 1) n).germToFunctionField
        (pullback.fst (P (m + 1)).hom (P n).hom ⁻¹ᵁ ProjectiveSpace.U (m + 1) ℂ j.castSucc)
        ((pullback.fst (P (m + 1)).hom (P n).hom).app (ProjectiveSpace.U (m + 1) ℂ j.castSucc)
          (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1))))) x =
      (AlgebraicCycle.map (ιL m n) height height
        (Function.locallyFinsuppWithin.single (genericPoint (W m n)) 1)) x := by
  let X := W (m + 1) n
  let Z := W m n
  let pr1 : X ⟶ (P (m + 1)).left := pullback.fst (P (m + 1)).hom (P n).hom
  let pr2 : X ⟶ (P n).left := pullback.snd (P (m + 1)).hom (P n).hom
  let Uj := ProjectiveSpace.U (m + 1) ℂ j.castSucc
  have : Nonempty (pr1 ⁻¹ᵁ Uj : X.Opens) := ⟨⟨x, hi⟩⟩
  have hXdim : topologicalKrullDim X = ((m + n + 1 : ℕ) : WithBot ℕ∞) := by
    simpa [X, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hW_dim (m + 1) n
  have hZdim : topologicalKrullDim Z = ((m + n : ℕ) : WithBot ℕ∞) := hW_dim m n
  have hMemR : pr2 x ∈ ⨆ r : Fin (n + 1), ProjectiveSpace.U n ℂ r := by
    rw [ProjectiveSpace.iSup_U]; trivial
  obtain ⟨r, hr⟩ := Opens.mem_iSup.mp hMemR
  let R := MvPolynomial (Fin (m + 1) ⊕ Fin n) ℂ
  let R' := MvPolynomial (Fin m ⊕ Fin n) ℂ
  let f₁ : MvPolynomial (Fin (m + 1)) ℂ →+* R := (MvPolynomial.rename Sum.inl).toRingHom
  let f₂ : MvPolynomial (Fin n) ℂ →+* R := (MvPolynomial.rename Sum.inr).toRingHom
  let g₁ : MvPolynomial (Fin m) ℂ →+* R' := (MvPolynomial.rename Sum.inl).toRingHom
  let g₂ : MvPolynomial (Fin n) ℂ →+* R' := (MvPolynomial.rename Sum.inr).toRingHom
  let killLeft : R →+* R' :=
    (MvPolynomial.aeval (Sum.elim (Fin.lastCases 0 (fun k => MvPolynomial.X (Sum.inl k)))
      (fun k => MvPolynomial.X (Sum.inr k))) : R →ₐ[ℂ] R').toRingHom
  have hψ_cond : (Spec.map (CommRingCat.ofHom f₁) ≫ ProjectiveSpace.chart j.castSucc) ≫ (P (m + 1)).hom =
      (Spec.map (CommRingCat.ofHom f₂) ≫ ProjectiveSpace.chart r) ≫ (P n).hom := by
    rw [hToSpec (m + 1), hToSpec n, Category.assoc, Category.assoc,
      ProjectiveSpace.chart_toSpec, ProjectiveSpace.chart_toSpec, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; ext c : 2; simp [f₁, f₂]
  let ψ : Spec (CommRingCat.of R) ⟶ X :=
    pullback.lift (Spec.map (CommRingCat.ofHom f₁) ≫ ProjectiveSpace.chart j.castSucc)
      (Spec.map (CommRingCat.ofHom f₂) ≫ ProjectiveSpace.chart r) hψ_cond
  have hψ'_cond : (Spec.map (CommRingCat.ofHom g₁) ≫ ProjectiveSpace.chart j) ≫ (P m).hom =
      (Spec.map (CommRingCat.ofHom g₂) ≫ ProjectiveSpace.chart r) ≫ (P n).hom := by
    rw [hToSpec m, hToSpec n, Category.assoc, Category.assoc,
      ProjectiveSpace.chart_toSpec, ProjectiveSpace.chart_toSpec, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; ext c : 2; simp [g₁, g₂]
  let ψ' : Spec (CommRingCat.of R') ⟶ Z :=
    pullback.lift (Spec.map (CommRingCat.ofHom g₁) ≫ ProjectiveSpace.chart j)
      (Spec.map (CommRingCat.ofHom g₂) ≫ ProjectiveSpace.chart r) hψ'_cond
  have hψ_open := (hOpenOfCharts (m + 1) n j.castSucc r hψ_cond).1
  have hψ_range := (hOpenOfCharts (m + 1) n j.castSucc r hψ_cond).2
  have hψ'_open := (hOpenOfCharts m n j r hψ'_cond).1
  have : IsOpenImmersion ψ := hψ_open
  have : IsOpenImmersion ψ' := hψ'_open
  have hψ'_dom : IsDominant ψ' := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range, ← dense_iff_closure_eq, dense_iff_inter_open]
    intro U hU hUne
    have hne : (Set.range ψ').Nonempty := ⟨ψ' ⟨⊥, Ideal.isPrime_bot⟩, Set.mem_range_self _⟩
    obtain ⟨z, _, hzU, hzR⟩ := PreirreducibleSpace.isPreirreducible_univ U (Set.range ψ')
      hU ψ'.isOpenEmbedding.isOpen_range (by simpa using hUne) (by simpa using hne)
    exact ⟨z, hzU, hzR⟩
  have hψ_dom : IsDominant ψ := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range, ← dense_iff_closure_eq, dense_iff_inter_open]
    intro U hU hUne
    have hne : (Set.range ψ).Nonempty := ⟨ψ ⟨⊥, Ideal.isPrime_bot⟩, Set.mem_range_self _⟩
    obtain ⟨z, _, hzU, hzR⟩ := PreirreducibleSpace.isPreirreducible_univ U (Set.range ψ)
      hU ψ.isOpenEmbedding.isOpen_range (by simpa using hUne) (by simpa using hne)
    exact ⟨z, hzU, hzR⟩
  have hw_mem : x ∈ Set.range ψ := by
    change x ∈ Set.range (pullback.lift _ _ hψ_cond)
    rw [hψ_range]; exact ⟨hi, hr⟩
  obtain ⟨p, hp⟩ := hw_mem
  suffices h : ∀ (y : W (m + 1) n), y = ψ p →
      X.ord (X.germToFunctionField (pr1 ⁻¹ᵁ Uj)
        (pr1.app Uj (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1))))) y =
      (AlgebraicCycle.map (ιL m n) height height
        (Function.locallyFinsuppWithin.single (genericPoint (W m n)) 1)) y from
    h x hp.symm
  rintro _ rfl
  let xLast : R := MvPolynomial.X (Sum.inl (Fin.last m))
  have hFuncEq :
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap ψ) (X.germToFunctionField (pr1 ⁻¹ᵁ Uj)
          (pr1.app Uj (ProjectiveSpace.xDiv j.castSucc (Fin.last (m + 1))))) =
        (Spec (CommRingCat.of R)).germToFunctionField ⊤
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv xLast) :=
    hFuncEqXDiv m n j r hψ_cond
  rw [← TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap ψ, hFuncEq]
  have hKer : RingHom.ker killLeft = Ideal.span {xLast} := hKerKillLeft m n
  have hP0_prime : (Ideal.span {xLast}).IsPrime := by
    rw [← hKer]; exact RingHom.ker_isPrime killLeft
  let P0 : Spec (CommRingCat.of R) := ⟨Ideal.span {xLast}, hP0_prime⟩
  have hChartHyp : ψ' ≫ ιL m n = Spec.map (CommRingCat.ofHom killLeft) ≫ ψ := by
    apply pullback.hom_ext
    · have hL : (ψ' ≫ ιL m n) ≫ pullback.fst (P (m + 1)).hom (P n).hom =
          Spec.map (CommRingCat.ofHom (g₁.comp (MvPolynomial.killLast ℂ m).toRingHom)) ≫
            ProjectiveSpace.chart j.castSucc := by
        dsimp only [ιL, ψ']
        rw [Category.assoc]
        erw [pullback.lift_fst]
        rw [← Category.assoc]
        erw [pullback.lift_fst]
        erw [Category.assoc, ProjectiveSpace.chart_comp_hyperplane, ← Category.assoc, ← Spec.map_comp]
        rfl
      have hR : (Spec.map (CommRingCat.ofHom killLeft) ≫ ψ) ≫ pullback.fst (P (m + 1)).hom (P n).hom =
          Spec.map (CommRingCat.ofHom (killLeft.comp f₁)) ≫
            ProjectiveSpace.chart j.castSucc := by
        dsimp only [ψ]
        rw [Category.assoc]
        erw [pullback.lift_fst]
        erw [← Category.assoc, ← Spec.map_comp]
        rfl
      rw [hL, hR]
      refine congrArg (· ≫ ProjectiveSpace.chart j.castSucc) (congrArg Spec.map ?_)
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        change MvPolynomial.rename _ (MvPolynomial.killLast ℂ m (MvPolynomial.C c)) =
          MvPolynomial.aeval _ (MvPolynomial.rename _ (MvPolynomial.C c))
        simp
      · intro k
        induction k using Fin.lastCases with
        | last =>
          change MvPolynomial.rename _ (MvPolynomial.killLast ℂ m (MvPolynomial.X (Fin.last m))) =
            MvPolynomial.aeval _ (MvPolynomial.rename _ (MvPolynomial.X (Fin.last m)))
          simp [MvPolynomial.killLast]
        | cast k =>
          change MvPolynomial.rename _ (MvPolynomial.killLast ℂ m (MvPolynomial.X k.castSucc)) =
            MvPolynomial.aeval _ (MvPolynomial.rename _ (MvPolynomial.X k.castSucc))
          simp [MvPolynomial.killLast]
    · have hL : (ψ' ≫ ιL m n) ≫ pullback.snd (P (m + 1)).hom (P n).hom =
          Spec.map (CommRingCat.ofHom g₂) ≫ ProjectiveSpace.chart r := by
        dsimp only [ιL, ψ']
        rw [Category.assoc]
        erw [pullback.lift_snd, pullback.lift_snd]
        rfl
      have hR : (Spec.map (CommRingCat.ofHom killLeft) ≫ ψ) ≫ pullback.snd (P (m + 1)).hom (P n).hom =
          Spec.map (CommRingCat.ofHom (killLeft.comp f₂)) ≫ ProjectiveSpace.chart r := by
        dsimp only [ψ]
        rw [Category.assoc]
        erw [pullback.lift_snd]
        erw [← Category.assoc, ← Spec.map_comp]
        rfl
      rw [hL, hR]
      refine congrArg (· ≫ ProjectiveSpace.chart r) (congrArg Spec.map ?_)
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        change MvPolynomial.rename _ (MvPolynomial.C c) =
          MvPolynomial.aeval _ (MvPolynomial.rename _ (MvPolynomial.C c))
        simp
      · intro k
        change MvPolynomial.rename _ (MvPolynomial.X k) =
          MvPolynomial.aeval _ (MvPolynomial.rename _ (MvPolynomial.X k))
        simp
  have hψP0 : ψ P0 = ιL m n (genericPoint Z) := by
    have hGenZ : ψ' (genericPoint (Spec (CommRingCat.of R'))) = genericPoint Z := by
      have hg := (genericPoint_spec (Spec (CommRingCat.of R'))).image ψ'.continuous
      rw [Set.image_univ, hψ'_dom.denseRange.closure_eq] at hg
      exact hg.eq (genericPoint_spec Z)
    rw [← hGenZ, ← Scheme.Hom.comp_apply, hChartHyp, Scheme.Hom.comp_apply]
    congr 1
    apply PrimeSpectrum.ext
    change Ideal.span {xLast} = Ideal.comap killLeft (genericPoint (Spec (CommRingCat.of R'))).asIdeal
    have hBot : (genericPoint (Spec (CommRingCat.of R'))).asIdeal = ⊥ := by
      let botPt : PrimeSpectrum R' := ⟨⊥, Ideal.isPrime_bot⟩
      have hIsGen : IsGenericPoint botPt (Set.univ : Set (PrimeSpectrum R')) := by
        rw [IsGenericPoint, PrimeSpectrum.closure_singleton]
        ext y; simp [botPt]
      exact congrArg PrimeSpectrum.asIdeal ((genericPoint_spec _).eq hIsGen)
    rw [hBot]
    exact hKer.symm
  have hMapMax : ∀ {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (e : A ≃+* B), (IsLocalRing.maximalIdeal A).map e.toRingHom = IsLocalRing.maximalIdeal B := by
    intro A B _ _ _ _ e
    ext b
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
      exact fun hu => ha (by simpa using hu.map e.symm.toRingHom)
    · intro hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hb ⊢
      exact fun hu => hb (by simpa using hu.map e.toRingHom)
  by_cases hp0 : p = P0
  · subst hp0
    rw [hψP0, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
      Function.locallyFinsuppWithin.single_apply, ite_eq_left rfl]
    have hP0_coheight : Order.coheight P0 = 1 := by
      have h1 : Order.coheight (ψ P0) = 1 := by
        rw [hψP0]
        have hcoZ : Order.coheight (genericPoint Z) = 0 :=
          Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y
        have hsumZ := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
          ℂ (genericPoint Z)
        have hsumX := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
          ℂ (ιL m n (genericPoint Z))
        simp only [hcoZ, WithBot.coe_zero, zero_add, hZdim] at hsumZ
        rw [Scheme.Hom.height_apply_eq_height (ιL m n), hXdim] at hsumX
        rw [hsumZ] at hsumX
        have hco_ne : Order.coheight (ιL m n (genericPoint Z)) ≠ ⊤ := by
          intro htop
          rw [htop] at hsumX
          have hTopAdd : (↑(⊤ : ℕ∞) + ↑(m + n : ℕ) : WithBot ℕ∞) = ↑(⊤ : ℕ∞) := by
            change (↑(⊤ : ℕ∞) + ↑((m + n : ℕ) : ℕ∞) : WithBot ℕ∞) = _
            rw [← WithBot.coe_add, top_add]
          rw [hTopAdd] at hsumX
          exact ENat.top_ne_natCast (m + n + 1) (WithBot.coe_injective hsumX)
        obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hco_ne
        rw [← hc] at hsumX
        have : c + (m + n) = m + n + 1 := by
          have hEq : (↑(c + (m + n)) : WithBot ℕ∞) = ↑(m + n + 1 : ℕ) := by
            simpa [WithBot.coe_add, Nat.cast_add] using hsumX
          exact Nat.cast_injective (WithBot.coe_injective hEq)
        rw [← hc]; exact_mod_cast (by omega : c = 1)
      exact (coheight_eq_of_isOpenImmersion ψ).symm.trans h1
    have hGermStalk :
        (Spec (CommRingCat.of R)).germToFunctionField ⊤
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv xLast) =
        algebraMap ((Spec (CommRingCat.of R)).presheaf.stalk P0)
          (Spec (CommRingCat.of R)).functionField
          ((Spec (CommRingCat.of R)).presheaf.germ ⊤ P0 trivial
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv xLast)) :=
      ((Spec (CommRingCat.of R)).algebraMap_germ_eq_germToFunctionField
        (U := ⊤) (x := P0) trivial _).symm
    rw [hGermStalk]
    apply TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one hP0_coheight specializes_rfl
    rw [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id]
    let P0' : PrimeSpectrum R := P0
    let eStalk : Localization.AtPrime P0'.asIdeal ≃+* ((Spec (CommRingCat.of R)).presheaf.stalk P0) :=
      (StructureSheaf.stalkIso R P0').toRingEquiv
    have hMax : (IsLocalRing.maximalIdeal (Localization.AtPrime P0'.asIdeal)).map eStalk.toRingHom =
        IsLocalRing.maximalIdeal ((Spec (CommRingCat.of R)).presheaf.stalk P0) :=
      hMapMax eStalk
    rw [← hMax, ← IsLocalization.AtPrime.map_eq_maximalIdeal P0'.asIdeal, Ideal.map_map]
    change Ideal.map (eStalk.toRingHom.comp (algebraMap R (Localization.AtPrime P0'.asIdeal)))
      (Ideal.span {xLast}) = _
    rw [Ideal.map_span, Set.image_singleton]
    congr 1; congr 1
    exact (StructureSheaf.stalkIso R P0').commutes xLast
  · have hNe : ψ p ≠ ιL m n (genericPoint Z) := by
      rw [← hψP0]; exact fun h => hp0 (ψ.isOpenEmbedding.injective h)
    refine Eq.trans ?_ (?_ : _ = (0 : ℤ)).symm
    swap
    · by_cases hMem : ψ p ∈ Set.range (ιL m n)
      · obtain ⟨z, hz⟩ := hMem
        rw [← hz, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
          Function.locallyFinsuppWithin.single_apply, ite_eq_right]
        intro hgz; exfalso; apply hNe; rw [← hz, hgz]
      · exact AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hMem
    by_cases hco : Order.coheight p = 1
    · have hxLast_notMem : xLast ∉ p.asIdeal := by
        intro hxMem
        have hle : P0.asIdeal ≤ p.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxMem)
        have hSpec : P0 ⤳ p := by
          rw [specializes_iff_mem_closure]
          let p0 : PrimeSpectrum R := P0
          let p1 : PrimeSpectrum R := p
          change p1 ∈ closure {p0}
          rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
          exact hle
        have hlt : p < P0 := ⟨hSpec, fun h => hp0 (Specializes.antisymm hSpec h).eq.symm⟩
        have hfin : Order.coheight P0 < ⊤ :=
          (Order.coheight_anti hlt.le).trans_lt (hco ▸ ENat.one_lt_top)
        have hmax : IsMax P0 := Order.coheight_eq_zero.mp <| Order.lt_one_iff.mp <|
          hco ▸ Order.coheight_strictAnti hlt hfin
        have hEqBot : P0 = genericPoint (Spec (CommRingCat.of R)) :=
          TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax hmax
        have hBotR : (genericPoint (Spec (CommRingCat.of R))).asIdeal = ⊥ := by
          let botPt : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
          have hIsGen : IsGenericPoint botPt (Set.univ : Set (PrimeSpectrum R)) := by
            rw [IsGenericPoint, PrimeSpectrum.closure_singleton]
            ext y; simp [botPt]
          exact congrArg PrimeSpectrum.asIdeal ((genericPoint_spec _).eq hIsGen)
        have hP0_bot : P0.asIdeal = ⊥ := (congrArg PrimeSpectrum.asIdeal hEqBot).trans hBotR
        have hxBot : xLast ∈ (⊥ : Ideal R) := hP0_bot ▸ Ideal.subset_span rfl
        exact MvPolynomial.X_ne_zero (R := ℂ) (Sum.inl (Fin.last m)) (Ideal.mem_bot.mp hxBot)
      have hGermStalk :
          (Spec (CommRingCat.of R)).germToFunctionField ⊤
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv xLast) =
          algebraMap ((Spec (CommRingCat.of R)).presheaf.stalk p)
            (Spec (CommRingCat.of R)).functionField
            ((Spec (CommRingCat.of R)).presheaf.germ ⊤ p trivial
              ((Scheme.ΓSpecIso (CommRingCat.of R)).inv xLast)) :=
        ((Spec (CommRingCat.of R)).algebraMap_germ_eq_germToFunctionField
          (U := ⊤) (x := p) trivial _).symm
      rw [hGermStalk]
      let p' : PrimeSpectrum R := p
      have hGen : (StructureSheaf.stalkIso R p').symm
          ((Spec (CommRingCat.of R)).presheaf.germ ⊤ p trivial
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv xLast)) =
          algebraMap R (Localization.AtPrime p'.asIdeal) xLast :=
        (StructureSheaf.stalkIso R p').symm.commutes xLast
      have hne0 : (Spec (CommRingCat.of R)).presheaf.germ ⊤ p trivial
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv xLast) ≠ 0 := by
        intro h0
        have h1 : algebraMap R (Localization.AtPrime p'.asIdeal) xLast = 0 := by
          rw [← hGen, h0]; exact map_zero _
        have hinj := IsLocalization.injective (Localization.AtPrime p'.asIdeal)
          (M := p'.asIdeal.primeCompl) (le_nonZeroDivisors_of_noZeroDivisors (fun h => h (zero_mem _)))
        exact (MvPolynomial.X_ne_zero (R := ℂ) (Sum.inl (Fin.last m)))
          (hinj (h1.trans (map_zero _).symm))
      rw [TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff hco specializes_rfl hne0]
      rw [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id]
      intro hMemMax
      letI : IsLocalRing ((structurePresheafInCommRingCat R).stalk p') :=
        inferInstanceAs (IsLocalRing ((Spec (CommRingCat.of R)).presheaf.stalk p))
      have hMap := Ideal.mem_map_of_mem (StructureSheaf.stalkIso R p').symm.toRingEquiv.toRingHom hMemMax
      change _ ∈ Ideal.map (StructureSheaf.stalkIso R p').symm.toRingEquiv.toRingHom
        (IsLocalRing.maximalIdeal ((structurePresheafInCommRingCat R).stalk p')) at hMap
      rw [hMapMax (StructureSheaf.stalkIso R p').symm.toRingEquiv] at hMap
      change (StructureSheaf.stalkIso R p').symm _ ∈ _ at hMap
      rw [hGen] at hMap
      exact (IsLocalRing.mem_maximalIdeal _).mp hMap
        (IsLocalization.map_units (Localization.AtPrime p'.asIdeal)
          (⟨xLast, hxLast_notMem⟩ : p'.asIdeal.primeCompl))
    · exact AlgebraicGeometry.Scheme.ord_eq_zero_of_coheight_neq_one hco _

end BidegProj
end
end HodgeAtoms
end
