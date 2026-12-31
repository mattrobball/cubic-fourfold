module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_veronese_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- Necessity of the weight bounds: on the projective bundle of a linearized quasi-coherent sheaf
`E` over a base with trivial rank-one torus action, let a point `pt` map under the quadratic
Veronese embedding into the chart over an affine open `W` of the relative Proj of
`Sym (Sym² E)`. If a homogeneous section of `Sym (Sym² E)` over `W` of positive degree `d` has
rank-one character weight `d * r` for the induced linearization of `Sym² E` and lies outside the
homogeneous prime of that image point, then there are character weights `b` and `b'` of `E`
occurring at `pt` with `2 * b ≤ r ≤ 2 * b'`. -/
@[blueprint "weight_section_nonvanishing_bounds"]
theorem weightSection_nonvanishing_bounds {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    [SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) :
    let D₀ : QuasicoherentSheaf X := ⟨E, inferInstance⟩
    let D₂ : QuasicoherentSheaf X :=
      ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj E, inferInstance⟩
    let A := ((gradedSymmetricAlgebra X).obj D₂).obj
    ∀ (pt : E.projectiveBundle) (W : X.AffineZariskiSite)
      (z : Proj (A.gradedSectionsGrading W.toOpens)),
      A.relativeProjCover.f W z =
          (Stack.projectiveBundleIsoRelativeProj D₂).hom (quadraticVeroneseMap D₀ pt) →
      ∀ (r : ℤ) (d : ℕ), 0 < d →
      ∀ t ∈ symmetricCoordinateWeight p D₂ (sym2Linearization p E L) W.toOpens d
          (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ ((d : ℤ) * r)),
        DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) d t ∉ z.asHomogeneousIdeal.toIdeal →
        ∃ b ∈ occurringCharacterWeights p E L haq Wd pt,
          ∃ b' ∈ occurringCharacterWeights p E L haq Wd pt, 2 * b ≤ r ∧ r ≤ 2 * b' := by
  intro D₀ D₂ A pt W z hz r d hd t ht ht_z
  classical
  have hπ : E.projectiveBundleπ pt ∈ W.toOpens := by
    have hmem : A.relativeProjToBase (A.relativeProjCover.f W z) ∈ W.toOpens := by
      have hpoint : A.relativeProjToBase (A.relativeProjCover.f W z) =
          W.property.fromSpec
            (Proj.toSpecCoeff (A.gradedSectionsGrading W.toOpens) z) := by
        have h := A.relativeProjCover_f_relativeProjToBase W
        exact congrFun (congrArg (fun f => f.base) h) z
      rw [hpoint]
      exact ((W.property.isoSpec.inv)
        (Proj.toSpecCoeff (A.gradedSectionsGrading W.toOpens) z)).2
    have h2 := congrArg (fun f => f (quadraticVeroneseMap D₀ pt))
      (Stack.projectiveBundleIsoRelativeProj_toBase D₂)
    simp only [Scheme.Hom.comp_apply] at h2
    have h3 := congrArg (fun f => f pt) (quadraticVeroneseMap_overBase D₀)
    simp only [Scheme.Hom.comp_apply] at h3
    rw [hz] at hmem
    rw [h2, h3] at hmem
    exact hmem
  obtain ⟨qW, hqW⟩ : ∃ qW : affineProjectiveBundle Γ(X, W.toOpens) Γ(E, W.toOpens),
      (projectiveBundleGluingData E).cover.f ⟨W.toOpens, W.property⟩ qW = pt := by
    have hmem : pt ∈ Set.range (colimit.ι (projectiveBundleGluingData E).functor
        ⟨W.toOpens, W.property⟩) := by
      rw [← (projectiveBundleGluingData E).preimage_toBase_eq_range_ι
        ⟨W.toOpens, W.property⟩]
      exact ⟨⟨E.projectiveBundleπ pt, hπ⟩, rfl⟩
    obtain ⟨qW, hqW⟩ := hmem
    refine ⟨qW, ?_⟩
    have hcov := (projectiveBundleGluingData E).cover_f ⟨W.toOpens, W.property⟩
    rw [hcov]
    exact hqW
  obtain ⟨T, hThomog, hTnotmem, hTeq⟩ :=
    veroneseImageSection_notMem_chartPrime E pt W z hz qW hqW d t ht_z
  letI : X.Over (S[R]) := ⟨p⟩
  letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U ↦
    letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  letI : SMulCommClass R Γ(X, W.toOpens)
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩) :=
    ⟨fun r b m ↦ by
      show (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
          (Opposite.op W.toOpens)).hom r) • (b • m) =
        b • (((( @Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
          (Opposite.op W.toOpens)).hom r) • m)
      rw [← mul_smul, ← mul_smul, mul_comm]⟩
  obtain ⟨ρ0, κ0, hρB0, hρincl0, hκ10, hκ20⟩ :=
    exists_symmetricWeightCoaction_data p E L haq Wd W
  letI : Algebra R Γ(X, W.toOpens) :=
    RingHom.toAlgebra ((X.baseRingToStructurePresheaf R).app (op W.toOpens)).hom
  letI : Module R Γ(E, W.toOpens) :=
    Module.compHom _ ((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
      (op W.toOpens)).hom
  letI : IsScalarTower R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    ⟨fun r b m ↦ by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_smul]
      rfl⟩
  letI : SMulCommClass R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    ⟨fun r b m ↦ smul_comm (algebraMap R Γ(X, W.toOpens) r) b m⟩
  letI : Algebra R (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) :=
    Algebra.compHom _ (algebraMap R Γ(X, W.toOpens))
  letI : Module R (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) := Algebra.toModule
  let ρ : Γ(E, W.toOpens) →ₗ[R] Γ(E, W.toOpens) ⊗[R]
      MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) := ρ0
  have hρB : ∀ (b : Γ(X, W.toOpens)) (m : Γ(E, W.toOpens)), ρ (b • m) = b • ρ m := hρB0
  have hρincl : ∀ (b : ℤ) (s : Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
      ρ (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s) =
        Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s ⊗ₜ[R]
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R) :=
    fun b s ↦ hρincl0 b s
  obtain ⟨sfin, Tw, hTeqsum, hTwmem, hTwzero⟩ :=
    exists_weightMonomial_decomposition p E L haq Wd W hThomog
  have hcoactT : symmetricWeightCoaction ρ hρB T =
      T ⊗ₜ[R] MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) ((d : ℤ) * r))) (1 : R) :=
    symmetricWeightCoaction_eq_tmul_of_veroneseImageSection p E L haq Wd W ρ κ0 hρB
      hκ10 hκ20 d r t ht T hTeq
  have hχinj : Function.Injective
      (fun b : ℤ ↦ Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) := by
    intro a b hab
    have h2 := congrArg Multiplicative.toAdd hab
    simp only [toAdd_ofAdd] at h2
    have h3 := Finsupp.ext_iff.mp h2 0
    simpa using h3
  have hTw0 : ∀ w : ℤ, w ≠ (d : ℤ) * r → Tw w = 0 := by
    intro w hw
    by_cases hwfin : w ∈ sfin
    · have heig : ∀ u : ℤ, symmetricWeightCoaction ρ hρB (Tw u) =
          Tw u ⊗ₜ[R] MonoidAlgebra.single
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) u)) (1 : R) :=
        fun u ↦ symmetricWeightCoaction_eq_tmul_of_mem_weightMonomialSpan p E L haq Wd W ρ
          hρB hρincl (hTwmem u)
      have hcomp := congrArg (LinearMap.tensorComponent (TauCeti.Comodule.monoidCoeff R
          (TauCeti.SplitTorus.characterGroup (Fin 1))
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w)))) hcoactT
      simp only [hTeqsum, map_sum, heig, LinearMap.tensorComponent_tmul,
        TauCeti.Comodule.monoidCoeff_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, TensorProduct.sum_tmul] at hcomp
      have hL := map_sum (LinearMap.tensorComponent (TauCeti.Comodule.monoidCoeff R
            (TauCeti.SplitTorus.characterGroup (Fin 1))
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w))))
          (fun x ↦ Tw x ⊗ₜ[R] MonoidAlgebra.single
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) x)) (1 : R)) sfin
      have hR := map_sum (LinearMap.tensorComponent (TauCeti.Comodule.monoidCoeff R
            (TauCeti.SplitTorus.characterGroup (Fin 1))
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w))))
          (fun x ↦ Tw x ⊗ₜ[R] MonoidAlgebra.single
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) ((d : ℤ) * r))) (1 : R)) sfin
      have hcomp2 := hL.symm.trans (hcomp.trans hR)
      simp only [LinearMap.tensorComponent_tmul, TauCeti.Comodule.monoidCoeff_apply,
        MonoidAlgebra.coeff_single] at hcomp2
      have hcoeff : ∀ u : ℤ, TauCeti.Comodule.monoidCoeff R
            (TauCeti.SplitTorus.characterGroup (Fin 1))
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w))
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) u)) (1 : R)) =
          if u = w then 1 else 0 := by
        intro u
        have h1 := TauCeti.Comodule.monoidCoeff_apply R
          (TauCeti.SplitTorus.characterGroup (Fin 1))
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w))
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) u)) (1 : R))
        rw [h1]
        simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hu : u = w
        · subst hu
          rw [if_pos rfl]
          exact Finsupp.single_eq_same
        · rw [if_neg hu]
          exact Finsupp.single_eq_of_ne ((hχinj.ne_iff).mpr (Ne.symm hu))
      have hsumL : (∑ u ∈ sfin, TauCeti.Comodule.monoidCoeff R
            (TauCeti.SplitTorus.characterGroup (Fin 1))
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w))
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) u)) (1 : R)) • Tw u) =
          ∑ u ∈ sfin, (if u = w then (1 : R) else 0) • Tw u :=
        Finset.sum_congr rfl (fun u _ ↦ by rw [hcoeff u])
      have hsumR : (∑ u ∈ sfin, TauCeti.Comodule.monoidCoeff R
            (TauCeti.SplitTorus.characterGroup (Fin 1))
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w))
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) ((d : ℤ) * r))) (1 : R)) • Tw u) =
          ∑ u ∈ sfin, (if (d : ℤ) * r = w then (1 : R) else 0) • Tw u :=
        Finset.sum_congr rfl (fun u _ ↦ by rw [hcoeff ((d : ℤ) * r)])
      have hcomp3 := (hsumL.symm.trans hcomp2).trans hsumR
      rw [Finset.sum_eq_single_of_mem w hwfin
        (fun u _ huw ↦ by simp only [huw, ↓reduceIte]; exact zero_smul R _)] at hcomp3
      simp only [show ¬((d : ℤ) * r = w) from fun h ↦ hw h.symm, ↓reduceIte] at hcomp3
      have e2 : (∑ x ∈ sfin, (0 : R) • Tw x) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ zero_smul R _
      exact (one_smul R (Tw w)).symm.trans (hcomp3.trans e2)
    · exact hTwzero w hwfin
  have hTdr : T = Tw ((d : ℤ) * r) := by
    by_cases hdr : (d : ℤ) * r ∈ sfin
    · rw [hTeqsum, Finset.sum_eq_single_of_mem _ hdr]
      intro u _ hu
      exact hTw0 u hu
    · exfalso
      have hT0 : T = 0 := by
        rw [hTeqsum]
        apply Finset.sum_eq_zero
        intro u hu
        exact hTw0 u (fun h ↦ hdr (h ▸ hu))
      exact hTnotmem (hT0 ▸ Ideal.zero_mem _)
  simp only [weightMonomialSpan_eq_span] at hTwmem
  obtain ⟨e, hemono, henotmem⟩ : ∃ e ∈ {x | ∃ l : List (Σ b : ℤ,
        Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
      l.length = 2 * d ∧ (l.map Sigma.fst).sum = (d : ℤ) * r ∧
      (l.map fun a ↦ SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
        (Scheme.Modules.Hom.app (Wd.summand a.1).ι W.toOpens a.2)).prod = x},
      e ∉ qW.asHomogeneousIdeal.toIdeal := by
    by_contra hcon
    push_neg at hcon
    apply hTnotmem
    rw [hTdr]
    have hle : Submodule.span Γ(X, W.toOpens) {x | ∃ l : List (Σ b : ℤ,
          Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
        l.length = 2 * d ∧ (l.map Sigma.fst).sum = (d : ℤ) * r ∧
        (l.map fun a ↦ SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
          (Scheme.Modules.Hom.app (Wd.summand a.1).ι W.toOpens a.2)).prod = x} ≤
        (qW.asHomogeneousIdeal.toIdeal).restrictScalars Γ(X, W.toOpens) :=
      Submodule.span_le.mpr (fun x hx ↦ hcon x hx)
    exact hle (hTwmem ((d : ℤ) * r))
  obtain ⟨l, hllen, hlsum, hlprod⟩ := hemono
  have hfactor : ∀ a ∈ l, SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
      (Scheme.Modules.Hom.app (Wd.summand a.1).ι W.toOpens a.2) ∉
      qW.asHomogeneousIdeal.toIdeal := by
    intro a ha
    by_contra hmem
    apply henotmem
    rw [← hlprod]
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    simp only [List.map_append, List.prod_append]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hmem)
  have hocc : ∀ a ∈ l, a.1 ∈ occurringCharacterWeights p E L haq Wd pt := by
    intro a ha
    obtain ⟨b, s⟩ := a
    exact (mem_occurringCharacterWeights_iff p E L haq Wd pt b).mpr
      ⟨⟨W.toOpens, W.property⟩, qW, hqW, s, hfactor ⟨b, s⟩ ha⟩
  have hne : l.map Sigma.fst ≠ [] := by
    intro hnil
    have : (l.map Sigma.fst).length = 0 := by simp [hnil]
    simp [List.length_map, hllen] at this
    omega
  obtain ⟨bmin, hbmin_mem, hbmin_le⟩ :=
    Finset.exists_min_image (l.map Sigma.fst).toFinset id
      ((List.toFinset_nonempty_iff _).mpr hne)
  obtain ⟨bmax, hbmax_mem, hbmax_le⟩ :=
    Finset.exists_max_image (l.map Sigma.fst).toFinset id
      ((List.toFinset_nonempty_iff _).mpr hne)
  rw [List.mem_toFinset] at hbmin_mem hbmax_mem
  obtain ⟨amin, hamin_l, hamin⟩ := List.mem_map.mp hbmin_mem
  obtain ⟨amax, hamax_l, hamax⟩ := List.mem_map.mp hbmax_mem
  refine ⟨bmin, hamin ▸ hocc amin hamin_l, bmax, hamax ▸ hocc amax hamax_l, ?_, ?_⟩
  · have hbound := List.card_nsmul_le_sum (l.map Sigma.fst) bmin
      (fun x hx ↦ hbmin_le x ((List.mem_toFinset).mpr hx))
    rw [hlsum, List.length_map, hllen, nsmul_eq_mul] at hbound
    have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
    have h2 : (d : ℤ) * (2 * bmin) ≤ (d : ℤ) * r := by
      push_cast at hbound ⊢
      linarith [hbound]
    exact le_of_mul_le_mul_left h2 hdpos
  · have hbound := List.sum_le_card_nsmul (l.map Sigma.fst) bmax
      (fun x hx ↦ hbmax_le x ((List.mem_toFinset).mpr hx))
    rw [hlsum, List.length_map, hllen, nsmul_eq_mul] at hbound
    have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
    have h2 : (d : ℤ) * r ≤ (d : ℤ) * (2 * bmax) := by
      push_cast at hbound ⊢
      linarith [hbound]
    exact le_of_mul_le_mul_left h2 hdpos

end HodgeAtoms
