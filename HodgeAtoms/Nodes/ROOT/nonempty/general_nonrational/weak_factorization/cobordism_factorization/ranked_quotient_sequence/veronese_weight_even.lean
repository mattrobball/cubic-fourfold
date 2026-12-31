module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_weight_square_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_weights_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_quotient_projective.symmetric_weight_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.occurring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.weight_spaces
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- A character weight met by the quadratic Veronese image of a projective bundle inside the
projective bundle of the symmetric square is even. -/
@[blueprint "HodgeAtoms.even_of_mem_projectiveWeightsOnImage_veronese"]
theorem even_of_mem_projectiveWeightsOnImage_veronese
    {K : Type} [Field K] [Infinite K] {X : Scheme.{0}} (p : X ⟶ S[K]) [ModObj (G[K]) (Over.mk p)]
    [SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[K]) p E)
    (haq : (Over.forget (S[K])).map (ModObj.smul (M := G[K]) (X := Over.mk p)) =
      (Over.forget (S[K])).map (snd (G[K]) (Over.mk p)))
    {Z : Scheme.{0}} (j : Z ⟶ Scheme.Modules.projectiveBundle E) (b : ℤ)
    (hb : b ∈ projectiveWeightsOnImage p ((SheafOfModules.symmetricPower X.sheaf 2).obj E)
      (sym2Linearization (G := G[K]) p E L) haq
      (j ≫ quadraticVeroneseMap (⟨E, inferInstance⟩ : QuasicoherentSheaf X))) : Even b := by
  obtain ⟨hqcb, y, ⟨x, rfl⟩, hy⟩ := hb
  let D₀ : QuasicoherentSheaf X := ⟨E, inferInstance⟩
  let E₂ : X.Modules := (SheafOfModules.symmetricPower X.sheaf 2).obj E
  let D₂ : QuasicoherentSheaf X := ⟨E₂, inferInstance⟩
  let L₂ := sym2Linearization (G := G[K]) p E L
  let A := ((gradedSymmetricAlgebra X).obj D₂).obj
  let Wd := CharacterWeightDecomposition.ofLinearization p E L haq
  let Wd₂ := CharacterWeightDecomposition.ofLinearization p E₂ L₂ haq
  let pt : E.projectiveBundle := j x
  have hqc : ∀ c : ℤ, ((Wd₂.summand c).toSheafOfModules).IsQuasicoherent :=
    (characterWeightSummand_projectiveBundle_closedImmersions p E₂ L₂ haq Wd₂).choose
  obtain ⟨y, hydef⟩ : ∃ y : E₂.projectiveBundle, y = quadraticVeroneseMap D₀ pt := ⟨_, rfl⟩
  have hocc : occurringCharacterWeights p E₂ L₂ haq Wd₂ y = {b} := by
    refine occurringCharacterWeights_of_summand_point p E₂ L₂ haq Wd₂ b hqc y ?_
    rw [hydef]
    exact hy
  obtain ⟨b', hb'⟩ := occurringCharacterWeights_nonempty p E L haq Wd pt
  obtain ⟨U, hU⟩ : ∃ U : X.affineOpens, E₂.projectiveBundleπ y ∈ U.1 := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hmem, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (E₂.projectiveBundleπ y)) isOpen_univ
    exact ⟨⟨V, hV⟩, hmem⟩
  obtain ⟨q, hq⟩ := projectiveBundle_chartRep U y ⟨⟨_, hU⟩, rfl⟩
  let W : X.AffineZariskiSite := ⟨U.1, U.2⟩
  let z := Stack.projectiveBundleChartToRelProj D₂ U q
  have hz : A.relativeProjCover.f W z =
      (Stack.projectiveBundleIsoRelativeProj D₂).hom (quadraticVeroneseMap D₀ pt) := by
    have hmorph : (projectiveBundleGluingData (D₂.obj : X.Modules)).cover.f
          ⟨W.toOpens, W.property⟩ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom =
        Stack.projectiveBundleChartToRelProj D₂ ⟨W.toOpens, W.property⟩ ≫
          A.relativeProjCover.f W := by
      exact colimit.ι_desc _ _
    have h' : (Stack.projectiveBundleIsoRelativeProj D₂).hom
        ((projectiveBundleGluingData (D₂.obj : X.Modules)).cover.f ⟨W.toOpens, W.property⟩ q) =
        A.relativeProjCover.f W z :=
      congrFun (congrArg (fun f => f.base) hmorph) q
    rw [← hydef, ← h']
    exact congrArg (fun t => (Stack.projectiveBundleIsoRelativeProj D₂).hom t) hq
  obtain ⟨u, hu, hnot⟩ := occurringWeight_square_section p E L haq Wd pt b' hb' W z hz
  let σ : Γ(E₂, U.1) := (gradedSymmetricAlgebraXOneIso D₂).hom.app U.1 u
  have huσ : (gradedSymmetricAlgebraXOneIso D₂).inv.app U.1 σ = u := by
    exact ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f U.1)
      (gradedSymmetricAlgebraXOneIso D₂).hom_inv_id) u
  let ι₂ := SymmetricAlgebra.ι Γ(X, U.1) Γ(E₂, U.1)
  have hσ : ι₂ σ ∉ q.asHomogeneousIdeal.toIdeal := by
    intro hmem
    apply hnot
    change (gradedSymmetricAlgebraSectionsEquiv D₂ U.2).symm (DirectSum.of _ 1 u) ∈
      q.asHomogeneousIdeal.toIdeal
    rw [← huσ, Stack.gradedSymmetricAlgebraSectionsEquiv_symm_of_one D₂ U σ]
    exact hmem
  let M (w : ℤ) : X.Modules := (Wd₂.summand w).toSheafOfModules
  let k (w : ℤ) : M w ⟶ E₂ := (Wd₂.summand w).ι
  obtain ⟨t, s, hsum⟩ : ∃ (t : Finset ℤ) (s : ∀ w, Γ(M w, U.1)),
      σ = ∑ w ∈ t, (k w).app U.1 (s w) := by
    let sι := SymmetricAlgebra.ι Γ(X, U.1) Γ(E₂, U.1)
    obtain ⟨t, Tw, hsum, hTw, -⟩ := exists_weightMonomial_decomposition p E₂ L₂ haq Wd₂
      ⟨U.1, U.2⟩ (n := 1) (x := sι σ) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ _)
    have h1 (w : ℤ) : ∃ s : Γ(M w, U.1), Tw w = sι ((k w).app U.1 s) := by
      refine Submodule.span_induction
        (p := fun x _ => ∃ s : Γ(M w, U.1), x = sι ((k w).app U.1 s)) ?_ ?_ ?_ ?_
        ((weightMonomialSpan_eq_span p E₂ L₂ haq Wd₂ ⟨U.1, U.2⟩ 1 w).le (hTw w))
      · rintro x ⟨l, hl, hw, rfl⟩
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hl
        obtain ⟨b, s⟩ := c
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
        subst hw
        exact ⟨s, List.prod_singleton⟩
      · exact ⟨0, by rw [map_zero, map_zero]⟩
      · rintro x y _ _ ⟨s, rfl⟩ ⟨s', rfl⟩
        exact ⟨s + s', by rw [map_add, map_add]⟩
      · rintro r x _ ⟨s, rfl⟩
        exact ⟨r • s, by rw [Scheme.Modules.Hom.app_smul, _root_.map_smul]⟩
    choose s hs using h1
    refine ⟨t, s, ?_⟩
    apply SymmetricAlgebra.ι_injective Γ(X, U.1) Γ(E₂, U.1)
    refine hsum.trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun w _ => hs w
  obtain ⟨w, hwt, hwq⟩ : ∃ w ∈ t, ι₂ ((k w).app U.1 (s w)) ∉ q.asHomogeneousIdeal.toIdeal := by
    by_contra hcon
    push Not at hcon
    apply hσ
    rw [hsum, map_sum]
    exact Ideal.sum_mem _ hcon
  have hwocc : w ∈ occurringCharacterWeights p E₂ L₂ haq Wd₂ y :=
    (mem_occurringCharacterWeights_iff p E₂ L₂ haq Wd₂ y w).mpr ⟨U, q, hq, s w, hwq⟩
  rw [hocc, Set.mem_singleton_iff] at hwocc
  by_cases hbb : b = b' + b'
  · exact ⟨b', hbb⟩
  exfalso
  have hne : w ≠ 2 * b' := by omega
  let χ (c : ℤ) := rankOneTorusCharacterOnOpen (𝟙 (G[K]).left) ⊤ c
  let v (c : ℤ) : Γ(E₂, U.1) := if c ∈ t then (k c).app U.1 (s c) else 0
  let τ (c : ℤ) : Γ(A.X 1, U.1) :=
    (gradedSymmetricAlgebraXOneIso D₂).inv.app U.1 (v c) - if c = 2 * b' then u else 0
  have hτ : ∀ c ∈ insert (2 * b') t, τ c ∈ symmetricCoordinateWeight p D₂ L₂ U.1 1 (χ c) := by
    intro c _
    obtain ⟨N, hN⟩ := exists_addSubgroup_symmetricCoordinateWeight p D₂ L₂ haq U.1 1 (χ c)
    refine (hN _).1 (N.sub_mem ?_ ?_)
    · by_cases hct : c ∈ t
      · have hv : v c = (k c).app U.1 (s c) := if_pos hct
        rw [hv]
        exact (hN _).2 (summand_mem_symmetricCoordinateWeight_one p E₂ L₂ haq Wd₂ W c (s c))
      · have hv : v c = 0 := if_neg hct
        rw [hv, map_zero]
        exact N.zero_mem
    · split_ifs with h
      · subst h
        exact (hN _).2 hu
      · exact N.zero_mem
  have hsumv : ∑ c ∈ insert (2 * b') t, v c = σ := by
    rw [hsum]
    simp only [v]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_insert _ _)]
  have hτ0 : ∑ c ∈ insert (2 * b') t, τ c = 0 := by
    simp only [τ]
    rw [Finset.sum_sub_distrib, ← map_sum, hsumv, huσ, Finset.sum_ite_eq',
      if_pos (Finset.mem_insert_self _ _), sub_self]
  have hw0 := eq_zero_of_sum_mem_symmetricCoordinateWeight p D₂ L₂ U.1 1 (insert (2 * b') t)
    τ hτ hτ0 w (Finset.mem_insert_of_mem hwt)
  have hvw : v w = (k w).app U.1 (s w) := if_pos hwt
  have hτw : τ w = (gradedSymmetricAlgebraXOneIso D₂).inv.app U.1 ((k w).app U.1 (s w)) := by
    simp only [τ, hvw, if_neg hne, sub_zero]
  rw [hτw] at hw0
  have hzero : (k w).app U.1 (s w) = 0 := by
    have h := congrArg ((gradedSymmetricAlgebraXOneIso D₂).hom.app U.1) hw0
    rw [map_zero] at h
    refine Eq.trans ?_ h
    exact (ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f U.1)
      (gradedSymmetricAlgebraXOneIso D₂).inv_hom_id) ((k w).app U.1 (s w))).symm
  apply hwq
  rw [hzero, map_zero]
  exact Submodule.zero_mem _

end HodgeAtoms
