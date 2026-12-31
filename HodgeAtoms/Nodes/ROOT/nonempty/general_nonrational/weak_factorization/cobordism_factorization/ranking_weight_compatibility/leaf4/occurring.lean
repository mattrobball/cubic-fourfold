module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.weight_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.exists_summand_section
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- A point of the projective bundle whose projection lies in an affine open `U`
comes from the affine projective bundle chart over `U`. -/
theorem projectiveBundle_chartRep {X : Scheme} {F : X.Modules} [F.IsQuasicoherent]
    (U : X.affineOpens) (pt' : F.projectiveBundle)
    (hbase' : F.projectiveBundleπ pt' ∈ Set.range (X.directedAffineCover.f U)) :
    ∃ q : affineProjectiveBundle Γ(X, U) Γ(F, U),
      (projectiveBundleGluingData F).cover.f U q = pt' := by
  have h := Scheme.Cover.RelativeGluingData.preimage_toBase_eq_range_ι
    (projectiveBundleGluingData F) U
  have hbase'' : (projectiveBundleGluingData F).toBase pt' ∈
      Set.range (X.directedAffineCover.f U) := hbase'
  obtain ⟨q, hq⟩ := (Set.ext_iff.mp h pt').mp hbase''
  exact ⟨q, hq⟩

/-- Some character weight occurs at every point of the projective bundle of a
linearized sheaf: in an affine chart containing the point, some weight summand
has a section not vanishing at the chart point. -/
theorem occurringCharacterWeights_nonempty {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (pt : E.projectiveBundle) :
    (occurringCharacterWeights p E L haq D pt).Nonempty := by
  obtain ⟨U, hUmem⟩ := Stacks.Divisors.exists_affineOpens_mem (E.projectiveBundleπ pt)
  have hbase : E.projectiveBundleπ pt ∈ Set.range (X.directedAffineCover.f U) :=
    ⟨⟨E.projectiveBundleπ pt, hUmem⟩, rfl⟩
  obtain ⟨q, hq⟩ := projectiveBundle_chartRep U pt hbase
  obtain ⟨b, t, ht⟩ := exists_summandSection_notMem_chart p E L haq D U q
  exact ⟨b, (mem_occurringCharacterWeights_iff p E L haq D pt b).mpr ⟨U, q, hq, t, ht⟩⟩

/-- Only finitely many character weights occur at a point of the projective
bundle: they lie in the finite global weight support of the decomposition. -/
theorem occurringCharacterWeights_subset_finset {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] [QuasiCompact p]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (pt : E.projectiveBundle) :
    ∃ s : Finset ℤ, ∀ b ∈ occurringCharacterWeights p E L haq D pt, b ∈ s := by
  obtain ⟨s, hs⟩ := leaf4_global_weight_support p E L haq D
  refine ⟨s, fun b hb => ?_⟩
  by_contra hbnot
  obtain ⟨U, q, -, t, ht⟩ := (mem_occurringCharacterWeights_iff p E L haq D pt b).mp hb
  have hπt : Scheme.Modules.Hom.app (D.projection b) U
      (Scheme.Modules.Hom.app (D.summand b).ι U t) = t := by
    have hφ : Scheme.Modules.Hom.app ((D.summand b).ι ≫ D.projection b) U =
        Scheme.Modules.Hom.app (𝟙 ((D.summand b).toSheafOfModules)) U :=
      congrArg (fun φ => Scheme.Modules.Hom.app φ U) (D.inclusion_projection b)
    have hφ' : Scheme.Modules.Hom.app (D.summand b).ι U ≫
        Scheme.Modules.Hom.app (D.projection b) U = 𝟙 _ :=
      calc
        Scheme.Modules.Hom.app (D.summand b).ι U ≫
            Scheme.Modules.Hom.app (D.projection b) U =
          Scheme.Modules.Hom.app ((D.summand b).ι ≫ D.projection b) U :=
          (Scheme.Modules.Hom.comp_app (D.summand b).ι (D.projection b)).symm
        _ = Scheme.Modules.Hom.app (𝟙 ((D.summand b).toSheafOfModules)) U := hφ
        _ = 𝟙 _ := Scheme.Modules.Hom.id_app _
    have hx := congrArg (fun f => (ConcreteCategory.hom f) t) hφ'
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hx
  have hzero : Scheme.Modules.Hom.app (D.summand b).ι U t = 0 := by
    have happ : Scheme.Modules.Hom.app (D.projection b ≫ (D.summand b).ι) U
        (Scheme.Modules.Hom.app (D.summand b).ι U t) =
        Scheme.Modules.Hom.app (D.summand b).ι U
          (Scheme.Modules.Hom.app (D.projection b) U
            (Scheme.Modules.Hom.app (D.summand b).ι U t)) :=
      ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app _ _) _
    rw [hπt] at happ
    have h0 : Scheme.Modules.Hom.app (D.projection b ≫ (D.summand b).ι) U
        (Scheme.Modules.Hom.app (D.summand b).ι U t) = 0 := by
      rw [hs b hbnot]
      exact ConcreteCategory.congr_hom Scheme.Modules.Hom.zero_app _
    exact happ.symm.trans h0
  exact ht (by rw [hzero, map_zero]; exact Ideal.zero_mem _)

/-- The occurring character weights at a point of the projective bundle form a
finite nonempty set, so they have a least and a greatest element. -/
theorem exists_isLeast_isGreatest_occurringCharacterWeights {R : Type} [CommRing R]
    {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] [QuasiCompact p]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (pt : E.projectiveBundle) :
    ∃ b₀ bInf : ℤ, IsLeast (occurringCharacterWeights p E L haq D pt) b₀ ∧
      IsGreatest (occurringCharacterWeights p E L haq D pt) bInf := by
  obtain ⟨s, hs⟩ := occurringCharacterWeights_subset_finset p E L haq D pt
  obtain ⟨b₁, hb₁⟩ := occurringCharacterWeights_nonempty p E L haq D pt
  have hfin : (occurringCharacterWeights p E L haq D pt).Finite :=
    Set.Finite.subset (Finset.finite_toSet s) hs
  have hne : (occurringCharacterWeights p E L haq D pt).Nonempty := ⟨b₁, hb₁⟩
  let t := hfin.toFinset
  have ht : (↑t : Set ℤ) = occurringCharacterWeights p E L haq D pt := hfin.coe_toFinset
  have htne : t.Nonempty := by
    rw [← Finset.coe_nonempty, ht]
    exact hne
  refine ⟨t.min' htne, t.max' htne, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← ht]; exact Finset.min'_mem t htne
  · intro b hb; rw [← ht] at hb; exact Finset.min'_le t b hb
  · rw [← ht]; exact Finset.max'_mem t htne
  · intro b hb; rw [← ht] at hb; exact Finset.le_max' t b hb

end HodgeAtoms
