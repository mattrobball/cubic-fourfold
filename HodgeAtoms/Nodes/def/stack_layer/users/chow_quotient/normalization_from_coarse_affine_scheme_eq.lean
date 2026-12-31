module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import StacksFrontier.AlgebraicGeometry.Spaces.NormalizationSiteObject
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Components
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.RationalFunctions.Meromorphic
import StacksFrontier.AlgebraicGeometry.Spaces.IrreducibleComponentsFiniteSurjection
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.UnibranchConnected
import StacksFrontier.AlgebraicGeometry.Curves.Models.ReducedFibreGenusEquality
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.RestrictOpen

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A finite morphism `q : U' ⟶ U` from a normal scheme which is an isomorphism over a dense
open `U₀` with dense inverse image is the normalization of `U`: it is isomorphic over `U` to the
normalization morphism `Scheme.normalization U hU` (Tags 035N, 035Q). -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_scheme_eq"]
theorem scheme_normalization_eq_of_witness (U U' : Scheme.{u}) (q : U' ⟶ U)
    (hqFin : IsFinite q) (hqNorm : IsNormalScheme U')
    (U₀ : U.Opens) (hqWit : IsModification.Witness q U₀)
    (hU : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite) :
    Nonempty (Over.mk (yoneda.map q) ≅
      Over.mk (yoneda.map (Stacks.AlgebraicGeometry.Scheme.normalization U hU))) := by
  letI := hqFin
  letI := hqNorm
  have hNorm : Stacks.AlgebraicGeometry.IsNormal U' :=
    ⟨fun x => inferInstance, fun x => inferInstance⟩
  have hgenU : ∀ y : U, y ∈ genericPoints U → y ∈ U₀ :=
    fun y hy => Stacks.AlgebraicGeometry.mem_of_dense_of_mem_genericPoints hU hqWit.dense ⟨y, hy⟩
  have hdenseV : ∀ V : U.Opens, IsCompact (V : Set U) →
      Dense (⇑(q ∣_ V) ⁻¹' genericPoints ↥V.toScheme) := by
    intro V hV
    have hVfin : (irreducibleComponents ↥V.toScheme).Finite := hU V hV
    have hdenseGen : Dense (genericPoints ↥V.toScheme) := by
      rw [dense_iff_closure_eq]
      apply Set.eq_univ_of_forall
      intro p
      have hp : p ∈ ⋃₀ irreducibleComponents ↥V.toScheme := by
        rw [sUnion_irreducibleComponents]
        exact Set.mem_univ p
      obtain ⟨C, hC, hpC⟩ := Set.mem_sUnion.mp hp
      have hCirr : IsIrreducible C := hC.1
      have hCclosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
      have hηgen : IsGenericPoint hCirr.genericPoint C :=
        hCirr.isGenericPoint_genericPoint hCclosed
      have hηmem : hCirr.genericPoint ∈ genericPoints ↥V.toScheme := by
        show closure {hCirr.genericPoint} ∈ irreducibleComponents ↥V.toScheme
        rw [hηgen.def]
        exact hC
      have hpclosure : p ∈ closure {hCirr.genericPoint} := by
        rw [hηgen.def]
        exact hpC
      exact closure_mono (Set.singleton_subset_iff.mpr hηmem) hpclosure
    rw [dense_iff_inter_open]
    intro S hSopen hSne
    have hS'open : IsOpen ((q ⁻¹ᵁ V).ι.base '' S) :=
      (q ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap S hSopen
    have hS'ne : ((q ⁻¹ᵁ V).ι.base '' S).Nonempty := hSne.image _
    have hS'sub : (q ⁻¹ᵁ V).ι.base '' S ⊆ (q ⁻¹ᵁ V : Set U') := by
      rintro x' ⟨s, -, rfl⟩
      have hs : (q ⁻¹ᵁ V).ι.base s ∈ Set.range (q ⁻¹ᵁ V).ι.base := ⟨s, rfl⟩
      rwa [Scheme.Opens.range_ι] at hs
    obtain ⟨x', hx'S', hx'pre⟩ :=
      hqWit.dense_preimage.inter_open_nonempty _ hS'open hS'ne
    have hTopen : IsOpen (q '' ((q ⁻¹ᵁ V).ι.base '' S ∩ (q ⁻¹ᵁ U₀ : Set U'))) := by
      letI := hqWit.isIso
      have hopen1 : IsOpen ((q ∣_ U₀).base '' (Subtype.val ⁻¹'
          ((q ⁻¹ᵁ V).ι.base '' S ∩ (q ⁻¹ᵁ U₀ : Set U')) :
            Set ↥(q ⁻¹ᵁ U₀).toScheme)) := by
        have hhome := (Scheme.Hom.homeomorph (q ∣_ U₀)).isOpenMap _
          ((hS'open.inter (q ⁻¹ᵁ U₀).isOpen).preimage continuous_subtypeVal)
        have hfun : ⇑(Scheme.Hom.homeomorph (q ∣_ U₀)) = ⇑(q ∣_ U₀) :=
          funext fun z => Scheme.Hom.homeomorph_apply _ _
        rw [hfun] at hhome
        exact hhome
      have hopen2 : IsOpen (U₀.ι.base '' ((q ∣_ U₀).base '' (Subtype.val ⁻¹'
          ((q ⁻¹ᵁ V).ι.base '' S ∩ (q ⁻¹ᵁ U₀ : Set U')) :
            Set ↥(q ⁻¹ᵁ U₀).toScheme))) :=
        U₀.ι.isOpenEmbedding.isOpenMap _ hopen1
      have hTeq : U₀.ι.base '' ((q ∣_ U₀).base '' (Subtype.val ⁻¹'
            ((q ⁻¹ᵁ V).ι.base '' S ∩ (q ⁻¹ᵁ U₀ : Set U')) :
              Set ↥(q ⁻¹ᵁ U₀).toScheme)) =
          q '' ((q ⁻¹ᵁ V).ι.base '' S ∩ (q ⁻¹ᵁ U₀ : Set U')) := by
        ext y
        constructor
        · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
          refine ⟨z.val, hz, ?_⟩
          show q z.val = ((q ∣_ U₀) z).val
          rw [morphismRestrict_base_coe]
        · rintro ⟨x', hx', rfl⟩
          refine ⟨(q ∣_ U₀) ⟨x', hx'.2⟩, ⟨⟨x', hx'.2⟩, hx', rfl⟩, ?_⟩
          exact morphismRestrict_base_coe q U₀ ⟨x', hx'.2⟩
      rwa [hTeq] at hopen2
    have hTsubV : q '' ((q ⁻¹ᵁ V).ι.base '' S ∩ (q ⁻¹ᵁ U₀ : Set U')) ⊆ (V : Set U) := by
      rintro y ⟨x'', hx'', rfl⟩
      exact hS'sub hx''.1
    have hx'mem : q x' ∈ q '' ((q ⁻¹ᵁ V).ι.base '' S ∩ (q ⁻¹ᵁ U₀ : Set U')) :=
      ⟨x', ⟨hx'S', hx'pre⟩, rfl⟩
    have hopenV : IsOpen (Subtype.val ⁻¹'
        (q '' ((q ⁻¹ᵁ V).ι.base '' S ∩ (q ⁻¹ᵁ U₀ : Set U'))) : Set ↥V.toScheme) :=
      hTopen.preimage continuous_subtypeVal
    have hneV : (Subtype.val ⁻¹'
        (q '' ((q ⁻¹ᵁ V).ι.base '' S ∩ (q ⁻¹ᵁ U₀ : Set U'))) : Set ↥V.toScheme).Nonempty :=
      ⟨⟨q x', hTsubV hx'mem⟩, hx'mem⟩
    obtain ⟨η, hηT, hηgen⟩ := hdenseGen.inter_open_nonempty _ hopenV hneV
    obtain ⟨ξ', hξ'O'', hEq⟩ := hηT
    obtain ⟨s, hsS, hsEq⟩ := hξ'O''.1
    refine ⟨s, hsS, ?_⟩
    have hsval : s.val = ξ' := hsEq
    have hseq : (q ∣_ V) s = η := by
      apply Subtype.ext
      rw [morphismRestrict_base_coe, hsval, hEq]
    show (q ∣_ V) s ∈ genericPoints ↥V.toScheme
    rw [hseq]
    exact hηgen
  have hcomponents : ∀ V : U.Opens, IsCompact (V : Set U) →
      (irreducibleComponents (q ⁻¹ᵁ V)).Finite := by
    intro V hV
    exact Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_dense_preimage_genericPoints (q ∣_ V)
      (hU V hV) (hdenseV V hV)
  have hgen_pre : ∀ ξ : U', ξ ∈ genericPoints U' → ξ ∈ (q ⁻¹ᵁ U₀ : Set U') := by
    intro ξ hξ
    obtain ⟨V, hVaff, hqξV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (U := (⊤ : U.Opens)) (x := q ξ) trivial
    have hVcompact : IsCompact (V : Set U) := hVaff.isCompact
    have hξV : ξ ∈ (q ⁻¹ᵁ V : Set U') := hqξV
    set ξ' : ↥(q ⁻¹ᵁ V).toScheme := ⟨ξ, hξV⟩ with hξ'def
    have hξ'gen : ξ' ∈ genericPoints ↥(q ⁻¹ᵁ V).toScheme := by
      have hι := Stacks.Topology.IsOpenEmbedding.mem_genericPoints_iff (q ⁻¹ᵁ V).ι.isOpenEmbedding (x := ξ')
      exact hι.mp hξ
    have hfinY : (irreducibleComponents ↥(q ⁻¹ᵁ V).toScheme).Finite :=
      hcomponents V hVcompact
    have hC'open : IsOpen (closure {ξ'} : Set ↥(q ⁻¹ᵁ V).toScheme) :=
      Stacks.AlgebraicGeometry.isOpen_of_mem_irreducibleComponents_of_finite hfinY
        (fun t C D htC htD => Stacks.AlgebraicGeometry.eq_of_mem_irreducibleComponents_of_isDomain_stalk t htC htD)
        ⟨closure {ξ'}, hξ'gen⟩
    have hDopen : IsOpen ((q ∣_ V) ⁻¹' (Subtype.val ⁻¹' (U₀ : Set U)) :
        Set ↥(q ⁻¹ᵁ V).toScheme) :=
      (U₀.isOpen.preimage continuous_subtypeVal).preimage (q ∣_ V).continuous
    have hDdense : Dense ((q ∣_ V) ⁻¹' (Subtype.val ⁻¹' (U₀ : Set U)) :
        Set ↥(q ⁻¹ᵁ V).toScheme) := by
      rw [dense_iff_inter_open]
      intro S hSopen hSne
      have hS'open : IsOpen ((q ⁻¹ᵁ V).ι.base '' S) :=
        (q ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap S hSopen
      have hS'ne : ((q ⁻¹ᵁ V).ι.base '' S).Nonempty := hSne.image _
      obtain ⟨x', hx'S', hx'pre⟩ :=
        hqWit.dense_preimage.inter_open_nonempty _ hS'open hS'ne
      obtain ⟨s, hsS, hsEq⟩ := hx'S'
      refine ⟨s, hsS, ?_⟩
      have hsval : s.val = x' := hsEq
      show ((q ∣_ V) s).val ∈ (U₀ : Set U)
      rw [morphismRestrict_base_coe, hsval]
      exact hx'pre
    obtain ⟨z, hzD, hzC⟩ :=
      hDdense.inter_open_nonempty _ hC'open ⟨ξ', subset_closure rfl⟩
    suffices hξ'D : ξ' ∈ (q ∣_ V) ⁻¹' (Subtype.val ⁻¹' (U₀ : Set U)) by
      have hmem : ((q ∣_ V) ξ').val ∈ (U₀ : Set U) := hξ'D
      rw [morphismRestrict_base_coe] at hmem
      exact hmem
    by_contra hnot
    have hsub : closure {ξ'} ⊆ ((q ∣_ V) ⁻¹' (Subtype.val ⁻¹' (U₀ : Set U)))ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hnot) (isClosed_compl_iff.mpr hDopen)
    exact (hsub hzD) hzC
  have hbirational : ∀ V : U.Opens, IsCompact (V : Set U) →
      Stacks.AlgebraicGeometry.IsBirational (q ∣_ V) := by
    intro V _
    exact (Stacks.AlgebraicGeometry.isBirational_of_isIso_morphismRestrict q U₀ hqWit.isIso
      (fun ξ hξ => hgen_pre ξ hξ) (fun y hy => hgenU y hy)).morphismRestrict V
  obtain ⟨e, he⟩ :=
    Stacks.AlgebraicGeometry.Scheme.exists_iso_normalizationScheme_of_isIntegralHom_of_isBirational
      hU q hcomponents hbirational
  have h1 : e.inv ≫ q = Stacks.AlgebraicGeometry.Scheme.normalization U hU := by
    rw [← he]; simp
  exact ⟨⟨Over.homMk (yoneda.map e.hom) (by simp [← he]),
    Over.homMk (yoneda.map e.inv) (by simp [← h1]),
    by ext; simp [← Functor.map_comp], by ext; simp [← Functor.map_comp]⟩⟩

end HodgeAtoms.Stack.IntegralSubstack
