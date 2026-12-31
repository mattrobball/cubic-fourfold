module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import Mathlib.AlgebraicGeometry.Birational.Birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_eq_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.IntegralPerfectComplex
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLineOpenRestriction
import TauCeti.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.Birational.PartialIso

/-!
# Birationality of a factorization through a realization

Any morphism `g` with `g ≫ f₂ = f₁`, where `f₁` and `f₂` realize subdivisions, is birational
over `Spec ℂ`: its rational map is the composite of the partial isomorphism of `f₁` with the
inverse of the partial isomorphism of `f₂`.
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A factorization through a realization is birational over the base. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_birational"]
theorem realizationUnique_birational {W W₁ W₂ : Over 𝐒}
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [AlgebraicGeometry.IsIntegral W₁.left] [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom] [QuasiCompact W₁.hom]
    [AlgebraicGeometry.IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    (U : W.left.Opens)
    (hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular)
    (Δ₁ Δ₂ : (ConeComplex.mk _ hK).Subdivision)
    (f₁ : W₁ ⟶ W) (f₂ : W₂ ⟶ W)
    (hf₁ : RealizesSubdivision W W₁ U hK Δ₁ f₁)
    (hf₂ : RealizesSubdivision W W₂ U hK Δ₂ f₂)
    (g : W₁ ⟶ W₂) (hg : g ≫ f₂ = f₁) :
    ∃ i : Scheme.PartialIso W₁.left W₂.left,
      i.IsOver W₁.hom W₂.hom ∧ g.left.toRationalMap = i.toRationalMap := by
  obtain ⟨i₁, hi₁over, hi₁rat⟩ := hf₁.birational
  obtain ⟨i₂, hi₂over, hi₂rat⟩ := hf₂.birational
  have hgf : g.left ≫ f₂.left = f₁.left := by
    have h := congrArg Over.Hom.left hg
    simpa using h
  have hdomf₁ : IsDominant f₁.left := by
    have h : i₁.toRationalMap.IsDominant := inferInstance
    rw [← hi₁rat] at h
    have h2 : IsDominant f₁.left.toPartialMap.hom :=
      (Scheme.PartialMap.isDominant_toRationalMap_iff _).mp h
    rw [Scheme.Hom.toPartialMap_hom] at h2
    exact IsDominant.of_comp (H := h2) W₁.left.topIso.hom f₁.left
  have hdomf₂ : IsDominant f₂.left := by
    have h : i₂.toRationalMap.IsDominant := inferInstance
    rw [← hi₂rat] at h
    have h2 : IsDominant f₂.left.toPartialMap.hom :=
      (Scheme.PartialMap.isDominant_toRationalMap_iff _).mp h
    rw [Scheme.Hom.toPartialMap_hom] at h2
    exact IsDominant.of_comp (H := h2) W₂.left.topIso.hom f₂.left
  -- `U` is nonempty: a toroidal chart at a closed point meets the dense torus.
  have hU_ne : (U : Set W.left).Nonempty := by
    haveI : IsLocallyNoetherian W.left :=
      AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian W.hom
    obtain ⟨x₀⟩ : Nonempty W.left := inferInstance
    obtain ⟨p, hp, -⟩ := Stacks.AlgebraicGeometry.exists_specializes_closedPoint W.left x₀
    obtain ⟨η⟩ := hf₂.nonsingular.1 p hp
    have heta_open : IsOpenMap η.chart.eta :=
      Stacks.AlgebraicGeometry.isOpenMap_of_etale _ η.chart.eta_etale
    have himg_open : IsOpen (Set.range η.chart.eta.base) := by
      rw [← Set.image_univ]
      exact heta_open Set.univ isOpen_univ
    have hne : (Set.range η.chart.eta.base).Nonempty :=
      ⟨η.chart.eta.base ⟨p, η.chart.p_mem_V⟩, ⟨⟨p, η.chart.p_mem_V⟩, rfl⟩⟩
    obtain ⟨y, hyeta, hyemb⟩ :=
      η.chart.X.embedding_dense.inter_open_nonempty _ himg_open hne
    obtain ⟨v, hv⟩ := hyeta
    obtain ⟨w, hw⟩ := hyemb
    exact ⟨η.chart.V.ι.base v, (η.torus_preimage v).mpr ⟨w, hw.trans hv.symm⟩⟩
  -- The generic point of `W` lies in `U`, in `i₂.source` and in `i₂.target`.
  set η₂ := genericPoint W₂.left with hη₂def
  set η := genericPoint W.left with hηdef
  have hmem_U : η ∈ U := Stacks.AlgebraicGeometry.genericPoint_mem_of_setNonempty hU_ne
  have hmem_source : η₂ ∈ i₂.source :=
    Stacks.AlgebraicGeometry.genericPoint_mem_of_setNonempty i₂.dense_source.nonempty
  have hmem_target : η ∈ i₂.target :=
    Stacks.AlgebraicGeometry.genericPoint_mem_of_setNonempty i₂.dense_target.nonempty
  -- `f₂` maps the generic point of `W₂` to that of `W`.
  have hf₂η₂ : f₂.left.base η₂ = η := by
    have h1 : IsGenericPoint η₂ Set.univ := genericPoint_spec (α := ↥W₂.left)
    have h2 := h1.image f₂.left.base.hom.continuous
    rw [Set.image_univ, hdomf₂.denseRange.closure_eq] at h2
    exact h2.eq (genericPoint_spec (α := ↥W.left))
  -- On `i₂.source`, `f₂` agrees with the partial isomorphism `i₂`.
  have hsource : i₂.source.ι ≫ f₂.left = i₂.iso.hom ≫ i₂.target.ι := by
    haveI : i₂.toPartialMap.IsOver W₂.hom W.hom := ⟨hi₂over⟩
    haveI : f₂.left.toPartialMap.IsOver W₂.hom W.hom := ⟨by
      show (W₂.left.topIso.hom ≫ f₂.left) ≫ W.hom =
        (⊤ : W₂.left.Opens).ι ≫ W₂.hom
      rw [Category.assoc, f₂.w, Scheme.topIso_hom]⟩
    have heq := (Scheme.PartialMap.equiv_iff_of_isSeparated_of_le W₂.hom W.hom
      i₂.dense_source le_top le_rfl).mp (Scheme.PartialMap.toRationalMap_eq_iff.mp hi₂rat)
    have heq2 : W₂.left.homOfLE (le_top : i₂.source ≤ ⊤) ≫ f₂.left.toPartialMap.hom =
        W₂.left.homOfLE (le_rfl : i₂.source ≤ i₂.source) ≫ i₂.toPartialMap.hom := heq
    have htop : W₂.left.homOfLE (le_top : i₂.source ≤ ⊤) ≫ W₂.left.topIso.hom =
        i₂.source.ι := Scheme.homOfLE_ι _ _
    rw [Scheme.Hom.toPartialMap_hom, Scheme.PartialIso.toPartialMap_hom,
      Scheme.homOfLE_rfl, Category.id_comp, ← Category.assoc, htop] at heq2
    exact heq2
  -- The image under `i₂.iso.hom` of the generic point is the generic point of `W`.
  have ht' : (i₂.iso.hom.base (⟨η₂, hmem_source⟩ : i₂.source.toScheme)).val = η := by
    have h := congrFun (congrArg (fun φ => φ.base) hsource)
      (⟨η₂, hmem_source⟩ : i₂.source.toScheme)
    rw [← hf₂η₂]
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at h
    exact h.symm
  -- Hence `f₂` takes no point other than the generic point to the generic point of `W`:
  -- the two factorizations of the inclusion of `f₂⁻¹(i₂.target)` through `f₂` agree.
  have hgen : ∀ y : W₂.left, f₂.left.base y = η → y = η₂ := by
    intro y hy
    have hyV : y ∈ f₂.left ⁻¹ᵁ i₂.target := by
      show f₂.left.base y ∈ i₂.target
      rw [hy]; exact hmem_target
    have hmem_V : η₂ ∈ f₂.left ⁻¹ᵁ i₂.target := by
      show f₂.left.base η₂ ∈ i₂.target
      rw [hf₂η₂]; exact hmem_target
    haveI : AlgebraicGeometry.IsReduced (Over.mk ((f₂.left ⁻¹ᵁ i₂.target).ι ≫ W₂.hom)).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (f₂.left ⁻¹ᵁ i₂.target).toScheme)
    haveI : AlgebraicGeometry.IsIntegral (f₂.left ⁻¹ᵁ i₂.target).toScheme :=
      Stacks.Chow.isIntegral_opens_of_mem _ ⟨η₂, hmem_V⟩
    haveI : AlgebraicGeometry.IsIntegral (Over.mk ((f₂.left ⁻¹ᵁ i₂.target).ι ≫ W₂.hom)).left :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral (f₂.left ⁻¹ᵁ i₂.target).toScheme)
    have hEq := realizationUnique_eq_of_comp U hK Δ₂ f₂ hf₂
      (show Over.mk ((f₂.left ⁻¹ᵁ i₂.target).ι ≫ W₂.hom) ⟶ W from
        Over.homMk ((f₂.left ⁻¹ᵁ i₂.target).ι ≫ f₂.left) (by
          rw [Category.assoc, f₂.w]; rfl))
      (by
        apply Stacks.AlgebraicGeometry.dense_of_nonempty_of_isIntegral
        refine ⟨(⟨η₂, hmem_V⟩ : (f₂.left ⁻¹ᵁ i₂.target).toScheme), ?_⟩
        show ((f₂.left ⁻¹ᵁ i₂.target).ι ≫ f₂.left).base
          (⟨η₂, hmem_V⟩ : (f₂.left ⁻¹ᵁ i₂.target).toScheme) ∈ U
        simp only [Scheme.Hom.comp_base, TopCat.coe_comp, ContinuousMap.comp_apply,
          Scheme.Opens.ι_apply]
        show f₂.left.base η₂ ∈ U
        rw [hf₂η₂]; exact hmem_U)
      (show Over.mk ((f₂.left ⁻¹ᵁ i₂.target).ι ≫ W₂.hom) ⟶ W₂ from
        Over.homMk (f₂.left ⁻¹ᵁ i₂.target).ι (by rfl))
      (show Over.mk ((f₂.left ⁻¹ᵁ i₂.target).ι ≫ W₂.hom) ⟶ W₂ from
        Over.homMk ((f₂.left ∣_ i₂.target) ≫ i₂.iso.inv ≫ i₂.source.ι) (by
          simp only [Over.mk_hom, Category.assoc]
          rw [← hi₂over, Iso.inv_hom_id_assoc, ← Category.assoc, morphismRestrict_ι,
            Category.assoc, f₂.w]))
      (Over.OverMorphism.ext (by simp only [Over.comp_left, Over.homMk_left]))
      (Over.OverMorphism.ext (by
        show ((f₂.left ∣_ i₂.target) ≫ i₂.iso.inv ≫ i₂.source.ι) ≫ f₂.left =
          (f₂.left ⁻¹ᵁ i₂.target).ι ≫ f₂.left
        simp only [Category.assoc]
        rw [hsource]
        simp only [Iso.inv_hom_id_assoc]
        rw [morphismRestrict_ι]))
    have hΦ : (f₂.left ⁻¹ᵁ i₂.target).ι =
        ((f₂.left ∣_ i₂.target) ≫ i₂.iso.inv ≫ i₂.source.ι) :=
      congrArg Over.Hom.left hEq
    have hval : ((f₂.left ∣_ i₂.target).base
        (⟨y, hyV⟩ : (f₂.left ⁻¹ᵁ i₂.target).toScheme)).val = f₂.left.base y := by
      have h := congrFun (congrArg (fun φ => φ.base)
        (morphismRestrict_ι (f := f₂.left) (U := i₂.target)))
        (⟨y, hyV⟩ : (f₂.left ⁻¹ᵁ i₂.target).toScheme)
      simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at h
      exact h
    have hmid : (f₂.left ∣_ i₂.target).base
          (⟨y, hyV⟩ : (f₂.left ⁻¹ᵁ i₂.target).toScheme) =
        i₂.iso.hom.base (⟨η₂, hmem_source⟩ : i₂.source.toScheme) := by
      apply Subtype.ext
      show ((f₂.left ∣_ i₂.target).base
          (⟨y, hyV⟩ : (f₂.left ⁻¹ᵁ i₂.target).toScheme)).val =
        (i₂.iso.hom.base (⟨η₂, hmem_source⟩ : i₂.source.toScheme)).val
      rw [hval, hy, ht']
    have hpt2 := congrFun (congrArg (fun φ => φ.base) hΦ)
      (⟨y, hyV⟩ : (f₂.left ⁻¹ᵁ i₂.target).toScheme)
    have hRHS : ((f₂.left ∣_ i₂.target) ≫ i₂.iso.inv ≫ i₂.source.ι).base
        (⟨y, hyV⟩ : (f₂.left ⁻¹ᵁ i₂.target).toScheme) = η₂ := by
      have hinv : i₂.iso.inv.base
            (i₂.iso.hom.base (⟨η₂, hmem_source⟩ : i₂.source.toScheme)) =
          (⟨η₂, hmem_source⟩ : i₂.source.toScheme) := by
        have h := congrFun
          (congrArg (fun φ => φ.base) i₂.iso.hom_inv_id)
          (⟨η₂, hmem_source⟩ : i₂.source.toScheme)
        simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at h
        exact h
      show i₂.source.ι.base (i₂.iso.inv.base ((f₂.left ∣_ i₂.target).base
        (⟨y, hyV⟩ : (f₂.left ⁻¹ᵁ i₂.target).toScheme))) = η₂
      rw [hmid, hinv]
      rfl
    exact hpt2.trans hRHS
  -- So `g` maps the generic point to the generic point, hence is dominant.
  have hf₁η₁ : f₁.left.base (genericPoint W₁.left) = η := by
    have h1 : IsGenericPoint (genericPoint W₁.left) Set.univ :=
      genericPoint_spec (α := ↥W₁.left)
    have h2 := h1.image f₁.left.base.hom.continuous
    rw [Set.image_univ, hdomf₁.denseRange.closure_eq] at h2
    exact h2.eq (genericPoint_spec (α := ↥W.left))
  have hgη : g.left.base (genericPoint W₁.left) = η₂ := by
    apply hgen
    have hc := congrFun (congrArg (fun φ => φ.base) hgf) (genericPoint W₁.left)
    rw [Scheme.Hom.comp_apply] at hc
    exact hc.trans hf₁η₁
  have hdomg : IsDominant g.left := by
    refine ⟨?_⟩
    show Dense (Set.range g.left.base)
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_iff_forall.mpr
    intro x
    exact closure_mono (Set.singleton_subset_iff.mpr
      (⟨genericPoint W₁.left, hgη⟩ : η₂ ∈ Set.range g.left.base))
      (specializes_iff_mem_closure.mp (genericPoint_specializes x))
  haveI : IsDominant g.left := hdomg
  haveI : g.left.toRationalMap.IsDominant := by
    have h2 : IsDominant g.left.toPartialMap.hom := by
      rw [Scheme.Hom.toPartialMap_hom]
      refine ⟨hdomg.denseRange.comp ?_ g.left.base.hom.continuous⟩
      apply Function.Surjective.denseRange
      intro x
      refine ⟨W₁.left.topIso.inv.base x, ?_⟩
      have h := congrFun (congrArg (fun φ => φ.base) W₁.left.topIso.inv_hom_id) x
      simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at h
      exact h
    exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr h2
  refine ⟨i₁.trans i₂.symm, hi₁over.trans hi₂over.symm, ?_⟩
  have key : g.left.toRationalMap.comp i₂.toRationalMap = i₁.toRationalMap := by
    rw [← hi₂rat, ← Scheme.Hom.toRationalMap_comp, hgf, hi₁rat]
  rw [partialIso_trans_toRationalMap i₁ i₂.symm i₁.toRationalMap rfl]
  simp only [← key]
  rw [Scheme.RationalMap.comp_assoc, Scheme.PartialIso.toRationalMap_comp_symm,
    Scheme.RationalMap.comp_id]

end HodgeAtoms
