module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_overlap_etale_base_descent_surjectiveOnStalks_of_mono
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.Topology.Sheaves.Stalks
import TauCeti.Topology.Sheaves.Stalks.Support

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A surjective monomorphism of schemes, locally of finite type, through which an
integral surjective morphism with injective structure-sheaf sections factors, is an
isomorphism. Surjectivity on stalks comes from the monomorphism hypotheses;
injectivity on stalks is the tube argument along the integral (hence closed)
surjection. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_overlap_etale_base_descent_iso_of_factor"]
theorem glueWellNighAffine_localOverlap_etaleBaseDescent_iso_of_factor
    {E S P : Scheme.{u}} (ι : E ⟶ S) [Mono ι] [LocallyOfFiniteType ι]
    (p : P ⟶ S) [IsIntegralHom p] (hp : Surjective p)
    (hsec : ∀ O : S.Opens, Function.Injective (p.app O))
    (l : P ⟶ E) (hl : l ≫ ι = p) :
    IsIso ι := by
  classical
  have hinj : Function.Injective ι := ι.injective
  have hsurj : Function.Surjective ι := by
    intro s
    obtain ⟨x, hx⟩ := hp.surj s
    exact ⟨l x, by rw [← Scheme.Hom.comp_apply, hl]; exact hx⟩
  have hlsurj : Function.Surjective l := by
    intro e
    obtain ⟨x, hx⟩ := hp.surj (ι e)
    refine ⟨x, hinj ?_⟩
    rw [← Scheme.Hom.comp_apply, hl]
    exact hx
  have hpclosed : IsClosedMap p := p.isClosedMap
  have hιclosed : IsClosedMap ι := by
    intro C hC
    have hhead : ⇑ι '' C = ⇑p '' (⇑l ⁻¹' C) := by
      ext s
      constructor
      · rintro ⟨e, heC, rfl⟩
        obtain ⟨x, hx⟩ := hlsurj e
        refine ⟨x, ?_, ?_⟩
        · show l x ∈ C
          rw [hx]
          exact heC
        · rw [← hl, Scheme.Hom.comp_apply, hx]
      · rintro ⟨x, hxC, rfl⟩
        exact ⟨l x, hxC, by rw [← Scheme.Hom.comp_apply, hl]⟩
    rw [hhead]
    exact hpclosed _ (hC.preimage l.continuous)
  have hbase : IsIso ι.base := by
    rw [TopCat.isIso_iff_isHomeomorph]
    exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨ι.continuous, hιclosed, ⟨hinj, hsurj⟩⟩
  have hstalk_inj : ∀ e : E, Function.Injective (ι.stalkMap e).hom := by
    intro e
    obtain ⟨U, hUaff, hsU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := ι e) (U := ⊤) trivial
    apply IsAffineOpen.stalkMap_injective ι hUaff e hsU
    intro g hg0
    set Fset : Set P := {y | ∃ hy : y ∈ p ⁻¹ᵁ U,
      P.presheaf.germ (p ⁻¹ᵁ U) y hy (p.app U g) = 0} with hF_def
    have hFopen : IsOpen Fset := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨hyU, hyg⟩ := hy
      obtain ⟨W, i, hyW, hW0⟩ :=
        (TopCat.Presheaf.germ_eq_zero_iff (p.app U g) hyU).mp hyg
      apply mem_nhds_iff.mpr
      refine ⟨W.carrier, ?_, W.isOpen, hyW⟩
      intro z hzW
      refine ⟨i.le hzW, ?_⟩
      rw [← P.presheaf.germ_res_apply i z hzW, hW0]
      simp
    have hfiber : ∀ x : P, p x = ι e → x ∈ Fset := by
      intro x hx
      subst hl
      have hlx : l x = e := hinj (by
        rw [← Scheme.Hom.comp_apply]
        exact hx)
      subst hlx
      refine ⟨?_, ?_⟩
      · show (l ≫ ι) x ∈ U
        rw [Scheme.Hom.comp_apply]
        exact hsU
      · have e1 : P.presheaf.germ ((l ≫ ι) ⁻¹ᵁ U) x
            (by exact hsU)
            ((l ≫ ι).app U g) =
          ((l ≫ ι).stalkMap x).hom (S.presheaf.germ U ((l ≫ ι) x)
            (by exact hsU) g) :=
        (Scheme.Hom.germ_stalkMap_apply (f := l ≫ ι) U x _ g).symm
        rw [e1, Scheme.Hom.stalkMap_comp]
        show (l.stalkMap x).hom ((ι.stalkMap (l x)).hom
          (S.presheaf.germ U (ι (l x)) hsU g)) = 0
        exact (congrArg _ hg0).trans (map_zero _)
    set V0 : S.Opens := ⟨(p '' Fsetᶜ)ᶜ,
      (hpclosed _ hFopen.isClosed_compl).isOpen_compl⟩ with hV0_def
    have hsV0 : ι e ∈ V0 := by
      intro hmem
      obtain ⟨x, hxF, hx⟩ := hmem
      exact hxF (hfiber x hx)
    set V : S.Opens := V0 ⊓ U with hV_def
    have hsV : ι e ∈ V := ⟨hsV0, hsU⟩
    have hpVsub : ∀ y ∈ p ⁻¹ᵁ V, y ∈ Fset := by
      intro y hy
      by_contra hyF
      exact hy.1 ⟨y, hyF, rfl⟩
    have htV0 : p.app V ((S.presheaf.map (homOfLE inf_le_right).op).hom g) = 0 := by
      apply TopCat.Presheaf.section_ext P.sheaf (p ⁻¹ᵁ V) _ 0
      intro y hy
      obtain ⟨hyU, hgermy⟩ := hpVsub y hy
      show (P.presheaf.germ (p ⁻¹ᵁ V) y hy)
          (p.app V ((S.presheaf.map (homOfLE inf_le_right).op).hom g)) =
        (P.presheaf.germ (p ⁻¹ᵁ V) y hy) 0
      rw [map_zero]
      have hrestr : p.app V ((S.presheaf.map (homOfLE inf_le_right).op).hom g) =
          (P.presheaf.map (homOfLE (show p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U from
            by intro z hz; exact hz.2)).op).hom (p.app U g) := by
        rw [Scheme.Hom.app_eq_appLE]
        calc (p.appLE V (p ⁻¹ᵁ V) le_rfl).hom
              ((S.presheaf.map (homOfLE inf_le_right).op).hom g)
            = (p.appLE U (p ⁻¹ᵁ V) (by intro z hz; exact hz.2)).hom g := by
              have h1 := ConcreteCategory.congr_hom
                (Scheme.Hom.map_appLE (f := p) (U := V) (U' := U) (V := p ⁻¹ᵁ V) le_rfl
                  (homOfLE inf_le_right).op) g
              simpa only [CategoryTheory.ConcreteCategory.comp_apply] using h1
          _ = (P.presheaf.map (homOfLE (show p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U from
                by intro z hz; exact hz.2)).op).hom (p.app U g) := by
              simp only [Scheme.Hom.appLE, CategoryTheory.ConcreteCategory.comp_apply]
      rw [hrestr, P.presheaf.germ_res_apply]
      exact hgermy
    have hgV0 : (S.presheaf.map (homOfLE inf_le_right).op).hom g = 0 :=
      (hsec V) (by rw [htV0]; simp)
    rw [← S.presheaf.germ_res_apply (homOfLE inf_le_right) (ι e) hsV g, hgV0]
    simp
  haveI : Surjective l := ⟨hlsurj⟩
  haveI : UniversallyClosed (l ≫ ι) := by
    rw [hl]
    infer_instance
  haveI : UniversallyClosed ι := UniversallyClosed.of_comp_surjective l ι
  haveI : SurjectiveOnStalks ι :=
    glueWellNighAffine_localOverlap_etaleBaseDescent_surjectiveOnStalks_of_mono ι
  have hstalk_iso : ∀ e : E, IsIso (ι.stalkMap e) := fun e =>
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hstalk_inj e, ι.stalkMap_surjective e⟩
  rw [isIso_iff_isIso_stalkMap]
  exact ⟨hbase, hstalk_iso⟩

end HodgeAtoms.Stack
