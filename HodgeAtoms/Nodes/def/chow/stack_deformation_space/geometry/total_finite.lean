module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.finite_of_atlas_square
import TauCeti.RingTheory.ReesAlgebra.Extended

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans LaurentPolynomial

namespace HodgeAtoms.Stack

universe u

/-- The deformation space of a closed immersion of stacks over a field, the target being a
separated Deligne–Mumford stack of finite type, is one again. -/
@[blueprint "stack_deformation_total_separated_dm_finite_type"]
theorem isSeparatedDMFiniteType_deformationTotal {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} (w : StackOver.Hom W Z)
    (hZ : IsSeparatedDMFiniteType Z) (D : StackDeformationSpace w) :
    IsSeparatedDMFiniteType D.total := by
  obtain ⟨T, p, hAff, hlft, hE, hS⟩ := exists_affine_etale_atlas Z hZ.1 hZ.2.2
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) p.left :=
    ⟨hE.1, hE.2.1, fun T' s => by
      obtain ⟨R, π, hπ⟩ := hE.2.2 T' s
      exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
  obtain ⟨U, i, j, hi, hcart⟩ := exists_scheme_closed_chart w.left D.centreClosed p.left
  obtain ⟨a, ha, -⟩ := D.chart T p hE U i j hcart
  have hstr : Z.atlasStr ⟨T.left, p.left, hsm, hS⟩ = T.hom := by
    refine (StackOver.Hom.str_app p T.left _).trans ?_
    change 𝟙 T.left ≫ T.hom = T.hom
    exact Category.id_comp _
  have : QuasiCompact (Z.atlasStr ⟨T.left, p.left, hsm, hS⟩) := by
    rw [hstr]; infer_instance
  have : LocallyOfFiniteType (Z.atlasStr ⟨T.left, p.left, hsm, hS⟩) := by
    rw [hstr]; infer_instance
  have : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  have : IsNoetherianRing Γ(T.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top T.left⟩
  have hfg : (i.ker.ideal ⟨⊤, isAffineOpen_top T.left⟩).extendedReesAlgebra.FG := by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (i.ker.ideal ⟨⊤, isAffineOpen_top T.left⟩)
    rw [← Ideal.adjoin_eq_extendedReesAlgebra]
    refine Subalgebra.fg_def.mpr ⟨insert (LaurentPolynomial.T (-1))
      ((fun a => LaurentPolynomial.C a * LaurentPolynomial.T 1) '' (s : Set Γ(T.left, ⊤))),
      (s.finite_toSet.image _).insert _, le_antisymm
        (Algebra.adjoin_mono (Set.insert_subset_insert (Set.image_mono ?_)))
        (Algebra.adjoin_le ?_)⟩
    · rw [← hs]
      exact Submodule.subset_span
    · rintro _ (rfl | ⟨b, hb, rfl⟩)
      · exact Algebra.subset_adjoin (Set.mem_insert _ _)
      rw [SetLike.mem_coe, ← hs] at hb
      induction hb using Submodule.span_induction with
      | mem x hx => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [map_add, add_mul]
        exact add_mem hx hy
      | smul r x _ hx =>
        simp only [smul_eq_mul, map_mul, mul_assoc]
        exact mul_mem (Subalgebra.algebraMap_mem _ r) hx
  have : Algebra.FiniteType Γ(T.left, ⊤)
      (i.ker.ideal ⟨⊤, isAffineOpen_top T.left⟩).extendedReesAlgebra :=
    ⟨(Subalgebra.fg_top _).mpr hfg⟩
  obtain ⟨c, hc, -⟩ := Scheme.IdealSheafData.exists_deformationSpace_chart i.ker
    ⟨⊤, isAffineOpen_top T.left⟩
  let g := (Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
    (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)
  have hg : IsAffineHom g ∧ LocallyOfFiniteType g := by
    have : IsIso (isAffineOpen_top T.left).fromSpec := by
      rw [IsAffineOpen.fromSpec_top]
      infer_instance
    have : IsIso c := hc.isIso_fst_of_isIso
    have hgc : g = inv c ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, ⊤)
        (i.ker.ideal ⟨⊤, isAffineOpen_top T.left⟩).extendedReesAlgebra)) ≫
          (isAffineOpen_top T.left).fromSpec := (IsIso.eq_inv_comp c).mpr hc.w
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, ⊤)
        (i.ker.ideal ⟨⊤, isAffineOpen_top T.left⟩).extendedReesAlgebra))) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr inferInstance)
    rw [hgc]
    exact ⟨inferInstance, inferInstance⟩
  have := hg.1
  have := hg.2
  exact isSeparatedDMFiniteType_of_atlas_square Z D.total hZ D.projection p.left hE hS hsm g a ha

end HodgeAtoms.Stack
