module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_snd_sigma_natiso_left_affine
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothStrongLift
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductAlgebraic

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A natural isomorphism between two functors to an over category, both strictly over a
fibred projection to the big fppf site over `Spec K`, has identity underlying component at
every object: the component is the canonical `eqToHom` between the two (equal) bases. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data_fibre_extraction_snd_sigma_natiso_left"]
theorem natIsoOverLeftEqToHom
    (K : Type u) [Field K]
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    {𝒟 : Type*} [Category 𝒟]
    (p : 𝒟 ⥤ Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (hp : p.IsFibered)
    {S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS}
    {F G : 𝒟 ⥤ Over S}
    (hF : F ⋙ Over.forget S = p) (hG : G ⋙ Over.forget S = p)
    (α : F ≅ G) (x : 𝒟) :
    (α.hom.app x).left = eqToHom ((Functor.congr_obj hF x).trans (Functor.congr_obj hG x).symm) := by
  have : p.IsFibered := hp
  -- The comparison automorphism of `p` built from `α` and the two strict commutations.
  let β : p ≅ p :=
    (eqToIso hF.symm).trans ((Functor.isoWhiskerRight α (Over.forget S)).trans (eqToIso hG))
  have hβapp : ∀ z : 𝒟, β.hom.app z =
      eqToHom (Functor.congr_obj hF.symm z) ≫ (α.hom.app z).left ≫
        eqToHom (Functor.congr_obj hG z) := by
    intro z
    simp [β]
  have eqToHom_self : ∀ {Z : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (h : Z = Z),
      eqToHom h = 𝟙 Z := by
    intro Z h
    exact eqToHom_refl Z h
  -- The affine case gives that `β` is the identity on every object over an affine.
  have hβid_of_aff : ∀ z : 𝒟,
      IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj (p.obj z)) →
        β.hom.app z = 𝟙 (p.obj z) := by
    intro z hz
    have haff := natIsoOverLeftEqToHomAffine K B hS p hp hF hG α z hz
    rw [hβapp z, haff]
    simp only [eqToHom_trans]
    rw [eqToHom_self ((Functor.congr_obj hF.symm z).trans
      (((Functor.congr_obj hF z).trans (Functor.congr_obj hG z).symm).trans
        (Functor.congr_obj hG z)))]
  -- Affine opens of `p.obj x`, as open subobjects of the site.
  have hex : ∀ U : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj
        (p.obj x)).affineOpens,
      ∃ (W : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (m : W ⟶ p.obj x),
        IsOpenImmersion ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map m) ∧
        Set.range ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map m).base =
          ↑(U.val : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj
            (p.obj x)).Opens) ∧
        IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj W) := by
    intro U
    obtain ⟨W, m, h1, h2, h3⟩ := Stacks.AlgebraicGeometry.Space.exists_siteObject_of_opens B
      (Spec (CommRingCat.of K)) hS (p.obj x) U.val
    exact ⟨W, m, h1, h2, h3 U.property⟩
  choose W ι hιoi hιrange hιaff using hex
  -- On each affine open, `β` restricts to the identity, by naturality along a Cartesian lift.
  have hkey : ∀ U : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj
        (p.obj x)).affineOpens,
      ι U ≫ β.hom.app x = ι U ≫ 𝟙 (p.obj x) := by
    intro U
    let y : 𝒟 := Functor.IsPreFibered.pullbackObj (p := p)
      (show p.obj x = p.obj x from rfl) (ι U)
    let φ : y ⟶ x := Functor.IsPreFibered.pullbackMap (p := p)
      (show p.obj x = p.obj x from rfl) (ι U)
    have hpy : p.obj y = W U := Functor.IsPreFibered.pullbackObj_proj _ _
    have haffy : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj
        (p.obj y)) := by
      rw [hpy]
      exact hιaff U
    have hβy : β.hom.app y = 𝟙 (p.obj y) := hβid_of_aff y haffy
    have hnat := β.hom.naturality φ
    rw [hβy, Category.id_comp] at hnat
    have hfac : p.map φ = eqToHom (IsHomLift.domain_eq p (ι U) φ) ≫ ι U ≫
        eqToHom (IsHomLift.codomain_eq p (ι U) φ).symm :=
      IsHomLift.fac' p (ι U) φ
    rw [hfac] at hnat
    simp only [Category.assoc] at hnat
    have hnat2 := (cancel_epi (eqToHom (IsHomLift.domain_eq p (ι U) φ))).mp hnat
    rw [eqToHom_self (IsHomLift.codomain_eq p (ι U) φ).symm] at hnat2
    simpa using hnat2
  -- Hence `β` is the identity at `x`, by extensionality over the affine opens.
  have hβx : β.hom.app x = 𝟙 (p.obj x) := by
    apply Stacks.AlgebraicGeometry.BigFppfOver.hom_ext_of_openCover ι hιoi _ hkey
    intro t
    obtain ⟨_, ⟨A, hAaff, rfl⟩, hxA, -⟩ :=
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj
        (p.obj x)).isBasis_affineOpens.exists_subset_of_mem_open
          (Set.mem_univ t) isOpen_univ
    refine ⟨⟨A, hAaff⟩, ?_⟩
    have ht : t ∈ Set.range ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).map
        (ι ⟨A, hAaff⟩)).base := by
      rw [hιrange ⟨A, hAaff⟩]
      exact hxA
    obtain ⟨s, hs⟩ := ht
    exact ⟨s, hs⟩
  rw [hβapp x] at hβx
  apply (cancel_epi (eqToHom (Functor.congr_obj hF.symm x))).mp
  apply (cancel_mono (eqToHom (Functor.congr_obj hG x))).mp
  simp only [Category.assoc, eqToHom_trans]
  rw [hβx]
  exact (eqToHom_self _).symm

end HodgeAtoms.Stack.IntegralSubstack
