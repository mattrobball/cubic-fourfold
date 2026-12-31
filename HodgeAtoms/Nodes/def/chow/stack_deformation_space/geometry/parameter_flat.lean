module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.rees_ring
import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open Ideal.extendedReesAlgebra

namespace HodgeAtoms.Stack

universe u

/-- The deformation space of a closed immersion in a scheme over a field is flat over the affine
line of the field. -/
@[blueprint "flat_deformation_space_over_line"]
theorem flat_deformationSpace_affineSpaceMap {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) :
    Flat ((Scheme.IdealSheafData.deformationSpace I).hom ≫ AffineSpace.map PUnit.{u + 1} f) := by
  let d := Scheme.IdealSheafData.deformationSpace I
  have key : ∀ x : d.left, ∃ (W : Scheme.{u}) (c : W ⟶ d.left), IsOpenImmersion c ∧
      (∃ w : W, c w = x) ∧ Flat (c ≫ d.hom ≫ AffineSpace.map PUnit.{u + 1} f) := by
    intro x
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := X) (x := (d.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)) x) (U := ⊤) trivial
    let V : X.affineOpens := ⟨U, hU⟩
    obtain ⟨c, hc, hcoord⟩ := Scheme.IdealSheafData.exists_deformationSpace_chart I V
    have := V.2.isOpenImmersion_fromSpec
    have hoi : IsOpenImmersion c :=
      MorphismProperty.of_isPullback hc.flip inferInstance
    refine ⟨_, c, hoi, ?_, ?_⟩
    · have hx : (d.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)) x ∈ Set.range V.2.fromSpec := by
        rw [V.2.range_fromSpec]
        exact hxU
      obtain ⟨p, hp⟩ := hx
      obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hc x p hp.symm
      exact ⟨w, hw⟩
    let E := CommRingCat.of ↥(I.ideal V).extendedReesAlgebra
    let g : Spec E ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) :=
      c ≫ d.hom ≫ AffineSpace.map PUnit.{u + 1} f
    let e := AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of k)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of (MvPolynomial PUnit.{u + 1} (CommRingCat.of k)) ⟶ E,
        Spec.map ψ = g ≫ e.hom := ⟨_, Spec.map_preimage _⟩
    have hg : g = Spec.map ψ ≫ e.inv := by rw [hψ, Category.assoc, e.hom_inv_id, Category.comp_id]
    obtain ⟨f', hf'⟩ : ∃ f' : CommRingCat.of k ⟶ Γ(X, V.1), Spec.map f' = V.2.fromSpec ≫ f :=
      ⟨_, Spec.map_preimage _⟩
    have hC : ∀ a : k, ψ.hom (MvPolynomial.C a) =
        algebraMap Γ(X, V.1) (I.ideal V).extendedReesAlgebra (f'.hom a) := by
      have h : CommRingCat.ofHom (MvPolynomial.C (σ := PUnit.{u + 1}) (R := k)) ≫ ψ =
          f' ≫ CommRingCat.ofHom (algebraMap Γ(X, V.1) (I.ideal V).extendedReesAlgebra) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_comp, hf', ← AffineSpace.SpecIso_inv_over
          (n := PUnit.{u + 1}) (CommRingCat.of k)]
        refine (Category.assoc _ _ _).symm.trans ?_
        rw [← hg]
        dsimp only [g]
        rw [Category.assoc, Category.assoc, AffineSpace.map_over]
        refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
        exact congrArg (· ≫ f) ((Category.assoc _ _ _).trans hc.w)
      intro a
      exact congrArg (fun m => m.hom a) h
    have hX : ψ.hom (MvPolynomial.X PUnit.unit) = tInv (I.ideal V) := by
      have h : g.appTop (AffineSpace.coord _ PUnit.unit) =
          (Scheme.ΓSpecIso E).inv (tInv (I.ideal V)) := by
        have h' := hcoord PUnit.unit
        rw [← AffineSpace.map_appTop_coord f] at h'
        simpa only [g, d, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h'
      rw [hg, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.SpecIso_inv_appTop_coord] at h
      have hn := congrArg (fun m => m.hom (MvPolynomial.X PUnit.unit))
        (Scheme.ΓSpecIso_inv_naturality ψ)
      exact (Scheme.ΓSpecIso E).commRingCatIsoToRingEquiv.symm.injective (hn.trans h)
    let α : Polynomial k ≃ₐ[k] MvPolynomial PUnit.{u + 1} k := (MvPolynomial.uniqueAlgEquiv k PUnit.{u + 1}).symm
    have hflat : ψ.hom.Flat := by
      have h₁ : (ψ.hom.comp α.toRingEquiv.toRingHom).Flat := by
        refine flat_extendedReesAlgebra_parameter (I.ideal V) f'.hom _ (fun a => ?_) ?_
        · exact (congrArg ψ.hom (α.commutes a)).trans (hC a)
        · refine (congrArg ψ.hom ?_).trans hX
          refine (AlgEquiv.symm_apply_eq _).2 ?_
          simp
      have h₂ := RingHom.Flat.comp (RingHom.Flat.of_bijective
        (f := α.symm.toRingEquiv.toRingHom) α.symm.bijective) h₁
      refine (congrArg RingHom.Flat (RingHom.ext fun z => ?_)).mp h₂
      exact congrArg ψ.hom (α.apply_symm_apply z)
    have : Flat (Spec.map ψ) := (HasRingHomProperty.Spec_iff (P := @Flat)).2 hflat
    change Flat g
    rw [hg]
    infer_instance
  choose W c hoi hsurj hflat using key
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat.{u})
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat)
    (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) d.left W c
      (fun x => ⟨x, (hsurj x).choose, (hsurj x).choose_spec⟩) hoi)).2 fun x => ?_
  exact hflat x

/-- The parameter of the deformation space of a closed immersion of stacks over a field is flat. -/
@[blueprint "stack_deformation_parameter_flat"]
theorem isFlatMorphismDMStacks_deformationParameter {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} (w : StackOver.Hom W Z)
    (hZ : IsSeparatedDMFiniteType Z) (D : StackDeformationSpace w) :
    IsFlatMorphismDMStacks D.parameter := by
  obtain ⟨A, t₀, hE, hS⟩ := hZ.1.exists_etale_atlas
  let s : A ⟶ Spec (CommRingCat.of k) :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj A)
      (Y := yoneda.obj (Spec (CommRingCat.of k))) (t₀.vcomp Z.toBase))
  have hs : t₀.vcomp Z.toBase = schemeStackMap s := by
    apply strongTrans_eq_of_pt
    intro V x
    have h : (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj (Spec (CommRingCat.of k)))
        (t₀.vcomp Z.toBase)).app (Opposite.op V) x.down.as = x.down.as ≫ s := by
      conv_lhs => rw [← yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj A)
        (Y := yoneda.obj (Spec (CommRingCat.of k))) (t₀.vcomp Z.toBase))]
      rfl
    rw [schemeStackMap_def]
    exact h
  let T : Over (Spec (CommRingCat.of k)) := Over.mk s
  let t : StackOver.Hom (schemeOverStack T) Z := CategoryTheory.Over.homMk t₀ hs
  obtain ⟨U, i, j, hi, hcart⟩ := exists_scheme_closed_chart w.left D.centreClosed t₀
  obtain ⟨a, ha, hpar⟩ := D.chart T t hE U i j hcart
  refine isFlatMorphismDMStacks_of_atlas D.parameter a
    (isRepresentableWith_fst_of_isTwoCartesian ha hE)
    (isRepresentableWith_fst_of_isTwoCartesian ha hS) ?_
  have hg : homOfStrongTrans (X := yoneda.obj _) (Y := yoneda.obj _) (a.vcomp D.parameter) =
      yoneda.map ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        AffineSpace.map PUnit.{u + 1} T.hom) := by
    refine (congrArg (homOfStrongTrans (X := yoneda.obj _) (Y := yoneda.obj _)) hpar).trans ?_
    rw [schemeStackMap_def]
    ext V x
    rfl
  rw [hg, yoneda.preimage_map]
  exact flat_deformationSpace_affineSpaceMap s i.ker

end HodgeAtoms.Stack
