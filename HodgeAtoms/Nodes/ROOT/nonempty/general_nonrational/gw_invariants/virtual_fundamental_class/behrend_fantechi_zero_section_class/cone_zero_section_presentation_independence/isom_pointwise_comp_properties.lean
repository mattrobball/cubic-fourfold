module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_two_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.cone_isom_descent
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

open StacksBridge

attribute [local instance] CategoryTheory.uliftCategory

/-- Separatedness, quasi-compactness and local finite type of the map of pointwise isomorphism
presheaves induced by `p`, pulled back to a scheme, reduce to the same properties for the
isomorphism presheaves of lifts to the two-fibre product with an étale surjective chart. -/
theorem isomPointwise_comp_properties {E X : SchPseudofunctor.{0}} {U P Z : Scheme.{0}}
    (p : E ⟶ X) (u : (schemeStack U).toSchPseudofunctor ⟶ X)
    (huEt : IsRepresentableWith (HoldsViaSome @Etale) u)
    (huSurj : IsRepresentableWith (HoldsViaSome @Surjective) u)
    (hchart : ∀ (W : Scheme.{0}) (s : W ⟶ U)
      (a' b' : (schemeStack W).toSchPseudofunctor ⟶ E)
      (σ : a' ≫ p ≅ (HodgeAtoms.schemeStackMap s) ≫ u)
      (σ' : b' ≫ p ≅ (HodgeAtoms.schemeStackMap s) ≫ u),
      IsAlgebraicSpace (StacksBridge.isomPointwise
          (TauCeti.Stack.twoFiberProduct.lift p u a' (HodgeAtoms.schemeStackMap s) σ)
          (TauCeti.Stack.twoFiberProduct.lift p u b' (HodgeAtoms.schemeStackMap s) σ')) →
      IsSeparatedHom (StacksBridge.isomPointwiseToBase
          (TauCeti.Stack.twoFiberProduct.lift p u a' (HodgeAtoms.schemeStackMap s) σ)
          (TauCeti.Stack.twoFiberProduct.lift p u b' (HodgeAtoms.schemeStackMap s) σ')) ∧
        IsQuasiCompactHom (StacksBridge.isomPointwiseToBase
          (TauCeti.Stack.twoFiberProduct.lift p u a' (HodgeAtoms.schemeStackMap s) σ)
          (TauCeti.Stack.twoFiberProduct.lift p u b' (HodgeAtoms.schemeStackMap s) σ')) ∧
        HoldsViaSome @LocallyOfFiniteType (StacksBridge.isomPointwiseToBase
          (TauCeti.Stack.twoFiberProduct.lift p u a' (HodgeAtoms.schemeStackMap s) σ)
          (TauCeti.Stack.twoFiberProduct.lift p u b' (HodgeAtoms.schemeStackMap s) σ')))
    (a b : (schemeStack P).toSchPseudofunctor ⟶ E)
    (halg : IsAlgebraicSpace (StacksBridge.isomPointwise a b))
    (halg' : IsAlgebraicSpace (StacksBridge.isomPointwise (a.vcomp p) (b.vcomp p)))
    (z : CategoryTheory.yoneda.obj Z ⟶ StacksBridge.isomPointwise (a.vcomp p) (b.vcomp p)) :
    IsSeparatedHom (pullback.snd (isomPointwiseComp p a b) z) ∧
      IsQuasiCompactHom (pullback.snd (isomPointwiseComp p a b) z) ∧
      HoldsViaSome @LocallyOfFiniteType (pullback.snd (isomPointwiseComp p a b) z) := by
  obtain ⟨W, e, g, s, hEt, hSurj, σ, Θ, hz⟩ :=
    isomPointwise_chart_section_exists p u huEt huSurj a b z
  haveI := hEt
  haveI : Smooth e := inferInstance
  haveI := hSurj
  have sq1 := isomPointwise_twoFibre_isPullback p u
    ((HodgeAtoms.schemeStackMap g).vcomp a) ((HodgeAtoms.schemeStackMap g).vcomp b) s σ Θ
  rw [← isomPointwisePoint_def] at sq1
  have sq2 := isomPointwiseRestrict_comp_isPullback g p a b
  set iso := isomPointwiseIsoOfIso
    (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) a p))
    (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) b p)) with hisodef
  have sq2' : IsPullback (isomPointwiseRestrict g a b)
      (isomPointwiseComp p ((HodgeAtoms.schemeStackMap g).vcomp a)
        ((HodgeAtoms.schemeStackMap g).vcomp b))
      (isomPointwiseComp p a b)
      (iso.hom ≫ isomPointwiseRestrict g (a.vcomp p) (b.vcomp p)) :=
    sq2.of_iso (Iso.refl _) (Iso.refl _) iso.symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  have S := IsPullback.paste_horiz sq1 sq2'
  have hbot := S.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (fst' := _) (snd' := _) (f' := isomPointwiseComp p a b) (g' := CategoryTheory.yoneda.map e ≫ z)
    (by simp; rfl) (by simp; rfl) (by simp) (by rw [← hz]; simp)
  let e' := hbot.isoPullback ≪≫
    (pullbackLeftPullbackSndIso (isomPointwiseComp p a b) z (CategoryTheory.yoneda.map e)).symm
  have he' : e'.inv ≫ StacksBridge.isomPointwiseToBase
      (TauCeti.Stack.twoFiberProduct.lift p u ((HodgeAtoms.schemeStackMap g).vcomp a)
        (HodgeAtoms.schemeStackMap s) σ)
      (TauCeti.Stack.twoFiberProduct.lift p u ((HodgeAtoms.schemeStackMap g).vcomp b)
        (HodgeAtoms.schemeStackMap s) (Θ.symm ≪≫ σ)) = pullback.snd (pullback.snd (isomPointwiseComp p a b) z)
      (CategoryTheory.yoneda.map e) := by
    show ((pullbackLeftPullbackSndIso (isomPointwiseComp p a b) z
      (CategoryTheory.yoneda.map e)).hom ≫ hbot.isoPullback.inv) ≫ _ = _
    rw [Category.assoc, hbot.isoPullback_inv_snd, pullbackLeftPullbackSndIso_hom_snd]
  have hF : IsAlgebraicSpace (pullback (isomPointwiseComp p a b) z) :=
    isAlgebraicSpace_pullback _ z halg (IsAlgebraicSpace.yoneda_obj Z) halg'
  obtain ⟨h1, h2, h3⟩ := hchart W s _ _ σ (Θ.symm ≪≫ σ)
    (IsAlgebraicSpace.of_iso e'.symm (isAlgebraicSpace_pullback _ _ hF
      (IsAlgebraicSpace.yoneda_obj W) (IsAlgebraicSpace.yoneda_obj Z)))
  exact ⟨isSeparatedHom_of_pullback_snd_smooth_surjective hF.representableDiagonal e hSurj
      (isSeparatedHom_of_iso e'.symm he' h1),
    isQuasiCompactHom_of_pullback_snd_smooth_surjective e hSurj
      (isQuasiCompactHom_of_iso e'.symm he' h2),
    holdsViaSome_lft_of_pullback_snd_smooth_surjective hF e
      (holdsViaSome_lft_of_iso e'.symm he' h3)⟩

end HodgeAtoms.Stack
