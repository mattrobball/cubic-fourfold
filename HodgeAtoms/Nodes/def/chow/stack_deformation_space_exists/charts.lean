module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.chart_transport
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.two_charts
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.deformation_space.local_comparison
import HodgeAtoms.Nodes.«def».chow.deformation_space.flat_rigidity
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.etale_chart_cube
import HodgeAtoms.Nodes.Concepts.etale_chart_cube_cells
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two étale morphisms `τ : h_P ⟶ L`, surjective, and `τ' : h_{P'} ⟶ L` to a Deligne–Mumford stack
have a common étale refinement by a scheme which covers `P'`. -/
private theorem exists_common_etale_chart {L : StackInGroupoids.{u}} (hL : IsDeligneMumford L)
    {P P' : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack P) L)
    (hτ : IsRepresentableWith (HoldsViaSome @Etale) τ)
    (hτs : IsRepresentableWith (HoldsViaSome @Surjective) τ)
    (τ' : StackInGroupoids.Hom (schemeStack P') L)
    (hτ' : IsRepresentableWith (HoldsViaSome @Etale) τ') :
    ∃ (V : Scheme.{u}) (d : V ⟶ P) (d' : V ⟶ P'), Etale d ∧
      IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap d') ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (schemeStackMap d') ∧
      Nonempty (@Iso ((schemeStack V).toSchPseudofunctor ⟶ L.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory ((schemeStackMap d).vcomp τ)
        ((schemeStackMap d').vcomp τ')) := by
  obtain ⟨V, c, d, hcE, -, hd, hE, hS⟩ :=
    exists_fibreProduct_chart τ' (schemeStack_isDeligneMumford P') hL τ hτ
  have hS' := hS hτs
  have hsnd : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} τ' τ) :=
    isRepresentableWith_fst_of_isTwoCartesian (W' := twoFibreProductStack τ' τ)
      (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian τ' τ)) hτ'
  have hdE := compositionRepresentableEtale _ _ hcE hsnd
  obtain ⟨d', hd', -⟩ := schemeStackHom_representation
    (c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} τ' τ)
  have β := (chartSquareIso τ' τ c).symm
  change IsRepresentableWith _ (c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} τ' τ) at hdE
  rw [hd] at hdE
  rw [hd'] at hE hS'
  rw [hd, hd'] at β
  exact ⟨V, d, d', etale_of_isRepresentableWith_etale_schemeStackMap d hdE, hE, hS', ⟨β⟩⟩

/-- If the scheme `S` over `P` is the base change of `ν : D ⟶ L` along `τ : h_P ⟶ L` and `p ∘ τ` is given by
`m : P ⟶ A`, then `p ∘ ν` is given on the chart `S` of `D` by the composite of `S ⟶ P` and `m`. -/
private theorem vcomp_vcomp_eq_of_chart {S P A : Scheme.{u}} {D L : StackInGroupoids.{u}}
    {a : StackInGroupoids.Hom (schemeStack S) D} {q : S ⟶ P} {ν : StackInGroupoids.Hom D L}
    {τ : StackInGroupoids.Hom (schemeStack P) L} (h : IsTwoCartesian a (schemeStackMap q) ν τ)
    (p : StackInGroupoids.Hom L (schemeStack A)) (m : P ⟶ A) (hm : τ.vcomp p = schemeStackMap m) :
    a.vcomp (ν.vcomp p) = schemeStackMap (q ≫ m) := by
  obtain ⟨c⟩ := h.twoCell
  let p' : L.toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor := p
  have h3 : (a.vcomp ν).vcomp p = ((schemeStackMap q).vcomp τ).vcomp p :=
    hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c p')
  have h4 : (schemeStackMap q).vcomp (τ.vcomp p) = (schemeStackMap q).vcomp (schemeStackMap m) :=
    congrArg (fun k : StackInGroupoids.Hom (schemeStack P) (schemeStack A) =>
      (schemeStackMap q).vcomp k) hm
  exact (vcomp_assoc_schemeStack a ν p).trans (h3.trans
    ((vcomp_assoc_schemeStack (schemeStackMap q) τ p).symm.trans
      (h4.trans (schemeStackMap_comp_eq q m).symm)))

/-- Let `Z` be a stack, `W` a centre with ideals `I` and `I'` in charts `t` and `t'` of `Z`, and let
`L` be a Deligne–Mumford stack over `Z` and over the affine line of `B` with étale morphisms `τ`,
surjective, and `τ'` from the affine lines of the charts. If a stack `D` over `L` has the deformation
space of `I` as its base change along `τ`, then it has the deformation space of `I'` as its base
change along `τ'`. -/
theorem exists_deformation_chart {W Z L : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    {B U T U' T' : Scheme.{u}} {i : U ⟶ T} [AlgebraicGeometry.IsClosedImmersion i]
    {j : StackInGroupoids.Hom (schemeStack U) W} {t : StackInGroupoids.Hom (schemeStack T) Z}
    (h : IsTwoCartesian j (schemeStackMap i) w t)
    {i' : U' ⟶ T'} [AlgebraicGeometry.IsClosedImmersion i']
    {j' : StackInGroupoids.Hom (schemeStack U') W} {t' : StackInGroupoids.Hom (schemeStack T') Z}
    (h' : IsTwoCartesian j' (schemeStackMap i') w t') (b : T ⟶ B) (b' : T' ⟶ B)
    (hL : IsDeligneMumford L)
    (p₁ : StackInGroupoids.Hom L Z) (p₂ : StackInGroupoids.Hom L (schemeStack 𝔸(PUnit.{u + 1}; B)))
    (τ : StackInGroupoids.Hom (schemeStack 𝔸(PUnit.{u + 1}; T)) L)
    (hτ : IsRepresentableWith (HoldsViaSome @Etale) τ)
    (hτs : IsRepresentableWith (HoldsViaSome @Surjective) τ)
    (δ : @Iso ((schemeStack 𝔸(PUnit.{u + 1}; T)).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (τ.vcomp p₁)
      ((schemeStackMap (𝔸(PUnit.{u + 1}; T) ↘ T)).vcomp t))
    (h₂ : τ.vcomp p₂ = schemeStackMap (AffineSpace.map PUnit.{u + 1} b))
    (τ' : StackInGroupoids.Hom (schemeStack 𝔸(PUnit.{u + 1}; T')) L)
    (hτ' : IsRepresentableWith (HoldsViaSome @Etale) τ')
    (δ' : @Iso ((schemeStack 𝔸(PUnit.{u + 1}; T')).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (τ'.vcomp p₁)
      ((schemeStackMap (𝔸(PUnit.{u + 1}; T') ↘ T')).vcomp t'))
    (h₂' : τ'.vcomp p₂ = schemeStackMap (AffineSpace.map PUnit.{u + 1} b'))
    {D : StackInGroupoids.{u}} {ν : StackInGroupoids.Hom D L}
    {a : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D}
    (ha : IsTwoCartesian a
      (schemeStackMap (Scheme.IdealSheafData.deformationSpace i.ker).hom) ν τ) :
    ∃ a' : StackInGroupoids.Hom
        (schemeStack (Scheme.IdealSheafData.deformationSpace i'.ker).left) D,
      IsTwoCartesian a' (schemeStackMap (Scheme.IdealSheafData.deformationSpace i'.ker).hom) ν τ' ∧
      a'.vcomp (ν.vcomp p₂) = schemeStackMap
        ((Scheme.IdealSheafData.deformationSpace i'.ker).hom ≫ AffineSpace.map PUnit.{u + 1} b') := by
  obtain ⟨V, d, d', hd, hE, hS, ⟨β⟩⟩ := exists_common_etale_chart hL τ hτ hτs τ' hτ'
  have hd' : Etale d' := etale_of_isRepresentableWith_etale_schemeStackMap d' hE
  have e := nonempty_iso_of_vcomp_iso τ τ' d d' β
  have hI := centre_comap_eq_of_two_charts h h'
    (nonempty_iso_of_two_comp_iso p₁ τ _ t δ τ' _ t' δ' e)
  have hm := comp_eq_of_two_charts_iso p₂ τ _ h₂ τ' _ h₂' e
  have hc : ∀ l, d'.appTop (AffineSpace.coord T' l) = d.appTop (AffineSpace.coord T l) := by
    intro l
    have e'' := congrArg (fun m : V ⟶ 𝔸(PUnit.{u + 1}; B) => m.appTop (AffineSpace.coord B l)) hm
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.map_appTop_coord] using e''.symm
  obtain ⟨k, hk⟩ := Scheme.IdealSheafData.exists_deformationSpace_pullback_iso i'.ker i.ker d' d
    hI.symm hc
  obtain ⟨a', ha'⟩ := exists_chart_of_rigid_comparison ha τ'
    (Scheme.IdealSheafData.deformationSpace i'.ker).hom d d' β hE hS k hk
    (fun r g hr hg => by
      have := hr
      exact Scheme.IdealSheafData.deformationSpace_flat_hom_ext i'.ker i.ker d' d hc r g
        (r ≫ k.hom) hg (by rw [Category.assoc, hk]))
  exact ⟨a', ha', vcomp_vcomp_eq_of_chart ha' p₂ _ h₂'⟩

end HodgeAtoms.Stack
