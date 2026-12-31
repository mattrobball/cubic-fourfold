module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_regular
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin.zero_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin.zero_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin.cap_pull
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_chart_zero_fibre

public section

open CategoryTheory AlgebraicGeometry
open Stacks.WeilCohomology
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ

open Stack TauCeti.AlgebraicGeometry

open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.Spaces

private theorem bigJFixed_chart_parameter {A : Scheme.{0}} {D : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (schemeStack A) D) (he : p.IsFiberwiseEquiv)
    (t : StackInGroupoids.Hom D (schemeStack 𝔸(PUnit.{1}; S)))
    (hf : IsFlatMorphismDMStacks t) (τ : A ⟶ 𝔸(PUnit.{1}; S))
    (hτ : p.vcomp t = schemeStackMap τ) :
    Stacks.Divisors.IsEffectiveCartierDivisor (Stacks.Divisors.zeroScheme A
      (Stacks.AlgebraicGeometry.Scheme.unitModule A) (τ.appTop (AffineSpace.coord S PUnit.unit))) := by
  have hpE := isRepresentableWith_holdsViaSome_of_app_isEquivalence
    (schemeStack A).isGroupoid D.isGroupoid p
    (fun b => (StackInGroupoids.Hom.isFiberwiseEquiv_iff p).mp he b.unop)
    @Etale (fun _ => by infer_instance)
  have hpS := isRepresentableWith_holdsViaSome_of_app_isEquivalence
    (schemeStack A).isGroupoid D.isGroupoid p
    (fun b => (StackInGroupoids.Hom.isFiberwiseEquiv_iff p).mp he b.unop)
    @Surjective (fun _ => by infer_instance)
  have : Flat τ := flat_of_isFlatMorphismDMStacks t hf p hpE hpS τ hτ
  let L := Stacks.AlgebraicGeometry.Scheme.unitModule A
  let g := τ.appTop (AffineSpace.coord S PUnit.unit)
  have hr := (Stacks.AlgebraicGeometry.isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection
    A L (Stacks.PresheafOfModules.sectionOfTop L.val g)).mpr (isRegularSection_coord_of_flat τ)
  have et : (Stacks.PresheafOfModules.sectionOfTop L.val g).eval (Opposite.op ⊤) = g :=
    Stacks.PresheafOfModules.sectionOfTop_val_top L.val g
  rw [et] at hr
  exact hr

/-- The supported Cartier intersection of the total cap is the pullback from the centre. -/
theorem bigJFixed_cap_zero (X X' : Over S)
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ S)]
    [AlgebraicGeometry.IsIntegral X'.left] [IsLocallyNoetherian X'.left] [IsProjective X'.hom]
    [LocallyOfFiniteType (X'.left ↘ S)]
    (m m' : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension m' X'.hom]
    [Smooth X.hom] [Smooth X'.hom] (f : X ⟶ X') [LocallyOfFiniteType f.left]
    (c k k' : ℕ) (h : 2 * c + 2 * k = 2 * m) (h' : 2 * c + 2 * k' = 2 * m')
    (d : ℕ) (hd : m + d = m')
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hY : IsSeparatedDMFiniteType (schemeOverStack X'))
    (i : StackOver.Hom (schemeOverStack X) (schemeOverStack X'))
    (hi : i.left = schemeStackMap f.left)
    (α : Stacks.Chow.chowCohomologyComponent C₀ G₀ X'.hom c) :
    let t : StackOver.Hom (schemeOverStack X') (schemeOverStack X') := 𝟙 (schemeOverStack X').toOver
    let W := StackOver.twoFibreProduct t i
    let hW := twoFibreProduct_dmFiniteType hX hY hY i t
    let eX := (chowGroupSchemeStackHom ℂ X.left k).toIntLinearMap.baseChange ℚ
    ∀
      (F : RefinedGysinGeometry i t d hW)
      (z : rationalChowGroup (schemeOverStack X).X k)
      (_ : eX z =
          (1 : ℚ) ⊗ₜ[ℤ] (tauCeti_chowEquiv X.hom k).symm
            (Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom
        (show (m : ℤ) - c = k by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ X.hom m c
          (Stacks.Chow.chowCohomologyRestrictionOfEq C₀ X.hom X'.hom (Over.w f) G₀
            (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α))))
      (χ : StackOver.Hom (F.deformation.zero.toStackOver F.deformation.total) (schemeOverStack X))
      (_ : χ.left = F.embed.left.vcomp ((bundleProj hW.1 F.bundle).left.vcomp
        (StackOver.twoFibreProductSnd t i).left))
      (hf : IsFlatMorphismDMStacks χ.left)
      (hr : IsPureRelativeDimensionDMStacks χ.left (0 + d + 0))
      (T : Over S) [IsLocallyNoetherian T.left] [IsSeparated T.hom]
    [QuasiCompact T.hom] [LocallyOfFiniteType T.hom]
    (hT : IsSeparatedDMFiniteType (schemeOverStack T))
    (p : StackOver.Hom (schemeOverStack T) F.deformation.total)
    (he : p.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hT F.deformationFinite p)
    (u : T ⟶ X') [LocallyOfFiniteType u.left]
    (hu : p.left.vcomp F.deformation.projection.left = schemeStackMap u.left)
    (hdim : Stacks.Chow.schemeDeltaDimension C₀ T.hom ≤ (((m' : ℤ) + 1 : ℤ) : EInt)),
    letI : T.left.Over S := ⟨T.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ S) := inferInstanceAs (LocallyOfFiniteType T.hom)
    let b := (tauCeti_chowEquiv T.hom (k' + 1)).symm
      (Stacks.Chow.chowGroupDegreeEquiv C₀ T.hom (show (m' : ℤ) + 1 - c = k' + 1 by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ T.hom ((m' : ℤ) + 1) c
          (Stacks.Chow.chowCohomologyRestrictionOfEq C₀ T.hom X'.hom (Over.w u) G₀
            (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α)))
    let eT := (exists_addEquiv_chowGroup_schemeStack ℂ T.left (k' + 1)).choose
    let y : rationalChowGroup (schemeOverStack T).X (k' + 1) := (1 : ℚ) ⊗ₜ[ℤ] eT.symm b
    let D := F.deformation
    let C := D.zero.toStackOver D.total
    ∀ (hC : IsSeparatedDMFiniteType C)
      (hι : IsProperMorphismDMStacks hC F.deformationFinite (D.zero.inclusionOver D.total)),
      let δ := (principalCartierChowIntersection_existsUnique F.deformationFinite D.zero hC hι
        D.parameter F.parameterFlat ⟨C.toBase, D.zero_isFibre⟩ k').exists.choose
      δ (chowProperPushforward ℂ _ hT F.deformationFinite p hp y) =
        rationalChowReindex (X := C.X) (show (k : ℤ) + ((0 + d + 0 : ℕ) : ℤ) = k' by omega)
          (rationalChowFlatPullback F.coneFinite hX χ hf (0 + d + 0) hr k z) := by
  intro t W hW eX F z hz χ hχ hf hr T hn hs hc hft hT p he hp u huft hu hdim
  let _ : T.left.Over S := ⟨T.hom⟩
  let _ : LocallyOfFiniteType (T.left ↘ S) := hft
  intro b eT y D C hC hι δ
  have hfin : IsRepresentableWith
      (fun {A : SchemePresheaf.{0}} {B : Scheme.{0}} (r : A ⟶ yoneda.obj B) =>
        ∃ (U : Scheme.{0}) (e : yoneda.obj U ≅ A), IsFinite (yoneda.preimage (e.hom ≫ r))) p.left := by
    refine IsRepresentableWith.of_fiberwiseEquiv (X := (schemeOverStack T).X)
      (Y := D.total.X) p.left he _ (fun B => ?_)
    refine ⟨B, Iso.refl _, ?_⟩
    simp
    infer_instance
  obtain ⟨τ,hτ,H⟩ := exists_finiteChart_zeroFibre D.zero hC D.parameter C.toBase D.zero_isFibre
    T.hom p hfin
  let g := τ.appTop (AffineSpace.coord S PUnit.unit)
  let I := Stacks.Divisors.zeroScheme T.left (Stacks.AlgebraicGeometry.Scheme.unitModule T.left) g
  let V : Over S := Over.mk (I.subschemeι ≫ T.hom)
  let _ : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ T.hom)
  let _ : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ T.hom))
  obtain ⟨hI,q,hq,hqinc,hcart⟩ := H
  have heq := isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hcart he
  obtain ⟨v,hv,hvf,hvt,hfl,hpr⟩ := bigJFixed_zero_map X X' f d hX hY i hi F χ hχ hf hr
    T V I.subschemeι p u hu q heq hqinc
  have hreg := bigJFixed_chart_parameter p.left he D.parameter F.parameterFlat τ hτ
  have hbc := bigJFixed_zero_compare X X' m m' f c k k' h h' d hd α T u hdim g hreg
    v.left (Over.w v) hvf
  let a := (tauCeti_chowEquiv X.hom k).symm
            (Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom
        (show (m : ℤ) - c = k by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ X.hom m c
          (Stacks.Chow.chowCohomologyRestrictionOfEq C₀ X.hom X'.hom (Over.w f) G₀
            (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α)))
  obtain ⟨yI,hyI,hpush⟩ := bigJFixed_cap_pull V X C hC hI hX q heq hq χ hf (0+d+0) hr v hv
    k k' (by omega) a z hz
  have hδ := (principalCartierChowIntersection_existsUnique F.deformationFinite D.zero hC hι
    D.parameter F.parameterFlat ⟨C.toBase, D.zero_isFibre⟩ k').exists.choose_spec
  refine Eq.trans ?_ hpush
  refine principalCartierChowIntersection_chart F.deformationFinite D.zero hC hι D.parameter
    F.parameterFlat C.toBase D.zero_isFibre k' δ hδ T hT p hp hfin τ hτ hI q hq hcart b _
    hbc y yI ?_ hyI
  exact congrArg (fun x => (1 : ℚ) ⊗ₜ[ℤ] x) (eT.apply_symm_apply b)

end HodgeAtoms
