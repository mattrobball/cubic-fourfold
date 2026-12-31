module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_flag.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.center_time_summand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.center_exceptional_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_components
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.projective_completion_bundle_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.SmoothPermanence
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.SmoothTargetPermanence
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

set_option backward.isDefEq.respectTransparency false in
/-- For the master degeneration of a smooth projective complex variety along a smooth integral centre of codimension at least two, the centre Z has normal summands N(Z/X) of weight −1 and a trivial line of weight 1 and is a torus fixed component. -/
theorem masterFixedNormalZ :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
      [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
      (r : ℕ) (hr : 2 ≤ r)
      (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
        (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
      (g : degenerationGeometry X.over I
        ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩),
      let W := masterEquivariantTarget X I
      letI : ModObj (T).X W.over := g.action
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint W.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := complexPoint_continuousSMul W.over
      let centre := masterCenterNormalData X I r hr hcodim
      let Z : SmoothProjectiveComplexVariety := centre.1
      let iZ : Z.over ⟶ W.over := centre.2.1.hom ≫ g.centerComponent
      let VZ : ({-1, 1} : Finset ℤ) → FiniteLocallyFreeSheaf Z.scheme := fun α =>
        if α.1 = -1 then centre.2.2.2.2.2.2.1.1 else FiniteLocallyFreeSheaf.free Z.scheme PUnit
      IsTorusFixedComponent W Z iZ ∧ IsNormalWeightDecomposition W Z iZ {-1, 1} VZ := by
  intro X I hI hsm r hr hc g
  refine ⟨(masterFixedComponents_isTorusFixedComponent X I r hr hc g).2.2, ?_⟩
  let W := masterEquivariantTarget X I
  let Z := (masterCenterNormalData X I r hr hc).1
  let : ModObj (T).X W.over := g.action
  let : ModObj (T).X Z.over := ModObj.trivialAction _ _
  let P := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let K := masterBlowupCentre X.over I
  let D := Over.mk (K.exceptionalDivisor.subschemeι ≫ K.blowUpπ ≫ (X.over ⊗ P).hom)
  let : ModObj (T).X D := g.exceptionalAction
  have hc₀ (z : I.subscheme) (hz : Order.coheight z = 0) :
      Order.coheight (I.subschemeι z) = r := by
    obtain ⟨m, hm, hmr⟩ := hc z
    rw [hz] at hm
    have : m = 0 := by exact_mod_cast hm
    simpa only [this, zero_add] using hmr.symm
  obtain ⟨hw, hms, hC, hE, t, ht, htp, hn, ho, ec, he⟩ :=
    degenerationCenter_exceptionalConormal_map X.over I r hr hc₀ g
  let C : FiniteLocallyFreeSheaf I.subscheme := ⟨I.subschemeι.conormal.obj, hC⟩
  have htiso := projectiveCompletionZeroConormalMap_isIso C hE t htp hn ho r
    (masterCenterNormalData X I r hr hc).2.2.2.2.2.2.1.rank_apply
  let j : D ⟶ W.over := masterBlowupExceptionalι X.over I
  let s : Z.over ⟶ D := Over.homMk g.zeroSection hw
  have hj : IsClosedImmersion j.left := by
    dsimp only [j]
    rw [masterBlowupExceptionalι_left]
    infer_instance
  have hcomp : s ≫ j = g.centerComponent := by
    apply Over.OverMorphism.ext
    have h := congrArg (· ≫ eqToHom (masterBlowup_left X.over I).symm) g.center_eq
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h
    change g.zeroSection ≫ (masterBlowupExceptionalι X.over I).left = _
    rw [masterBlowupExceptionalι_left]
    exact h.symm
  obtain ⟨hcl, hmi, hfl⟩ := degenerationCenter_conormal_locallyFree g
  have hs : IsClosedImmersion s.left := by
    have : IsClosedImmersion (s.left ≫ j.left) := by
      rw [← Over.comp_left, hcomp]
      exact hcl
    exact IsClosedImmersion.of_comp_isClosedImmersion s.left j.left
  have hreg : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsH1RegularImmersion s.left := by
    have := g.conormalQC
    have := g.sumQC
    have := g.unitQC
    have := g.unitProjectiveBundle
    have := projectiveCompletionBundle_smooth I.subschemeι.conormal.obj hC
    let π := g.deformationExceptional.hom ≫ @Scheme.Modules.projectiveBundleπ _ _ g.sumQC
    have hπ : Smooth π := by unfold π; infer_instance
    have hsec' : s.left ≫ π = 𝟙 Z.over.left := by
      have h := g.zeroSection_trivial_summand
      dsimp only at h
      change g.zeroSection ≫ π = 𝟙 I.subscheme
      unfold π
      rw [reassoc_of% h, Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ,
        IsIso.inv_hom_id_assoc]
    have : IsOpenImmersion (s.left ≫ π) := by rw [hsec']; infer_instance
    exact Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_of_comp_of_smooth
      s.left π (Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_of_isOpenImmersion _)
  have hmj : IsModHom (T).X j := g.exceptional_equivariant
  obtain ⟨l, hl⟩ := degenerationCenter_timeSummand X.over I g
  let e : C.obj ≅ s.left.conormal.obj :=
    asIso (projectiveCompletionZeroConormalMap C hE t htp hn ho) ≪≫ ec
  change IsNormalWeightDecomposition W Z (𝟙 Z.over ≫ g.centerComponent) {-1, 1}
    (fun a => if a.1 = -1 then C.dual else FiniteLocallyFreeSheaf.free Z.scheme PUnit)
  rw [Category.id_comp]
  exact normalWeightDecomposition_of_flag W Z D s j g.centerComponent hcomp hreg C hfl l e hl he

end HodgeAtoms
