module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_conormal_map
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import HodgeAtoms.Nodes.def.scheme_theoretic_invariance_of_zero_section_center.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.rees_projection_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.center_actions_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.exceptional_family_zero
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "pback" => Scheme.Modules.pullback
theorem exceptionalCenter_section_and_quotient
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, Order.coheight z = 0 → Order.coheight (I.subschemeι z) = r)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let hX : «def.projective_variety» X.left X.hom := ⟨inferInstance, inferInstance⟩
    let Z₀ : Over S := Over.mk (I.subschemeι ≫ X.hom)
    let i_c : Z₀ ⊗ 𝟙_ (Over S) ⟶ X ⊗ Pline :=
      Over.homMk I.subschemeι rfl ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2)
    let Ic := i_c.left.ker
    let W' : Over S := Over.mk (Ic.blowUpπ ≫ (X ⊗ Pline).hom)
    let lift := liftedActionOnZeroSectionBlowup X hX I r hr hcodim
    let J := Ic.exceptionalDivisor
    let D' : Over S := Over.mk (J.subschemeι ≫ W'.hom)
    let Dhat : Over S :=
      Over.mk ((masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
        (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
    ∀ (actD : ModObj (T).X D'),
      letI : ModObj (T).X W' := Classical.choose lift.2
      letI : ModObj (T).X D' := actD
      IsModHom (T).X (Over.homMk J.subschemeι rfl : D' ⟶ W') →
      let πC := (Ic.comapIso Ic.blowUpπ).hom ≫ pullback.snd Ic.blowUpπ Ic.subschemeι
      ∀ (hJ : J.IsEffectiveCartier) (eZ : Ic.subscheme ≅ I.subscheme)
        (hx : Ic.subschemeι ≫ (fst X Pline).left = eZ.hom ≫ I.subschemeι)
        (sq : IsPullback J.subschemeι πC Ic.blowUpπ Ic.subschemeι)
        (G : I.subscheme.Modules) (f : I.subschemeι.conormal.obj ⟶ G)
        (split : (pback eZ.hom).obj G ≅ Ic.subschemeι.conormal.obj),
        (pback eZ.hom).map f ≫ split.hom = Stack.conormalSquareMap hx →
        let πZ := πC ≫ eZ.hom
        let M := (InvertibleSheaf.pullback J.subschemeι).obj hJ.toInvertibleSheaf
        let R : (pback πZ).obj G ⟶ M.obj :=
          (pullbackComp πC eZ.hom).inv.app G ≫ (pback πC).map split.hom ≫
          Stack.conormalCartesianMap sq ≫ J.subschemeι.conormalObjIsoPullbackKer.hom ≫
          (pback J.subschemeι).map (eqToHom ((congrArg Scheme.IdealSheafData.sheaf
            J.ker_subschemeι).trans hJ.toInvertibleSheaf_obj.symm))
        letI : ModObj (T).X Z₀ := ModObj.trivialAction (T).X Z₀
        letI : ModObj (T).X Dhat := g.exceptionalAction
        ∃ (hs_w : g.zeroSection ≫ Dhat.hom = Z₀.hom)
          (_ : IsModHom (T).X (Over.homMk g.zeroSection hs_w : Z₀ ⟶ Dhat))
          (eD : Dhat ≅ D'), IsModHom (T).X eD.hom ∧
          (g.zeroSection ≫ eD.hom.left) ≫ πZ = 𝟙 I.subscheme ∧
          (pback (g.zeroSection ≫ eD.hom.left)).map ((pback πZ).map f ≫ R) = 0 ∧
          Nonempty ((pback (g.zeroSection ≫ eD.hom.left)).obj M.obj ≅ 𝟙_ I.subscheme.Modules) := by
  intro hX Z₀ i_c Ic W' lift J D' Dhat actD hmodD πC hJ eZ hx sq G f split hsplit1 πZ M R
  obtain ⟨eW, eD, heW_bd, heD_sq, htriv, hmodW, hmodD_e, hs_w, hmodS⟩ :=
    degenerationCenter_actions_equivariant X I r hr hcodim g actD hmodD
  let s_over : Z₀ ⟶ Dhat := Over.homMk g.zeroSection hs_w
  let s' : Z₀ ⟶ D' := s_over ≫ eD.hom
  have hs'_J : s'.left ≫ J.subschemeι = g.centerComponent.left ≫ eW.hom.left := by
    have hcomp_over : s_over ≫ masterBlowupExceptionalι X I = g.centerComponent := by
      apply Over.OverMorphism.ext
      have hg := congrArg (· ≫ eqToHom (masterBlowup_left X I).symm) g.center_eq
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hg
      change g.zeroSection ≫ (masterBlowupExceptionalι X I).left = g.centerComponent.left
      rw [masterBlowupExceptionalι_left]
      exact hg.symm
    have h1 : s' ≫ (Over.homMk J.subschemeι rfl : D' ⟶ W') = g.centerComponent ≫ eW.hom := by
      dsimp only [s']
      rw [Category.assoc, heD_sq, ← Category.assoc, hcomp_over]
    exact congrArg CommaMorphism.left h1
  have hJ_blow : J.subschemeι ≫ Ic.blowUpπ = πC ≫ Ic.subschemeι := sq.w
  have hsπ : s'.left ≫ πZ = 𝟙 I.subscheme := by
    apply (cancel_mono I.subschemeι).mp
    have hb : eW.hom.left ≫ Ic.blowUpπ = (masterBlowupBlowdown X I).left :=
      congrArg CommaMorphism.left heW_bd
    have hf : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫ (fst X Pline).left =
        𝟙 X.left := congrArg CommaMorphism.left (CartesianMonoidalCategory.lift_fst (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)))
    have hh : πZ ≫ I.subschemeι = J.subschemeι ≫ Ic.blowUpπ ≫ (fst X Pline).left := by
      dsimp only [πZ]
      rw [Category.assoc, ← hx, ← Category.assoc, ← hJ_blow, Category.assoc]
    erw [Category.id_comp, Category.assoc, hh, ← Category.assoc, hs'_J,
      Category.assoc, ← Category.assoc eW.hom.left, hb, ← Category.assoc,
      g.center_over, Category.assoc, hf, Category.comp_id]
  have hJ_sq : J.subschemeι ≫ (Ic.blowUpπ ≫ (fst X Pline).left) = πZ ≫ I.subschemeι := by
      rw [← Category.assoc, sq.w, Category.assoc, hx, ← Category.assoc]
  have hN_rees := exceptionalCenter_reesQuot_proj_zero hx sq hJ_sq _ split.hom hsplit1
      (J.subschemeι.conormalObjIsoPullbackKer.hom ≫
        (pback J.subschemeι).map (eqToHom ((congrArg Scheme.IdealSheafData.sheaf
          J.ker_subschemeι).trans hJ.toInvertibleSheaf_obj.symm))) s'.left
      (exceptionalCenterFamily_conormal_vanish X I g eW heW_bd s' hs'_J πZ hsπ hJ hJ_sq)
  exact ⟨hs_w, hmodS, eD, hmodD_e, hsπ, hN_rees, htriv hJ⟩

end HodgeAtoms
