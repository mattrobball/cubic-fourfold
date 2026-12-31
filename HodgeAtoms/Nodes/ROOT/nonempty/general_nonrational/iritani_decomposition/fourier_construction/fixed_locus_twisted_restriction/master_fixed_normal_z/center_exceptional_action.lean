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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line
import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import HodgeAtoms.Nodes.def.scheme_theoretic_invariance_of_zero_section_center.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.exceptional_section_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_rees_weight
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
local notation "χℂ[" b "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))

/-- For any degeneration geometry `g` of `(X, I)` over `ℂ` with smooth connected center of
codimension `r ≥ 2`, the zero section `s_over : Z₀ ⟶ Dhat` is `T`-equivariant, and the
canonical projective-completion conormal map `ψ_C : C_{Z/X} ⟶ C_{Z/Dhat}` is a `T`-eigensheaf
morphism with weight `χℂ[-1]` for `(equivariantConormalPullbackIso s_over).hom`. -/
theorem degenerationCenter_exceptionalConormal_map
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, Order.coheight z = 0 → Order.coheight (I.subschemeι z) = r)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Z₀ : Over S := Over.mk (I.subschemeι ≫ X.hom)
    let Dhat : Over S :=
      Over.mk ((masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
        (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
    letI : ModObj (T).X Z₀ := ModObj.trivialAction (T).X Z₀
    letI : ModObj (T).X Dhat := g.exceptionalAction
    letI hzero : IsClosedImmersion g.zeroSection := by
      have : IsClosedImmersion g.centerComponent.left := (degenerationCenter_conormal_locallyFree g).1
      have hcomp : g.zeroSection ≫ (masterBlowupExceptionalι X I).left = g.centerComponent.left := by
        have hg := congrArg (· ≫ eqToHom (masterBlowup_left X I).symm) g.center_eq
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hg
        rw [masterBlowupExceptionalι_left]
        exact hg.symm
      have : IsClosedImmersion (masterBlowupExceptionalι X I).left := by
        rw [masterBlowupExceptionalι_left]; infer_instance
      have : IsClosedImmersion (g.zeroSection ≫ (masterBlowupExceptionalι X I).left) := by
        rw [hcomp]; infer_instance
      exact IsClosedImmersion.of_comp_isClosedImmersion g.zeroSection (masterBlowupExceptionalι X I).left
    ∃ (hs_w : g.zeroSection ≫ Dhat.hom = Z₀.hom)
      (hmod_s : IsModHom (T).X (Over.homMk g.zeroSection hs_w : Z₀ ⟶ Dhat))
      (hC : Scheme.Modules.isFiniteLocallyFree I.subscheme I.subschemeι.conormal.obj)
      (hE : Scheme.Modules.isFiniteLocallyFree I.subscheme
        (SheafOfModules.dual I.subschemeι.conormal.obj ⊞ 𝟙_ I.subscheme.Modules))
      (s_G : I.subscheme ⟶ Scheme.Modules.projectiveBundle
        ((Stack.dualQuasicoherent (⟨SheafOfModules.dual I.subschemeι.conormal.obj ⊞
          𝟙_ I.subscheme.Modules, hE⟩ : FiniteLocallyFreeSheaf I.subscheme)).obj :
          I.subscheme.Modules))
      (hs_G_cl : IsClosedImmersion s_G)
      (hs_G : s_G ≫ Scheme.Modules.projectiveBundleπ
        ((Stack.dualQuasicoherent (⟨SheafOfModules.dual I.subschemeι.conormal.obj ⊞
          𝟙_ I.subscheme.Modules, hE⟩ : FiniteLocallyFreeSheaf I.subscheme)).obj :
          I.subscheme.Modules) = 𝟙 I.subscheme)
      (hN0 : (pback s_G).map
        (Stack.schemeTautologicalIncl (⟨SheafOfModules.dual I.subschemeι.conormal.obj ⊞
          𝟙_ I.subscheme.Modules, hE⟩ : FiniteLocallyFreeSheaf I.subscheme) ≫
          (pback (Scheme.Modules.projectiveBundleπ
            ((Stack.dualQuasicoherent (⟨SheafOfModules.dual I.subschemeι.conormal.obj ⊞
              𝟙_ I.subscheme.Modules, hE⟩ : FiniteLocallyFreeSheaf I.subscheme)).obj :
              I.subscheme.Modules))).map biprod.fst) = 0)
      (hOiso : IsIso ((pback s_G).map
        (Stack.schemeTautologicalIncl (⟨SheafOfModules.dual I.subschemeι.conormal.obj ⊞
          𝟙_ I.subscheme.Modules, hE⟩ : FiniteLocallyFreeSheaf I.subscheme) ≫
          (pback (Scheme.Modules.projectiveBundleπ
            ((Stack.dualQuasicoherent (⟨SheafOfModules.dual I.subschemeι.conormal.obj ⊞
              𝟙_ I.subscheme.Modules, hE⟩ : FiniteLocallyFreeSheaf I.subscheme)).obj :
              I.subscheme.Modules))).map biprod.snd)))
      (e_conorm : letI := hs_G_cl; s_G.conormal.obj ≅ g.zeroSection.conormal.obj),
      letI : IsClosedImmersion s_G := hs_G_cl
      letI : IsModHom (T).X (Over.homMk g.zeroSection hs_w : Z₀ ⟶ Dhat) := hmod_s
      letI : IsClosedImmersion (Over.homMk g.zeroSection hs_w : Z₀ ⟶ Dhat).left := hzero
      let qZ := (snd (T).X Z₀).left
      let ψ_C : I.subschemeι.conormal.obj ⟶ g.zeroSection.conormal.obj :=
        projectiveCompletionZeroConormalMap ⟨I.subschemeι.conormal.obj, hC⟩ hE s_G hs_G hN0 hOiso ≫
          e_conorm.hom
      (pback qZ).map ψ_C ≫
          (equivariantConormalPullbackIso (G := (T).X) (Over.homMk g.zeroSection hs_w : Z₀ ⟶ Dhat)).hom =
        globalSectionsSmul ((pback qZ).obj I.subschemeι.conormal.obj)
            ((fst (T).X Z₀).left.appTop χℂ[-1]) ≫
          (pback qZ).map ψ_C := by
  intro Z₀ Dhat
  let : ModObj (T).X Z₀ := ModObj.trivialAction (T).X Z₀
  let : ModObj (T).X Dhat := g.exceptionalAction
  have hs_cl : IsClosedImmersion g.zeroSection := by
    have : IsClosedImmersion g.centerComponent.left := (degenerationCenter_conormal_locallyFree g).1
    have hcomp : g.zeroSection ≫ (masterBlowupExceptionalι X I).left = g.centerComponent.left := by
      have hg := congrArg (· ≫ eqToHom (masterBlowup_left X I).symm) g.center_eq
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hg
      rw [masterBlowupExceptionalι_left]
      exact hg.symm
    have : IsClosedImmersion (masterBlowupExceptionalι X I).left := by
      rw [masterBlowupExceptionalι_left]; infer_instance
    have : IsClosedImmersion (g.zeroSection ≫ (masterBlowupExceptionalι X I).left) := by
      rw [hcomp]; infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion g.zeroSection (masterBlowupExceptionalι X I).left
  have hX : «def.projective_variety» X.left X.hom := ⟨inferInstance, inferInstance⟩
  -- Direct eliminations keep the large nested blowup data shared.
  refine Exists.elim (equivariant_exceptional_normal_line X hX I r hr hcodim).2.2.2.2 ?_
  intro hJ h
  refine Exists.elim h ?_
  intro eZ h
  refine Exists.elim h ?_
  intro hx h
  refine Exists.elim h ?_
  intro ht h
  refine Exists.elim h ?_
  intro hC h
  refine Exists.elim h ?_
  intro hE h
  refine Exists.elim h ?_
  intro hrank h
  refine Exists.elim h ?_
  intro sq h
  refine Exists.elim h ?_
  intro eHat h
  refine Exists.elim h ?_
  intro hp h
  refine Exists.elim h ?_
  intro split h
  have hsplit1 := h.1
  refine Exists.elim h.2.2 ?_
  intro actD h
  refine Exists.elim h ?_
  intro actP h
  refine Exists.elim h ?_
  intro he h
  refine Exists.elim h ?_
  intro ha_eq h
  refine Exists.elim h ?_
  intro hq_eq h
  refine Exists.elim h ?_
  intro hbase h
  have hmodD := h.1
  refine Exists.elim h.2.2 ?_
  intro iso h
  refine Exists.elim h ?_
  intro linW h
  refine Exists.elim h ?_
  intro linM h
  refine Exists.elim h ?_
  intro linA h
  refine Exists.elim h ?_
  intro linB h
  refine Exists.elim h ?_
  intro linK h
  refine Exists.elim h ?_
  intro linE h
  have hEpiRees := h.1
  have hReesSerre := h.2.1
  have hInclLin := h.2.2.2.2.1
  have hLinN := h.2.2.2.2.2.1.1
  have hLinO := h.2.2.2.2.2.1.2
  obtain ⟨hs_w, hmodS, eD, hmodD_e, hsπ, hN_rees, ⟨eM⟩⟩ :=
    exceptionalCenter_section_and_quotient X I r hr hcodim g actD hmodD hJ eZ hx sq _ _ split hsplit1
  let i_c : Z₀ ⊗ 𝟙_ (Over S) ⟶ X ⊗ Pline :=
    Over.homMk I.subschemeι rfl ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2)
  let Ic := i_c.left.ker
  let W' : Over S := Over.mk (Ic.blowUpπ ≫ (X ⊗ Pline).hom)
  let J := Ic.exceptionalDivisor
  let D' : Over S := Over.mk (J.subschemeι ≫ W'.hom)
  let s_over : Z₀ ⟶ Dhat := Over.homMk g.zeroSection hs_w
  let πC := (Ic.comapIso Ic.blowUpπ).hom ≫ pullback.snd Ic.blowUpπ Ic.subschemeι
  let πZ := πC ≫ eZ.hom
  let : ModObj (T).X D' := actD
  refine ⟨hs_w, hmodS, hC, hE, ?_⟩
  have h1 := @projectiveCompletion_weight_of_reesQuot S (T).X _ _ Z₀ Dhat D' g.exceptionalAction actD
      s_over hs_cl eD hmodD_e I.subschemeι.conormal.obj hC hE hmodS eHat πZ hp hsπ
  have h2 := h1 _ _ hEpiRees iso hReesSerre
  have h3 := h2 hN_rees eM
  have h4 := h3 hbase linB.pullbackIso.hom linE.pullbackIso.hom χℂ[-1]
  exact h4 hInclLin hLinN hLinO

end HodgeAtoms
