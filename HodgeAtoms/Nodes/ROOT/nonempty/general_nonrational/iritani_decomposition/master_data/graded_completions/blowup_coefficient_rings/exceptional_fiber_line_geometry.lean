module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import Mathlib.Algebra.Field.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.RingTheory.Nagata
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.RingTheory.Nakayama
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_conormal_pullback_nonzero_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_quotient_split_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.epi_projective_map_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import StacksFrontier.AlgebraicGeometry.Perfect.Coherator.FlatPushforwardCoherator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_quotient_projective_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_projective_line_dual_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_dual_free_rank_two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Degree

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe v

set_option quotPrecheck false

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The conormal fibre at a point of a closed immersion is nonzero when the coheight jumps
by `r ≥ 1`: the kernel `J` of the stalk map is not contained in `𝔪 • J`, where `𝔪` is the
maximal ideal of the ambient local ring. This is the stalk form of the nonvanishing of
`J / 𝔪J`, the fibre of the conormal sheaf (identified with the pullback of the ideal sheaf
by `Scheme.Hom.conormalObjIsoPullbackKer`). -/
theorem exceptionalFiberConormalFibreNonvanishing
    {Z X : Scheme} (j : Z ⟶ X) [IsClosedImmersion j] [IsLocallyNoetherian X]
    (ξ : Z) (m r : ℕ) (hr : 1 ≤ r)
    (hξ : (m : ℕ∞) = Order.coheight ξ)
    (hx : ((m + r : ℕ) : ℕ∞) = Order.coheight (j ξ)) :
    ∃ a : X.presheaf.stalk (j ξ),
      a ∈ RingHom.ker (j.stalkMap ξ).hom ∧
      a ∉ IsLocalRing.maximalIdeal (X.presheaf.stalk (j ξ)) •
        RingHom.ker (j.stalkMap ξ).hom := by
  have hsurj : Function.Surjective (j.stalkMap ξ).hom :=
    Scheme.Hom.stalkMap_surjective j ξ
  have hJne : RingHom.ker (j.stalkMap ξ).hom ≠ ⊥ := by
    intro hker
    have hinj : Function.Injective (j.stalkMap ξ).hom :=
      (RingHom.injective_iff_ker_eq_bot _).mpr hker
    have hdim := ringKrullDim_eq_of_ringEquiv
      (RingEquiv.ofBijective (j.stalkMap ξ).hom ⟨hinj, hsurj⟩)
    rw [ringKrullDim_stalk_eq_coheight (j ξ), ringKrullDim_stalk_eq_coheight ξ,
      ← hx, ← hξ] at hdim
    have hnat : ((m + r : ℕ) : ℕ∞) = (m : ℕ∞) := WithBot.coe_eq_coe.mp hdim
    have hlt : (m : ℕ∞) < ((m + r : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : m < m + r)
    exact absurd hnat (ne_of_gt hlt)
  have hnotle : ¬ RingHom.ker (j.stalkMap ξ).hom ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk (j ξ)) •
        RingHom.ker (j.stalkMap ξ).hom := by
    intro hle
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson
      (IsLocalRing.maximalIdeal (X.presheaf.stalk (j ξ)))
      (RingHom.ker (j.stalkMap ξ).hom)
      (Ideal.fg_of_isNoetherianRing _) hle
      (le_of_eq (IsLocalRing.ringJacobson_eq_maximalIdeal _).symm)
    exact hJne hbot
  by_contra hcon
  push Not at hcon
  exact hnotle hcon

set_option backward.isDefEq.respectTransparency.types false in
/-- The exceptional divisor of the degeneration blowup contains a line over a `K`-point `z`
of the center: a closed immersion of `ℙ¹_K` factoring through the exceptional divisor and
lying over `(z, 0)`. This is the immersion part of `exceptionalFiberLineGeometry`, without
the degree assertion. -/
theorem exceptionalFiberLineImmersion
    {K : Type} [Field K] [IsAlgClosed K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 1 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    ∃ (z : S[K] ⟶ I.subscheme)
      (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp)
      (fD : (Pline[S[K]]).left ⟶ C[X,I].exceptionalDivisor.subscheme),
        IsClosedImmersion f ∧
        fD ≫ C[X,I].exceptionalDivisor.subschemeι = f ∧
        f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left =
          ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι ∧
        f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left =
          ProjectiveSpace.toBase (Fin 2) S[K] ≫
            (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left := by
  -- Choose a `K`-point `z` of the center `Z`.
  haveI : Nonempty I.subscheme := inferInstance
  obtain ⟨z, hz, -⟩ := IsLocallyClosed.exists_rationalPoint_mem isOpen_univ.isLocallyClosed
    (I.subschemeι ≫ X.hom) ⟨Classical.arbitrary I.subscheme, Set.mem_univ _⟩
  have hz' : z ≫ I.subschemeι ≫ X.hom = 𝟙 S[K] := by
    simpa only [Category.assoc] using hz
  haveI : IsClosedImmersion z := Scheme.Hom.isClosedImmersion_of_comp_eq_id z hz'
  -- At `ξ = z(closedPoint K)`, the coheight jump gives a stalk witness outside `𝔪J`.
  set ξ : I.subscheme := z (IsLocalRing.closedPoint K) with hξdef
  obtain ⟨m, hmξ, hmx⟩ := hcodim ξ
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨a, haJ, ha𝔪⟩ :=
    exceptionalFiberConormalFibreNonvanishing I.subschemeι ξ m r hr hmξ hmx
  obtain ⟨s0, hs0⟩ := exceptionalFiberConormalPullbackNonzeroSection I.subschemeι z ⟨a, haJ, ha𝔪⟩
  -- The pullback of the conormal sheaf is quasicoherent, and `20432` gives a split epi
  -- from it plus the trivial summand onto the dual free rank-two sheaf `D'` on `Spec K`.
  haveI : (Scheme.Hom.conormal I.subschemeι).obj.IsQuasicoherent := g.conormalQC
  haveI : ((Scheme.Modules.pullback z).obj (Scheme.Hom.conormal I.subschemeι).obj).IsQuasicoherent :=
    inferInstance
  set D' : (S[K]).Modules :=
    (ihom (SheafOfModules.free
      (R := TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf) (Fin 2))).obj
      (𝟙_ (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))) with hD'def
  haveI : D'.IsQuasicoherent := inferInstance
  obtain ⟨φ0, ⟨hsp0⟩⟩ := exceptionalFiberQuotientSplitEpi
    ((Scheme.Modules.pullback z).obj (Scheme.Hom.conormal I.subschemeι).obj) ⟨s0, hs0⟩
  have hφ0epi : Epi φ0 := ⟨fun {Z} g h hgh => by
    have h2 := congrArg (fun k => hsp0.section_ ≫ k) hgh
    simpa only [← Category.assoc, hsp0.id, Category.id_comp] using h2⟩
  -- Transport along pullback: `z*F ↠ D'`, epi.
  letI : HasFiniteBiproducts I.subscheme.Modules := inferInstance
  letI : HasFiniteBiproducts (S[K]).Modules := inferInstance
  letI : HasBinaryBiproducts I.subscheme.Modules :=
    hasBinaryBiproducts_of_finite_biproducts _
  letI : HasBinaryBiproducts (S[K]).Modules :=
    hasBinaryBiproducts_of_finite_biproducts _
  letI : HasBinaryBiproduct (Scheme.Hom.conormal I.subschemeι).obj
      (𝟙_ I.subscheme.Modules) :=
    HasBinaryBiproducts.has_binary_biproduct _ _
  letI : HasBinaryBiproduct ((Scheme.Modules.pullback z).obj (Scheme.Hom.conormal I.subschemeι).obj)
      ((Scheme.Modules.pullback z).obj (𝟙_ I.subscheme.Modules)) :=
    HasBinaryBiproducts.has_binary_biproduct _ _
  letI : HasBinaryBiproduct ((Scheme.Modules.pullback z).obj (Scheme.Hom.conormal I.subschemeι).obj)
      (𝟙_ (S[K]).Modules) :=
    HasBinaryBiproducts.has_binary_biproduct _ _
  set F : I.subscheme.Modules :=
    biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj
      (𝟙_ I.subscheme.Modules) with hFdef
  haveI : F.IsQuasicoherent := g.sumQC
  haveI : ((Scheme.Modules.pullback z).obj F).IsQuasicoherent := inferInstance
  haveI : (Scheme.Modules.pullback z).Additive := Stacks.AlgebraicGeometry.pullback_additive z
  -- Manual biproduct comparison for pullback (no preserves-biproducts instance for
  -- general pullback): `z*F ≅ z*conormal ⊞ z*𝒪_Z`.
  have hisoBip : (Scheme.Modules.pullback z).obj F ≅
      biprod ((Scheme.Modules.pullback z).obj (Scheme.Hom.conormal I.subschemeι).obj)
        ((Scheme.Modules.pullback z).obj (𝟙_ I.subscheme.Modules)) :=
    ⟨biprod.lift ((Scheme.Modules.pullback z).map biprod.fst)
        ((Scheme.Modules.pullback z).map biprod.snd),
      biprod.desc ((Scheme.Modules.pullback z).map biprod.inl)
        ((Scheme.Modules.pullback z).map biprod.inr),
      by
        simp only [biprod.lift_desc, ← Functor.map_comp, ← Functor.Additive.map_add]
        have hid : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 F := by
          apply biprod.hom_ext' <;> simp only [← Category.assoc, Preadditive.comp_add,
            biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
            Category.id_comp, Category.comp_id, zero_comp,
            comp_zero, add_zero, zero_add] <;> rw [Category.comp_id]
        rw [hid]
        exact (Scheme.Modules.pullback z).map_id F,
      by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← Functor.map_comp]⟩
  set φ : (Scheme.Modules.pullback z).obj F ⟶ D' :=
    hisoBip.hom ≫
      biprod.map (𝟙 _) (Scheme.Modules.pullbackObjUnitIso z).hom ≫ φ0 with hφdef
  haveI : Epi φ := by
    rw [hφdef]
    apply epi_comp'
    · exact IsIso.epi_of_iso _
    · apply epi_comp'
      · infer_instance
      · exact hφ0epi
  set φid : (Scheme.Modules.pullback (𝟙 S[K])).obj ((Scheme.Modules.pullback z).obj F) ⟶ D' :=
    (Scheme.Modules.pullbackId S[K]).hom.app _ ≫ φ with hφiddef
  haveI : Epi φid := epi_comp' (IsIso.epi_of_iso _) inferInstance
  -- The three projective-bundle maps: `ℙ¹_K → ℙ(D') → ℙ(z*F) → ℙ(F)`.
  set a1 : (Pline[S[K]]).left ⟶ D'.projectiveBundle :=
    (canonicalProjectiveSpaceBundleComparison (Fin 2) S[K]).hom.left with ha1def
  haveI : IsIso a1 := by
    rw [ha1def]
    exact (Over.forget S[K]).map_isIso
      (canonicalProjectiveSpaceBundleComparison (Fin 2) S[K]).hom
  haveI : IsClosedImmersion a1 := by
    exact Scheme.Hom.isClosedImmersion_of_comp_eq_id a1 (asIso a1).hom_inv_id
  set a2 := Scheme.Modules.projectiveBundleMap (𝟙 S[K]) ((Scheme.Modules.pullback z).obj F) D' φid with ha2def
  haveI : IsClosedImmersion a2 :=
    Scheme.Modules.projectiveBundleMap_id_isClosedImmersion_of_epi _ _ φid
  set a3 : ((Scheme.Modules.pullback z).obj F).projectiveBundle ⟶ F.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap z F ((Scheme.Modules.pullback z).obj F) (𝟙 _) with ha3def
  have hpb3 : IsPullback a3 ((Scheme.Modules.pullback z).obj F).projectiveBundleπ
      F.projectiveBundleπ z :=
    HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback z F _ (Iso.refl _)
  haveI : IsClosedImmersion a3 := by
    have h1 : a3 = hpb3.isoPullback.hom ≫ pullback.fst F.projectiveBundleπ z :=
      hpb3.isoPullback_hom_fst.symm
    rw [h1]
    infer_instance
  haveI : IsClosedImmersion (a1 ≫ a2 ≫ a3) := by infer_instance
  -- Compose into the exceptional divisor and then into the blowup.
  set fD : (Pline[S[K]]).left ⟶ C[X,I].exceptionalDivisor.subscheme :=
    (a1 ≫ a2 ≫ a3) ≫ g.deformationExceptional.inv with hfDdef
  set f : (Pline[S[K]]).left ⟶ C[X,I].blowUp :=
    fD ≫ C[X,I].exceptionalDivisor.subschemeι with hfdef
  haveI : IsClosedImmersion fD := by rw [hfDdef]; infer_instance
  haveI : IsClosedImmersion f := by rw [hfdef]; infer_instance
  -- The exceptional square: inclusion followed by blowdown equals projection
  -- followed by the center inclusion.
  have hsq : C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ =
      (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫ C[X,I].subschemeι := by
    rw [masterExceptionalProj_left]
    calc C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ
        = ((C[X,I].comapIso C[X,I].blowUpπ).hom ≫
            pullback.fst C[X,I].blowUpπ C[X,I].subschemeι) ≫ C[X,I].blowUpπ :=
          congrArg (· ≫ C[X,I].blowUpπ)
            (Scheme.IdealSheafData.comapIso_hom_fst C[X,I] C[X,I].blowUpπ).symm
      _ = (C[X,I].comapIso C[X,I].blowUpπ).hom ≫
            pullback.snd C[X,I].blowUpπ C[X,I].subschemeι ≫ C[X,I].subschemeι := by
          rw [Category.assoc, pullback.condition]
      _ = ((C[X,I].comapIso C[X,I].blowUpπ).hom ≫
            pullback.snd C[X,I].blowUpπ C[X,I].subschemeι) ≫ C[X,I].subschemeι := by
          rw [← Category.assoc]
  have hsqw : ∀ {W : Scheme} (w : (X ⊗ Pline[S[K]]).left ⟶ W),
      C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫ w =
        (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫ C[X,I].subschemeι ≫ w := by
    intro W w
    rw [← Category.assoc, ← Category.assoc, hsq]
  -- The slice projections for the center inclusion.
  have hslice1 : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)))).left ≫
      (fst X Pline[S[K]]).left = 𝟙 X.left :=
    congrArg (fun f => f.left)
      (CartesianMonoidalCategory.lift_fst (𝟙 X)
        (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2))))
  have hslice2 : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)))).left ≫
      (snd X Pline[S[K]]).left =
      X.hom ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left :=
    congrArg (fun f => f.left)
      (CartesianMonoidalCategory.lift_snd (𝟙 X)
        (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2))))
  have hCfst : C[X,I].subschemeι ≫ (fst X Pline[S[K]]).left =
      g.centerIso.hom ≫ I.subschemeι := by
    calc C[X,I].subschemeι ≫ (fst X Pline[S[K]]).left
        = (g.centerIso.hom ≫ I.subschemeι ≫
            (CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)))).left) ≫
          (fst X Pline[S[K]]).left := by rw [g.centerIso_over]
      _ = g.centerIso.hom ≫ I.subschemeι := by
          simp only [Category.assoc, hslice1, Category.comp_id]
  have hCsnd : C[X,I].subschemeι ≫ (snd X Pline[S[K]]).left =
      g.centerIso.hom ≫ I.subschemeι ≫ X.hom ≫
        (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left := by
    calc C[X,I].subschemeι ≫ (snd X Pline[S[K]]).left
        = (g.centerIso.hom ≫ I.subschemeι ≫
            (CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)))).left) ≫
          (snd X Pline[S[K]]).left := by rw [g.centerIso_over]
      _ = g.centerIso.hom ≫ I.subschemeι ≫ X.hom ≫
            (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left := by
          simp only [Category.assoc, hslice2]
  -- Projections of the bundle maps.
  have ha1π : a1 ≫ D'.projectiveBundleπ = ProjectiveSpace.toBase (Fin 2) S[K] := by
    rw [ha1def]
    exact (canonicalProjectiveSpaceBundleComparison (Fin 2) S[K]).hom.w
  have ha2π : a2 ≫ ((Scheme.Modules.pullback z).obj F).projectiveBundleπ =
      D'.projectiveBundleπ ≫ 𝟙 S[K] := by
    let hle (U : (S[K]).affineOpens) : (U : (S[K]).Opens) ≤
        (𝟙 S[K] : S[K] ⟶ S[K]) ⁻¹ᵁ (U : (S[K]).Opens) := le_rfl
    let ρ (U : (S[K]).affineOpens) : Γ(S[K], (U : (S[K]).Opens)) ⟶
        Γ(S[K], (U : (S[K]).Opens)) :=
      (𝟙 S[K] : S[K] ⟶ S[K]).appLE U U (hle U)
    have hg : ((Scheme.Modules.projectiveBundleMap (𝟙 S[K])
          ((Scheme.Modules.pullback z).obj F) D' φid) ≫
        ((Scheme.Modules.pullback z).obj F).projectiveBundleπ =
          D'.projectiveBundleπ ≫ 𝟙 S[K]) ∧
        ∀ U : (S[K]).affineOpens,
          ∃ (m : Γ(((Scheme.Modules.pullback z).obj F), (U : (S[K]).Opens)) →ₛₗ[(ρ U).hom]
              Γ(D', (U : (S[K]).Opens)))
            (hs : Submodule.span (Γ(S[K], (U : (S[K]).Opens))) (Set.range m) = ⊤),
            colimit.ι (projectiveBundleGluingData D').functor U ≫
                Scheme.Modules.projectiveBundleMap (𝟙 S[K])
                  ((Scheme.Modules.pullback z).obj F) D' φid =
              affineProjectiveBundle.mapHom (ρ U) m hs ≫
                colimit.ι (projectiveBundleGluingData
                  ((Scheme.Modules.pullback z).obj F)).functor U := by
      dsimp only [Scheme.Modules.projectiveBundleMap]
      generalize_proofs (config := { maxDepth := 0 }) _ _ _ _ hex
      have h := Classical.choose_spec hex
      exact ⟨h.1, fun U => ⟨_, h.2 U U (hle U)⟩⟩
    exact hg.1
  have hinvπ : g.deformationExceptional.inv ≫
        (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left =
      F.projectiveBundleπ ≫ g.centerIso.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, g.deformationExceptional_over, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hfDπ : fD ≫ (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left =
      ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ g.centerIso.inv := by
    have hlinew : ∀ {W : Scheme} (w : I.subscheme ⟶ W),
        a1 ≫ a2 ≫ a3 ≫ F.projectiveBundleπ ≫ w =
          ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ w := by
      intro W w
      have ha3w : a3 ≫ F.projectiveBundleπ ≫ w =
          ((Scheme.Modules.pullback z).obj F).projectiveBundleπ ≫ z ≫ w := by
        rw [← Category.assoc, hpb3.w, Category.assoc]
      have ha2w : a2 ≫ ((Scheme.Modules.pullback z).obj F).projectiveBundleπ ≫ (z ≫ w) =
          D'.projectiveBundleπ ≫ (z ≫ w) := by
        rw [← Category.assoc, ha2π, Category.assoc, Category.id_comp]
      have ha1w : a1 ≫ D'.projectiveBundleπ ≫ (z ≫ w) =
          ProjectiveSpace.toBase (Fin 2) S[K] ≫ (z ≫ w) := by
        rw [← Category.assoc, ha1π]
      simp only [Category.assoc, ha3w, ha2w, ha1w]
    calc fD ≫ (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left
        = ((a1 ≫ a2 ≫ a3) ≫ g.deformationExceptional.inv) ≫
            (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left := by rw [hfDdef]
      _ = (a1 ≫ a2 ≫ a3) ≫ F.projectiveBundleπ ≫ g.centerIso.inv := by
          simp only [Category.assoc, hinvπ]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ g.centerIso.inv := by
          simp only [Category.assoc, hlinew]
  have hfDπw : ∀ {W : Scheme} (w : C[X,I].subscheme ⟶ W),
      fD ≫ (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫ w =
        ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ g.centerIso.inv ≫ w := by
    intro W w
    rw [← Category.assoc, hfDπ, Category.assoc, Category.assoc]
  have hz'' : z ≫ I.subschemeι ≫ X.hom ≫
        (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left =
      (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left := by
    rw [← Category.assoc z I.subschemeι (X.hom ≫
      (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left),
      ← Category.assoc (z ≫ I.subschemeι) X.hom
        (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left,
      Category.assoc z I.subschemeι X.hom, hz', Category.id_comp]
  refine ⟨z, f, fD, inferInstance, rfl, ?_, ?_⟩
  · calc f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left
        = fD ≫ (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
            C[X,I].subschemeι ≫ (fst X Pline[S[K]]).left := by
          simp only [Category.assoc, hfdef, hsqw]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ g.centerIso.inv ≫
            C[X,I].subschemeι ≫ (fst X Pline[S[K]]).left := by
          simp only [Category.assoc, hfDπw]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι := by
          simp only [Category.assoc, hCfst,
            ← Category.assoc g.centerIso.inv g.centerIso.hom I.subschemeι,
            Iso.inv_hom_id, Category.id_comp]
  · calc f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left
        = fD ≫ (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
            C[X,I].subschemeι ≫ (snd X Pline[S[K]]).left := by
          simp only [Category.assoc, hfdef, hsqw]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ g.centerIso.inv ≫
            C[X,I].subschemeι ≫ (snd X Pline[S[K]]).left := by
          simp only [Category.assoc, hfDπw]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫
            (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left := by
          simp only [Category.assoc, hCsnd,
            ← Category.assoc g.centerIso.inv g.centerIso.hom
              (I.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left),
            Iso.inv_hom_id, Category.id_comp, hz'']

set_option backward.isDefEq.respectTransparency.types false in
/-- Over an algebraically closed field, the exceptional divisor of the degeneration blowup
contains a line in the fiber over a `K`-point `z` of the center: a closed immersion of `ℙ¹_K`
that lies over `(z, 0)` and has degree `-1` against the dual of the exceptional ideal sheaf. -/
@[blueprint "exceptional_fiber_line_geometry"]
theorem exceptionalFiberLineGeometry
    {K : Type} [Field K] [IsAlgClosed K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 1 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    let hn : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left :=
      Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S[K])
    letI : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left := hn
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pr1 := (fst X Pline[S[K]]).left
    let hpr1 : IsProper pr1 := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let hphi : IsProper C[X,I].blowUpπ := by
      let _ := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := C[X,I].blowUpπ ≫ XP1.hom
    let hw : IsProper w := inferInstance
    letI : IsProper w := hw
    ∃ (z : S[K] ⟶ I.subscheme)
      (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp)
      (fD : (Pline[S[K]]).left ⟶ C[X,I].exceptionalDivisor.subscheme),
        IsClosedImmersion f ∧
        fD ≫ C[X,I].exceptionalDivisor.subschemeι = f ∧
        f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left =
          ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι ∧
        f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left =
          ProjectiveSpace.toBase (Fin 2) S[K] ≫
            (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left ∧
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
          w g.deformationCartier.toInvertibleSheaf.dual
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
            w f) = -1 := by
  intro hn XP1 pr1 hpr1 hXP1 hphi w hw
  haveI : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left := hn
  haveI : IsProper w := hw
  -- Choose a `K`-point `z` of the center `Z`.
  haveI : Nonempty I.subscheme := inferInstance
  obtain ⟨z, hz, -⟩ := IsLocallyClosed.exists_rationalPoint_mem isOpen_univ.isLocallyClosed
    (I.subschemeι ≫ X.hom) ⟨Classical.arbitrary I.subscheme, Set.mem_univ _⟩
  have hz' : z ≫ I.subschemeι ≫ X.hom = 𝟙 S[K] := by
    simpa only [Category.assoc] using hz
  haveI : IsClosedImmersion z := Scheme.Hom.isClosedImmersion_of_comp_eq_id z hz'
  -- At `ξ = z(closedPoint K)`, the coheight jump gives a stalk witness outside `𝔪J`.
  set ξ : I.subscheme := z (IsLocalRing.closedPoint K) with hξdef
  obtain ⟨m, hmξ, hmx⟩ := hcodim ξ
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨a, haJ, ha𝔪⟩ :=
    exceptionalFiberConormalFibreNonvanishing I.subschemeι ξ m r hr hmξ hmx
  obtain ⟨s0, hs0⟩ := exceptionalFiberConormalPullbackNonzeroSection I.subschemeι z ⟨a, haJ, ha𝔪⟩
  -- The pullback of the conormal sheaf is quasicoherent, and `20432` gives a split epi
  -- from it plus the trivial summand onto the dual free rank-two sheaf `D'` on `Spec K`.
  haveI : (Scheme.Hom.conormal I.subschemeι).obj.IsQuasicoherent := g.conormalQC
  haveI : ((Scheme.Modules.pullback z).obj (Scheme.Hom.conormal I.subschemeι).obj).IsQuasicoherent :=
    inferInstance
  set D' : (S[K]).Modules :=
    (ihom (SheafOfModules.free
      (R := TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf) (Fin 2))).obj
      (𝟙_ (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))) with hD'def
  haveI : D'.IsQuasicoherent := inferInstance
  obtain ⟨φ0, ⟨hsp0⟩⟩ := exceptionalFiberQuotientSplitEpi
    ((Scheme.Modules.pullback z).obj (Scheme.Hom.conormal I.subschemeι).obj) ⟨s0, hs0⟩
  have hφ0epi : Epi φ0 := ⟨fun {Z} g h hgh => by
    have h2 := congrArg (fun k => hsp0.section_ ≫ k) hgh
    simpa only [← Category.assoc, hsp0.id, Category.id_comp] using h2⟩
  -- Transport along pullback: `z*F ↠ D'`, epi.
  letI : HasFiniteBiproducts I.subscheme.Modules := inferInstance
  letI : HasFiniteBiproducts (S[K]).Modules := inferInstance
  letI : HasBinaryBiproducts I.subscheme.Modules :=
    hasBinaryBiproducts_of_finite_biproducts _
  letI : HasBinaryBiproducts (S[K]).Modules :=
    hasBinaryBiproducts_of_finite_biproducts _
  letI : HasBinaryBiproduct (Scheme.Hom.conormal I.subschemeι).obj
      (𝟙_ I.subscheme.Modules) :=
    HasBinaryBiproducts.has_binary_biproduct _ _
  letI : HasBinaryBiproduct ((Scheme.Modules.pullback z).obj (Scheme.Hom.conormal I.subschemeι).obj)
      ((Scheme.Modules.pullback z).obj (𝟙_ I.subscheme.Modules)) :=
    HasBinaryBiproducts.has_binary_biproduct _ _
  letI : HasBinaryBiproduct ((Scheme.Modules.pullback z).obj (Scheme.Hom.conormal I.subschemeι).obj)
      (𝟙_ (S[K]).Modules) :=
    HasBinaryBiproducts.has_binary_biproduct _ _
  set F : I.subscheme.Modules :=
    biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj
      (𝟙_ I.subscheme.Modules) with hFdef
  haveI : F.IsQuasicoherent := g.sumQC
  haveI : ((Scheme.Modules.pullback z).obj F).IsQuasicoherent := inferInstance
  haveI : (Scheme.Modules.pullback z).Additive := Stacks.AlgebraicGeometry.pullback_additive z
  -- Manual biproduct comparison for pullback (no preserves-biproducts instance for
  -- general pullback): `z*F ≅ z*conormal ⊞ z*𝒪_Z`.
  have hisoBip : (Scheme.Modules.pullback z).obj F ≅
      biprod ((Scheme.Modules.pullback z).obj (Scheme.Hom.conormal I.subschemeι).obj)
        ((Scheme.Modules.pullback z).obj (𝟙_ I.subscheme.Modules)) :=
    ⟨biprod.lift ((Scheme.Modules.pullback z).map biprod.fst)
        ((Scheme.Modules.pullback z).map biprod.snd),
      biprod.desc ((Scheme.Modules.pullback z).map biprod.inl)
        ((Scheme.Modules.pullback z).map biprod.inr),
      by
        simp only [biprod.lift_desc, ← Functor.map_comp, ← Functor.Additive.map_add]
        have hid : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 F := by
          apply biprod.hom_ext' <;> simp only [← Category.assoc, Preadditive.comp_add,
            biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
            Category.id_comp, Category.comp_id, zero_comp,
            comp_zero, add_zero, zero_add] <;> rw [Category.comp_id]
        rw [hid]
        exact (Scheme.Modules.pullback z).map_id F,
      by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← Functor.map_comp]⟩
  set φ : (Scheme.Modules.pullback z).obj F ⟶ D' :=
    hisoBip.hom ≫
      biprod.map (𝟙 _) (Scheme.Modules.pullbackObjUnitIso z).hom ≫ φ0 with hφdef
  have hφepi : Epi φ := by
    rw [hφdef]
    apply epi_comp'
    · exact IsIso.epi_of_iso _
    · apply epi_comp'
      · infer_instance
      · exact hφ0epi
  haveI : Epi φ := hφepi
  -- The three projective-bundle maps: `ℙ¹_K → ℙ(D') → ℙ(z*F) → ℙ(F)`.
  set A := canonicalProjectiveSpaceBundleComparison (Fin 2) S[K] with hAdef
  set a1 : (Pline[S[K]]).left ⟶ D'.projectiveBundle := A.hom.left with ha1def
  haveI : IsIso a1 := by
    rw [ha1def]
    exact (Over.forget S[K]).map_isIso A.hom
  haveI : IsClosedImmersion a1 := by
    exact Scheme.Hom.isClosedImmersion_of_comp_eq_id a1 (asIso a1).hom_inv_id
  obtain ⟨a2, hci2, ha2π, ⟨i2⟩⟩ := @exceptionalFiberQuotientProjectiveMap _
    ⟨(Scheme.Modules.pullback z).obj F, inferInstance⟩ ⟨D', inferInstance⟩ φ hφepi
  haveI : IsClosedImmersion a2 := hci2
  set a3 : ((Scheme.Modules.pullback z).obj F).projectiveBundle ⟶ F.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap z F ((Scheme.Modules.pullback z).obj F) (𝟙 _) with ha3def
  have hpb3 : IsPullback a3 ((Scheme.Modules.pullback z).obj F).projectiveBundleπ
      F.projectiveBundleπ z :=
    HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback z F _ (Iso.refl _)
  haveI : IsClosedImmersion a3 := by
    have h1 : a3 = hpb3.isoPullback.hom ≫ pullback.fst F.projectiveBundleπ z :=
      hpb3.isoPullback_hom_fst.symm
    rw [h1]
    infer_instance
  haveI : IsClosedImmersion (a1 ≫ a2 ≫ a3) := by infer_instance
  -- Compose into the exceptional divisor and then into the blowup.
  set fD : (Pline[S[K]]).left ⟶ C[X,I].exceptionalDivisor.subscheme :=
    (a1 ≫ a2 ≫ a3) ≫ g.deformationExceptional.inv with hfDdef
  set f : (Pline[S[K]]).left ⟶ C[X,I].blowUp :=
    fD ≫ C[X,I].exceptionalDivisor.subschemeι with hfdef
  haveI : IsClosedImmersion fD := by rw [hfDdef]; infer_instance
  haveI : IsClosedImmersion f := by rw [hfdef]; infer_instance
  -- Line-bundle class of `f*𝒪(−D̂)`: identification with the pullback of `𝒪(1)` along `a1`.
  have hi3 : (InvertibleSheaf.pullback a3).obj
        (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, g.sumQC⟩) ≅
      HodgeAtoms.Stack.schemeTautologicalO1
        ⟨(Scheme.Modules.pullback z).obj F, inferInstance⟩ :=
    HodgeAtoms.Stack.schemeTautologicalO1BaseChange z ⟨F, g.sumQC⟩
      ⟨(Scheme.Modules.pullback z).obj F, inferInstance⟩ (Iso.refl _)
  have hci3 : LineBundleClass.mk ((InvertibleSheaf.pullback a3).obj
        (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, g.sumQC⟩)) =
      LineBundleClass.mk (HodgeAtoms.Stack.schemeTautologicalO1
        ⟨(Scheme.Modules.pullback z).obj F, inferInstance⟩) :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible _).ι.mapIso hi3⟩
  have hci2' : LineBundleClass.mk ((InvertibleSheaf.pullback a2).obj
        (HodgeAtoms.Stack.schemeTautologicalO1
          ⟨(Scheme.Modules.pullback z).obj F, inferInstance⟩)) =
      LineBundleClass.mk (HodgeAtoms.Stack.schemeTautologicalO1 ⟨D', inferInstance⟩) :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible _).ι.mapIso i2⟩
  have hdef : LineBundleClass.mk ((InvertibleSheaf.pullback
        C[X,I].exceptionalDivisor.subschemeι).obj
        g.deformationCartier.toInvertibleSheaf) =
      LineBundleClass.mk ((InvertibleSheaf.pullback g.deformationExceptional.hom).obj
        (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, g.sumQC⟩)) :=
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(SheafOfModules.isInvertible _).ι.mapIso g.deformationTautologicalIso.symm⟩
  have hclass : LineBundleClass.pullback f
        (LineBundleClass.mk g.deformationCartier.toInvertibleSheaf) =
      LineBundleClass.pullback a1 (LineBundleClass.mk
        (HodgeAtoms.Stack.schemeTautologicalO1 ⟨D', inferInstance⟩)) := by
    have hfdhom : fD ≫ g.deformationExceptional.hom = a1 ≫ a2 ≫ a3 := by
      rw [hfDdef, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc LineBundleClass.pullback f
          (LineBundleClass.mk g.deformationCartier.toInvertibleSheaf)
        = LineBundleClass.pullback fD (LineBundleClass.pullback
            C[X,I].exceptionalDivisor.subschemeι
            (LineBundleClass.mk g.deformationCartier.toInvertibleSheaf)) := by
          rw [LineBundleClass.pullback_comp, hfdef]
      _ = LineBundleClass.pullback fD (LineBundleClass.mk
            ((InvertibleSheaf.pullback g.deformationExceptional.hom).obj
              (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, g.sumQC⟩))) := by
          rw [LineBundleClass.pullback_mk, hdef]
      _ = LineBundleClass.pullback (fD ≫ g.deformationExceptional.hom)
            (LineBundleClass.mk (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, g.sumQC⟩)) := by
          rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
      _ = LineBundleClass.pullback (a1 ≫ a2 ≫ a3)
            (LineBundleClass.mk (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, g.sumQC⟩)) := by
          rw [hfdhom]
      _ = LineBundleClass.pullback a1 (LineBundleClass.pullback a2
            (LineBundleClass.pullback a3 (LineBundleClass.mk
              (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, g.sumQC⟩)))) := by
          rw [← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp]
      _ = LineBundleClass.pullback a1 (LineBundleClass.pullback a2
            (LineBundleClass.mk
              (HodgeAtoms.Stack.schemeTautologicalO1
                ⟨(Scheme.Modules.pullback z).obj F, inferInstance⟩))) := by
          rw [LineBundleClass.pullback_mk, hci3]
      _ = LineBundleClass.pullback a1 (LineBundleClass.mk
            (HodgeAtoms.Stack.schemeTautologicalO1 ⟨D', inferInstance⟩)) := by
          rw [LineBundleClass.pullback_mk, hci2']
  -- The exceptional square: inclusion followed by blowdown equals projection
  -- followed by the center inclusion.
  have hsq : C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ =
      (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫ C[X,I].subschemeι := by
    rw [masterExceptionalProj_left]
    calc C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ
        = ((C[X,I].comapIso C[X,I].blowUpπ).hom ≫
            pullback.fst C[X,I].blowUpπ C[X,I].subschemeι) ≫ C[X,I].blowUpπ :=
          congrArg (· ≫ C[X,I].blowUpπ)
            (Scheme.IdealSheafData.comapIso_hom_fst C[X,I] C[X,I].blowUpπ).symm
      _ = (C[X,I].comapIso C[X,I].blowUpπ).hom ≫
            pullback.snd C[X,I].blowUpπ C[X,I].subschemeι ≫ C[X,I].subschemeι := by
          rw [Category.assoc, pullback.condition]
      _ = ((C[X,I].comapIso C[X,I].blowUpπ).hom ≫
            pullback.snd C[X,I].blowUpπ C[X,I].subschemeι) ≫ C[X,I].subschemeι := by
          rw [← Category.assoc]
  have hsqw : ∀ {W : Scheme} (w : (X ⊗ Pline[S[K]]).left ⟶ W),
      C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫ w =
        (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫ C[X,I].subschemeι ≫ w := by
    intro W w
    rw [← Category.assoc, ← Category.assoc, hsq]
  -- The slice projections for the center inclusion.
  have hslice1 : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)))).left ≫
      (fst X Pline[S[K]]).left = 𝟙 X.left :=
    congrArg (fun f => f.left)
      (CartesianMonoidalCategory.lift_fst (𝟙 X)
        (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2))))
  have hslice2 : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)))).left ≫
      (snd X Pline[S[K]]).left =
      X.hom ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left :=
    congrArg (fun f => f.left)
      (CartesianMonoidalCategory.lift_snd (𝟙 X)
        (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2))))
  have hCfst : C[X,I].subschemeι ≫ (fst X Pline[S[K]]).left =
      g.centerIso.hom ≫ I.subschemeι := by
    calc C[X,I].subschemeι ≫ (fst X Pline[S[K]]).left
        = (g.centerIso.hom ≫ I.subschemeι ≫
            (CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)))).left) ≫
          (fst X Pline[S[K]]).left := by rw [g.centerIso_over]
      _ = g.centerIso.hom ≫ I.subschemeι := by
          simp only [Category.assoc, hslice1, Category.comp_id]
  have hCsnd : C[X,I].subschemeι ≫ (snd X Pline[S[K]]).left =
      g.centerIso.hom ≫ I.subschemeι ≫ X.hom ≫
        (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left := by
    calc C[X,I].subschemeι ≫ (snd X Pline[S[K]]).left
        = (g.centerIso.hom ≫ I.subschemeι ≫
            (CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)))).left) ≫
          (snd X Pline[S[K]]).left := by rw [g.centerIso_over]
      _ = g.centerIso.hom ≫ I.subschemeι ≫ X.hom ≫
            (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left := by
          simp only [Category.assoc, hslice2]
  -- Projections of the bundle maps.
  have ha1π : a1 ≫ D'.projectiveBundleπ = ProjectiveSpace.toBase (Fin 2) S[K] := by
    rw [ha1def]
    exact A.hom.w
  have hinvπ : g.deformationExceptional.inv ≫
        (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left =
      F.projectiveBundleπ ≫ g.centerIso.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, g.deformationExceptional_over, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hfDπ : fD ≫ (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left =
      ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ g.centerIso.inv := by
    have hlinew : ∀ {W : Scheme} (w : I.subscheme ⟶ W),
        a1 ≫ a2 ≫ a3 ≫ F.projectiveBundleπ ≫ w =
          ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ w := by
      intro W w
      have ha3w : a3 ≫ F.projectiveBundleπ ≫ w =
          ((Scheme.Modules.pullback z).obj F).projectiveBundleπ ≫ z ≫ w := by
        rw [← Category.assoc, hpb3.w, Category.assoc]
      have ha2w : a2 ≫ ((Scheme.Modules.pullback z).obj F).projectiveBundleπ ≫ (z ≫ w) =
          D'.projectiveBundleπ ≫ (z ≫ w) := by
        rw [← Category.assoc, ha2π]
      have ha1w : a1 ≫ D'.projectiveBundleπ ≫ (z ≫ w) =
          ProjectiveSpace.toBase (Fin 2) S[K] ≫ (z ≫ w) := by
        rw [← Category.assoc, ha1π]
      simp only [Category.assoc, ha3w, ha2w, ha1w]
    calc fD ≫ (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left
        = ((a1 ≫ a2 ≫ a3) ≫ g.deformationExceptional.inv) ≫
            (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left := by rw [hfDdef]
      _ = (a1 ≫ a2 ≫ a3) ≫ F.projectiveBundleπ ≫ g.centerIso.inv := by
          simp only [Category.assoc, hinvπ]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ g.centerIso.inv := by
          simp only [Category.assoc, hlinew]
  have hfDπw : ∀ {W : Scheme} (w : C[X,I].subscheme ⟶ W),
      fD ≫ (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫ w =
        ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ g.centerIso.inv ≫ w := by
    intro W w
    rw [← Category.assoc, hfDπ, Category.assoc, Category.assoc]
  have hz'' : z ≫ I.subschemeι ≫ X.hom ≫
        (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left =
      (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left := by
    rw [← Category.assoc z I.subschemeι (X.hom ≫
      (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left),
      ← Category.assoc (z ≫ I.subschemeι) X.hom
        (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left,
      Category.assoc z I.subschemeι X.hom, hz', Category.id_comp]
  have hfst : f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left =
      ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι := by
    calc f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left
        = fD ≫ (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
            C[X,I].subschemeι ≫ (fst X Pline[S[K]]).left := by
          simp only [Category.assoc, hfdef, hsqw]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ g.centerIso.inv ≫
            C[X,I].subschemeι ≫ (fst X Pline[S[K]]).left := by
          simp only [Category.assoc, hfDπw]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι := by
          simp only [Category.assoc, hCfst,
            ← Category.assoc g.centerIso.inv g.centerIso.hom I.subschemeι,
            Iso.inv_hom_id, Category.id_comp]
  have hzero : f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left =
      ProjectiveSpace.toBase (Fin 2) S[K] ≫
        (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left := by
    calc f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left
        = fD ≫ (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫
            C[X,I].subschemeι ≫ (snd X Pline[S[K]]).left := by
          simp only [Category.assoc, hfdef, hsqw]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ g.centerIso.inv ≫
            C[X,I].subschemeι ≫ (snd X Pline[S[K]]).left := by
          simp only [Category.assoc, hfDπw]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫
            (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left := by
          simp only [Category.assoc, hCsnd,
            ← Category.assoc g.centerIso.inv g.centerIso.hom
              (I.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left),
            Iso.inv_hom_id, Category.id_comp, hz'']
  -- Numerical degree: instances as in `exceptionalFiberInfinityDegreeZero`.
  letI : (Pline[S[K]]).left.Over (Spec (.of K)) := ⟨ProjectiveSpace.toBase (Fin 2) S[K]⟩
  letI : C[X,I].blowUp.Over (Spec (.of K)) := ⟨w⟩
  haveI : (Pline[S[K]]).left.IsCurveOver K := blowupStrictFiberProjectiveLineIsCurve (K := K)
  haveI : IsProper ((Pline[S[K]]).left ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S[K]))
  haveI : IsProper (C[X,I].blowUp ↘ Spec (.of K)) := inferInstanceAs (IsProper w)
  have hSec0 : (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left ≫
      ProjectiveSpace.toBase (Fin 2) S[K] = 𝟙 S[K] :=
    Over.w (scalingActionEndpoint (B := S[K]) (0 : Fin 2))
  have hg : f ≫ w = ProjectiveSpace.toBase (Fin 2) S[K] := by
    have hOw : (snd X Pline[S[K]]).left ≫ ProjectiveSpace.toBase (Fin 2) S[K] =
        (X ⊗ Pline[S[K]]).hom := Over.w (snd X Pline[S[K]])
    show f ≫ (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom) = _
    calc f ≫ (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom)
        = f ≫ (C[X,I].blowUpπ ≫
            ((snd X Pline[S[K]]).left ≫ ProjectiveSpace.toBase (Fin 2) S[K])) := by
          rw [hOw]
      _ = (f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left) ≫
            ProjectiveSpace.toBase (Fin 2) S[K] := rfl
      _ = (ProjectiveSpace.toBase (Fin 2) S[K] ≫
            (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left) ≫
            ProjectiveSpace.toBase (Fin 2) S[K] := by rw [hzero]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] ≫
            ((scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left ≫
              ProjectiveSpace.toBase (Fin 2) S[K]) := by rw [Category.assoc]
      _ = ProjectiveSpace.toBase (Fin 2) S[K] := by rw [hSec0]; simp
  have hg' : f ≫ (C[X,I].blowUp ↘ Spec (.of K)) =
      ((Pline[S[K]]).left ↘ Spec (.of K)) := hg
  have hPair : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        w g.deformationCartier.toInvertibleSheaf.dual
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle f) =
      ((InvertibleSheaf.pullback f).obj
        g.deformationCartier.toInvertibleSheaf.dual).eulerDegree K :=
    properCyclePairing_generalImageCyclePairing (k := K) f hg' _
  have hdeg : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
        w g.deformationCartier.toInvertibleSheaf.dual
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
          w f) = -1 := by
    rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap_mk,
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient_mk,
      hPair, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, hclass,
      LineBundleClass.pullback_mk, LineBundleClass.inv_mk, LineBundleClass.eulerDegree_mk]
    exact exceptionalFiberProjectiveLineDualEuler A
  exact ⟨z, f, fD, inferInstance, rfl, hfst, hzero, hdeg⟩

end HodgeAtoms.BlowupCoefficientRings
