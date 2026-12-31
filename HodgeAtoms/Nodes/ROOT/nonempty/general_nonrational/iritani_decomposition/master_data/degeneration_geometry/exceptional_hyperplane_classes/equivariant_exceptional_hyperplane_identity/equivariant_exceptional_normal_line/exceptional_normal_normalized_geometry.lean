module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import Hironaka.Scheme.BlowUp.Glue.Global
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_pair_isRegularImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.UnitIdealFromCover
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Modules.Biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.center_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_cartesian_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_time_chart_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_product_conormal_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_bundle_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.product_centre_regular
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "pback" => Scheme.Modules.pullback

-- The linearization of the dual uses the inverse of the original action on sheaves.
local notation "dualMap[" f "," X "]" =>
  NatTrans.app (MonoidalClosed.pre f) (𝟙_ (Scheme.Modules X))

/-- Normalized exceptional geometry, without the torus action. For the smooth
pair and a fixed effective Cartier exceptional divisor `hJ`, the center is
identified with `Z` over both projections, the conormal sheaf and the augmented
bundle `E = N ⊕ O` are finite locally free with `E` of local rank `r + 1`, the
exceptional pullback square holds, the exceptional divisor is identified with
the projective bundle of lines in `E` over `Z`, the conormal splitting holds with
time generator `v₁/v₀` on the zero chart, and the degree-one Rees quotient is
epi and identifies the restricted exceptional ideal line with the pulled-back
`O(1)` via `iso` with `reesQuot ≫ iso.hom = serreQuot` (the single bundled
proposition `hNorm`). -/
@[blueprint "exceptional_normal_normalized_geometry"]
theorem exceptional_normal_normalized_geometry
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : Z.subscheme, Order.coheight z = 0 →
      Order.coheight (Z.subschemeι z) = r) :
    let lattice := TauCeti.SplitTorus.characterGroup (Fin 1)
    let Rχ := CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ)))
    let torusSpec : (T).left ⟶ Spec Rχ :=
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ lattice)
    let invCharacter : Γ((T).left, ⊤) :=
      torusSpec.appTop ((Scheme.ΓSpecIso Rχ).inv
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ)))
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let Y := X ⊗ P
    let fZ := Z.subschemeι ≫ X.hom
    let Zover : Over S := Over.mk fZ
    let zero := scalingActionEndpoint (B := S) (0 : Fin 2)
    let i : Zover ⊗ 𝟙_ (Over S) ⟶ Y := Over.homMk Z.subschemeι rfl ⊗ₘ zero
    let I := i.left.ker
    let W : Over S := Over.mk (I.blowUpπ ≫ Y.hom)
    let φ : W ⟶ Y := Over.homMk I.blowUpπ rfl
    letI : ModObj T Y :=
      projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    let lift := liftedActionOnZeroSectionBlowup X hX Z r hr hcodim
    letI : ModObj T W := Classical.choose lift.2
    let J := I.exceptionalDivisor
    let j := J.subschemeι
    let fD := j ≫ W.hom
    let D : Over S := Over.mk fD
    let aW := (ModObj.smul (M := T) (X := W)).left
    let qW := (snd T W).left
    ∀ (hJ : J.IsEffectiveCartier),
      let L := hJ.toInvertibleSheaf
      let C : Scheme.Modules _ := (Scheme.Hom.conormal Z.subschemeι).obj
      let N : Z.subscheme.Modules := SheafOfModules.dual C
      let O := 𝟙_ Z.subscheme.Modules
      let E := N ⊞ O
      let inN : N ⟶ E := biprod.inl
      let inO : O ⟶ E := biprod.inr
      let G : Z.subscheme.Modules := SheafOfModules.dual E
      ∃ (eZ : I.subscheme ≅ Z.subscheme)
      (hx : I.subschemeι ≫ (fst X P).left = eZ.hom ≫ Z.subschemeι)
      (ht : I.subschemeι ≫ (snd X P).left = (eZ.hom ≫ fZ) ≫ zero.left),
        ∃ (hC : Scheme.Modules.isFiniteLocallyFree _ C)
        (hE : Scheme.Modules.isFiniteLocallyFree _ E)
        (hrank : ∀ x : Z.subscheme, ∃ U : Z.subscheme.Opens,
          x ∈ U ∧ Nonempty ((restrictFunctor U.ι).obj E ≅ SheafOfModules.free (Fin (r + 1)))),
        let c : FiniteLocallyFreeSheaf Z.subscheme := ⟨C, hC⟩
        letI : G.IsQuasicoherent :=
          letI : G.IsLocallyFree :=
            (FiniteLocallyFreeSheaf.dual (⟨E, hE⟩ : FiniteLocallyFreeSheaf Z.subscheme)).property.1
          inferInstance
        let bundle := G.projectiveBundle
        let p := G.projectiveBundleπ
        let Eflf : FiniteLocallyFreeSheaf Z.subscheme := ⟨E, hE⟩
        let serreO1 := Stack.schemeTautologicalO1 (Stack.dualQuasicoherent Eflf)
        let serreQ := Stack.schemeDegreeOneQuotient Eflf
        let tline := Stack.schemeTautologicalLine (Stack.dualQuasicoherent Eflf)
        let tlineι := Stack.schemeTautologicalIncl Eflf
        let prod := Over.mk (p ≫ fZ)
        let πC := (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
        let πZ := πC ≫ eZ.hom
        ∃ (sq : IsPullback j πC I.blowUpπ I.subschemeι)
          (eHat : J.subscheme ≅ bundle) (hp : eHat.hom ≫ p = πZ)
          (split : (pback eZ.hom).obj G ≅ (Scheme.Hom.conormal I.subschemeι).obj),
              let M := (InvertibleSheaf.pullback j).obj L
              let A := (InvertibleSheaf.pullback eHat.hom).obj serreO1
              let reesQuot : (pback πZ).obj G ⟶ M.obj := (pullbackComp πC eZ.hom).inv.app G ≫
                (pback πC).map split.hom ≫
                @Stack.conormalCartesianMap _ _ _ _ I.subschemeι j πC I.blowUpπ
                  (inferInstanceAs (IsClosedImmersion I.subschemeι))
                  (inferInstanceAs (IsClosedImmersion J.subschemeι)) sq ≫
                (Scheme.Hom.conormalObjIsoPullbackKer J.subschemeι).hom ≫
                (pback j).map (eqToHom ((congrArg Scheme.IdealSheafData.sheaf
                  J.ker_subschemeι).trans hJ.toInvertibleSheaf_obj.symm))
              let serreQuot : (pback πZ).obj G ⟶ A.obj := (pullbackCongr hp.symm).hom.app G ≫
                (pullbackComp eHat.hom p).inv.app G ≫ (pback eHat.hom).map serreQ
          (pback eZ.hom).map (c.evalIso.hom.hom ≫ dualMap[biprod.fst (X := N) (Y := O), Z.subscheme]) ≫
            split.hom = Stack.conormalSquareMap hx ∧
          (let x0 := MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)
           let x1 := MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)
           let h0 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)
           let h1 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)
           let R0 := CommRingCat.of (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0)
           let ι0 := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0 h0 Nat.zero_lt_one
           let P0 := Limits.pullback (terminal.from S) (terminal.from (Spec R0))
           let b0 : P0 ⟶ Spec R0 := pullback.snd _ _
           let a0 : P0 ⟶ P.left :=
             pullback.lift (pullback.fst _ _) (b0 ≫ ι0) (terminal.hom_ext _ _)
           let t := b0.appTop ((Scheme.ΓSpecIso R0).inv
             (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) h0 1 x1 h1))
           ∃ (z0 : S ⟶ P0) (hz0cl : IsClosedImmersion z0) (hz0 : z0 ≫ a0 = zero.left)
             (hm : t ∈ z0.ker.sections ⊤),
             letI := hz0cl
             ∃ (u0 : 𝟙_ (Scheme.Modules S) ⟶ z0.conormal.obj),
             u0.app ⊤ (1 : Γ(S, ⊤)) =
               Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
                 (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)) ∧
             ∃ (hzcl : IsClosedImmersion zero.left),
               letI := hzcl
               ∃ (u : 𝟙_ (Scheme.Modules S) ⟶ (Scheme.Hom.conormal zero.left).obj),
               (u ≫ (pullbackId S).inv.app _ ≫ Stack.conormalSquareMap
                 (i := zero.left) (i' := z0) (q := a0) (h := 𝟙 S)
                 (hz0.trans (Category.id_comp _).symm) = u0) ∧
               (pback eZ.hom).map (dualMap[biprod.snd (X := N) (Y := O), Z.subscheme]) ≫
                 split.hom =
                 (pback eZ.hom).map ((λ_ (SheafOfModules.dual O)).inv ≫
                   (CategoryTheory.ihom.ev O).app O) ≫
                 (pullbackObjUnitIso eZ.hom).hom ≫
                 (pullbackObjUnitIso (eZ.hom ≫ fZ)).inv ≫
                 (pback (eZ.hom ≫ fZ)).map u ≫ Stack.conormalSquareMap ht) ∧
            ∃ (iso : M.obj ≅ A.obj),
              Epi reesQuot ∧ reesQuot ≫ iso.hom = serreQuot := by
  intro lattice Rχ torusSpec invCharacter P Y fZ Zover zero i I W φ instY lift instW J j fD D
    aW qW hJ
  -- The endpoint `[1 : 0]` is a section, hence a closed immersion.
  haveI hzcl : IsClosedImmersion zero.left :=
    TauCeti.isClosedImmersion_section zero
  -- The product source `Z ×_S S` is canonically `Z`, via the right unitor.
  let eDom : (Zover ⊗ 𝟙_ (Over S)).left ≅ Z.subscheme :=
    (Over.forget S).mapIso (MonoidalCategory.rightUnitor Zover)
  have heDomhom : eDom.hom = pullback.fst Zover.hom (𝟙 S) :=
    CategoryTheory.Over.rightUnitor_hom_left Zover
  have hfac_fst : i.left ≫ (fst X P).left = pullback.fst Zover.hom (𝟙 S) ≫ Z.subschemeι := by
    have h := CategoryTheory.Over.tensorHom_left_fst (fS := X.hom) (fU := P.hom)
      (f := (Over.homMk Z.subschemeι rfl : Zover ⟶ X))
      (g := (zero : 𝟙_ (Over S) ⟶ P))
    exact h
  have hsnd_eq : pullback.snd Zover.hom (𝟙 S) = pullback.fst Zover.hom (𝟙 S) ≫ fZ := by
    change pullback.snd Zover.hom (𝟙 S) = pullback.fst Zover.hom (𝟙 S) ≫ Zover.hom
    rw [pullback.condition]
    simp
  have hfac_snd : i.left ≫ (snd X P).left =
      (pullback.fst Zover.hom (𝟙 S) ≫ fZ) ≫ zero.left := by
    have h := CategoryTheory.Over.tensorHom_left_snd (fS := X.hom) (fU := P.hom)
      (f := (Over.homMk Z.subschemeι rfl : Zover ⟶ X))
      (g := (zero : 𝟙_ (Over S) ⟶ P))
    have h' : i.left ≫ (snd X P).left = pullback.snd Zover.hom (𝟙 S) ≫ zero.left := h
    rw [h', hsnd_eq]
  -- The zero slice `X → X × ℙ¹` and the factorization of the center immersion through it.
  have hzero : zero.left ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S := zero.w
  let slice : X.left ⟶ Y.left :=
    pullback.lift (𝟙 X.left) (X.hom ≫ zero.left) (by
      change 𝟙 X.left ≫ X.hom = (X.hom ≫ zero.left) ≫ ProjectiveSpace.toBase (Fin 2) S
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  have hslice_fst : slice ≫ (fst X P).left = 𝟙 X.left :=
    pullback.lift_fst _ _ _
  have hslice_snd : slice ≫ (snd X P).left = X.hom ≫ zero.left :=
    pullback.lift_snd _ _ _
  have hfac : i.left = eDom.hom ≫ (Z.subschemeι ≫ slice) := by
    rw [heDomhom]
    apply pullback.hom_ext
    · simp only [← CategoryTheory.Over.fst_left]
      rw [hfac_fst]
      simp only [Category.assoc, hslice_fst, Category.comp_id]
    · simp only [← CategoryTheory.Over.snd_left]
      rw [hfac_snd]
      simp only [Category.assoc, hslice_snd, show fZ = Z.subschemeι ≫ X.hom from rfl]
  obtain ⟨eX, heX, -⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_center_comparison (I := Z) (fX := X.hom)
      zero.left hzero
  have hslice_eq : slice = eX.hom ≫ (slice.ker).subschemeι := heX.symm
  haveI hslice_cl : IsClosedImmersion slice := by
    rw [hslice_eq]
    infer_instance
  haveI hiCI : IsClosedImmersion i.left := by
    rw [hfac]
    infer_instance
  -- The closed immersion `i.left` is the inclusion of its kernel subscheme, up to iso.
  have hkerEq : i.left.ker = I.subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
  let eIm : (Zover ⊗ 𝟙_ (Over S)).left ≅ I.subscheme :=
    @asIso _ _ _ _ (IsClosedImmersion.lift I.subschemeι i.left hkerEq.ge)
      (IsClosedImmersion.isIso_lift I.subschemeι i.left hkerEq.symm)
  have heImι : eIm.hom ≫ I.subschemeι = i.left :=
    IsClosedImmersion.lift_fac I.subschemeι i.left hkerEq.ge
  let eZ : I.subscheme ≅ Z.subscheme := eIm.symm ≪≫ eDom
  have hx : I.subschemeι ≫ (fst X P).left = eZ.hom ≫ Z.subschemeι := by
    apply (cancel_epi eIm.hom).mp
    have h1 : eIm.hom ≫ (I.subschemeι ≫ (fst X P).left) =
        i.left ≫ (fst X P).left := by
      rw [← Category.assoc, heImι]
    have h2 : eIm.hom ≫ (eZ.hom ≫ Z.subschemeι) =
        pullback.fst Zover.hom (𝟙 S) ≫ Z.subschemeι := by
      have hcomp : eIm.hom ≫ eZ.hom = pullback.fst Zover.hom (𝟙 S) := by
        have heZhom : eZ.hom = eIm.inv ≫ (ρ_ Zover).hom.left := rfl
        rw [heZhom, ← Category.assoc, eIm.hom_inv_id, Category.id_comp]
        exact CategoryTheory.Over.rightUnitor_hom_left Zover
      rw [← Category.assoc, hcomp]
    rw [h1, h2, hfac_fst]
  have ht : I.subschemeι ≫ (snd X P).left = (eZ.hom ≫ fZ) ≫ zero.left := by
    apply (cancel_epi eIm.hom).mp
    have h1 : eIm.hom ≫ (I.subschemeι ≫ (snd X P).left) =
        i.left ≫ (snd X P).left := by
      rw [← Category.assoc, heImι]
    have h2 : eIm.hom ≫ ((eZ.hom ≫ fZ) ≫ zero.left) =
        (pullback.fst Zover.hom (𝟙 S) ≫ fZ) ≫ zero.left := by
      have hcomp : eIm.hom ≫ eZ.hom = pullback.fst Zover.hom (𝟙 S) := by
        have heZhom : eZ.hom = eIm.inv ≫ (ρ_ Zover).hom.left := rfl
        rw [heZhom, ← Category.assoc, eIm.hom_inv_id, Category.id_comp]
        exact CategoryTheory.Over.rightUnitor_hom_left Zover
      simp only [← Category.assoc, hcomp]
    rw [h1, h2, hfac_snd]
  -- The smooth pair regular immersion package.
  have hcodim' : ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z) :=
    coheight_subscheme_add_codimension X hX Z r hcodim
  obtain ⟨hIntX, hProjX⟩ := hX
  have hProjX' : IsProjective X.hom := hProjX
  haveI : IrreducibleSpace Z.subscheme :=
    irreducibleSpace_of_smooth_connectedSpace fZ
  haveI : ∀ x : Z.subscheme, _root_.IsReduced (Z.subscheme.presheaf.stalk x) := fun x =>
    letI := isDomain_stalk_of_smooth fZ x
    inferInstance
  haveI : AlgebraicGeometry.IsReduced Z.subscheme := isReduced_of_isReduced_stalk Z.subscheme
  haveI : AlgebraicGeometry.IsIntegral Z.subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced Z.subscheme
  haveI : IsProjective X.hom := hProjX'
  have hreg : Z.subschemeι.IsRegularImmersion r := by
    have hproperX : IsProper X.hom := inferInstance
    have hproperZ : IsProper fZ := by
      rw [← show Z.subschemeι ≫ X.hom = fZ from rfl]
      infer_instance
    rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
      Scheme.IdealSheafData.isLocallyRegular_iff]
    intro x hx
    have hxrange : x ∈ Set.range Z.subschemeι := by
      rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
        Z.subschemeι.isClosedEmbedding.isClosed_range.closure_eq] at hx
      exact hx
    obtain ⟨z, rfl⟩ := hxrange
    obtain ⟨U, hU, hz, sseq, hrs, hspan⟩ :=
      smooth_closed_pair_regular_immersion X.left Z.subscheme Z.subschemeι r X.hom fZ rfl
        hcodim' z
    refine ⟨⟨U, hU⟩, hz, List.ofFn sseq, List.length_ofFn, hrs, ?_⟩
    refine hspan.symm.trans ?_
    dsimp [Ideal.ofList]
    congr 1
    ext a
    simp [List.mem_ofFn]
  -- The centre `Z × {[1 : 0]}` of `X × ℙ¹` is a regular closed immersion.
  have hregI : IsRegularClosedImmersion I.subschemeι := by
    haveI : AlgebraicGeometry.IsIntegral X.left := hIntX
    have hx' : eZ.hom ≫ Z.subschemeι =
        I.subschemeι ≫ pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) := by
      rw [← hx]
      rfl
    exact product_centre_isRegularClosedImmersion Z X.hom fZ rfl r hcodim' I eZ hx'
  let Csh : Z.subscheme.Modules := (Scheme.Hom.conormal Z.subschemeι).obj
  let Nsh : Z.subscheme.Modules := SheafOfModules.dual Csh
  let Esh : Z.subscheme.Modules := Nsh ⊞ 𝟙_ Z.subscheme.Modules
  have hC : Scheme.Modules.isFiniteLocallyFree Z.subscheme Csh :=
    hreg.isFiniteLocallyFree_conormal
  have hE : Scheme.Modules.isFiniteLocallyFree Z.subscheme Esh := by
    haveI hN1 : Nsh.IsLocallyFree :=
      (FiniteLocallyFreeSheaf.dual ⟨Csh, hC⟩).property.1
    haveI hN2 : Nsh.IsFinitePresentation :=
      (FiniteLocallyFreeSheaf.dual ⟨Csh, hC⟩).property.2
    haveI hU1 : (𝟙_ Z.subscheme.Modules).IsLocallyFree := inferInstance
    haveI hU2 : (𝟙_ Z.subscheme.Modules).IsFinitePresentation := inferInstance
    exact ⟨inferInstance, inferInstance⟩
  have hrank : ∀ x : Z.subscheme, ∃ U : Z.subscheme.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj Esh ≅
        SheafOfModules.free (Fin (r + 1))) := by
    intro x
    obtain ⟨V, g, hgopen, hxg, ⟨eC⟩⟩ := hreg.exists_pullback_conormal_iso_free x
    haveI := hgopen
    refine ⟨g.opensRange, hxg, ⟨?_⟩⟩
    let U : Z.subscheme.Opens := g.opensRange
    have eC' : (Scheme.Modules.pullback U.ι).obj Csh ≅
        SheafOfModules.free (ULift (Fin r)) :=
      (restrictFunctorIsoPullback U.ι).symm.app Csh ≪≫
        Scheme.Modules.restrictOpensRangeIsoFree Csh g eC
    have eFLF : (FiniteLocallyFreeSheaf.pullback U.ι).obj ⟨Csh, hC⟩ ≅
        FiniteLocallyFreeSheaf.free _ (ULift (Fin r)) :=
      ObjectProperty.isoMk _
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj U.ι ⟨Csh, hC⟩) ≪≫ eC' ≪≫
          eqToIso (FiniteLocallyFreeSheaf.free_obj _ _).symm)
    have eDualPull : (Scheme.Modules.pullback U.ι).obj Nsh ≅
        (SheafOfModules.free (R := (U : Scheme).ringCatSheaf) (ULift (Fin r)) :
          (U : Scheme).Modules) :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj U.ι
          (FiniteLocallyFreeSheaf.dual ⟨Csh, hC⟩)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso U.ι ⟨Csh, hC⟩ ≪≫
            (FiniteLocallyFreeSheaf.dualIsoOfIso eFLF).symm ≪≫
            (FiniteLocallyFreeSheaf.freeIsoDual _ _).symm) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj _ _)
    haveI : HasFiniteBiproducts (U : Scheme).Modules :=
      AlgebraicGeometry.Scheme.Modules.hasFiniteBiproducts _
    haveI : HasBinaryBiproducts (U : Scheme).Modules :=
      hasBinaryBiproducts_of_finite_biproducts _
    haveI : HasFiniteBiproducts Z.subscheme.Modules :=
      AlgebraicGeometry.Scheme.Modules.hasFiniteBiproducts _
    haveI : HasBinaryBiproducts Z.subscheme.Modules :=
      hasBinaryBiproducts_of_finite_biproducts _
    haveI : PreservesFiniteBiproducts (Scheme.Modules.pullback U.ι) :=
      CategoryTheory.Functor.preservesFiniteBiproductsOfAdditive _
    haveI : PreservesBinaryBiproducts (Scheme.Modules.pullback U.ι) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    exact (restrictFunctorIsoPullback U.ι).app _ ≪≫
      (Scheme.Modules.pullback U.ι).mapBiprod Nsh (𝟙_ Z.subscheme.Modules) ≪≫
      @biprod.mapIso _ _ _ _ _ _ _
        (HasBinaryBiproducts.has_binary_biproduct _ _)
        (HasBinaryBiproducts.has_binary_biproduct _ _)
        eDualPull (pullbackObjUnitIso U.ι) ≪≫
      Stacks.SerreCriterion.freeFinSuccIso (U : Scheme).ringCatSheaf r ≪≫
      (SheafOfModules.freeFunctor).mapIso Equiv.ulift.toIso
  have sq : IsPullback (I.exceptionalDivisor.subschemeι)
      ((I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι)
      I.blowUpπ I.subschemeι := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (I.comapIso I.blowUpπ)
      (Scheme.IdealSheafData.comapIso_hom_fst _ _) rfl
    change _ = ((I.comapIso I.blowUpπ).hom ≫
      pullback.snd I.blowUpπ I.subschemeι) ≫ I.subschemeι
    rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      Scheme.IdealSheafData.comapIso_hom_fst]
    rfl
  obtain ⟨z0, hz0cl, hz0, hm, u0, hu0, hzcl0, u, hu⟩ :=
    HodgeAtoms.exceptional_time_chart_unit
  letI := hzcl0
  obtain ⟨split, heq1, heq2⟩ :=
    HodgeAtoms.exceptional_product_conormal_split X Z eZ hx ht hC hzcl0 u z0 hz0cl hz0 hm
      (by rw [hu]; exact hu0)
  obtain ⟨eHat, hp, iso, hepi, hnorm⟩ :=
    HodgeAtoms.exceptional_bundle_normalization I Esh hE eZ sq split aW hregI
  refine ⟨eZ, hx, ht, hC, hE, hrank, sq, eHat, hp, split, heq1, ?_, iso, hepi, ?_⟩
  · exact ⟨z0, hz0cl, hz0, hm, u0, hu0, hzcl0, u, hu, heq2⟩
  -- Matching the two sides separately keeps unification cheap.
  · refine Eq.trans ?_ (Eq.trans hnorm ?_)
    · rfl
    · rfl

end HodgeAtoms
