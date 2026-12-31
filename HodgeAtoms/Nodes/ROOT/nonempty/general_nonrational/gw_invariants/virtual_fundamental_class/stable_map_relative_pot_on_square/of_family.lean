module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.over_base
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.universal_curve_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square.of_flat

/-! # The relative data of a family of stable maps over a smooth base

`Q` is a complex scheme and `Y` is smooth over `Q`. For a
family `Φ` of stable maps to `Y` over `Q` on a stack `moduli`, separated Deligne–Mumford and of finite
type over `Q`, all geometric hypotheses on the square of the universal curve hold. -/

public noncomputable section

namespace HodgeAtoms

open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- A map to a slice extension that lies over `Q` still lies over `Q` after a map of slice
extensions. -/
theorem vcomp_sliceExtensionMap_vcomp_sliceToBase {Q : Scheme.{0}} {M : StackInGroupoids.{0}}
    {F G : LocallyDiscrete (Over Q)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (Φ : M.toSchPseudofunctor ⟶ sliceExtension F)
    (α : F ⟶ G) (f : M.toSchPseudofunctor ⟶ (schemeStack Q).toSchPseudofunctor)
    (hb : Nonempty ((Φ ≫ sliceToBase F :
      M.toSchPseudofunctor ⟶ (schemeStack Q).toSchPseudofunctor) ≅ f)) :
    ((Φ ≫ sliceExtensionMap α) ≫ sliceToBase G :
      M.toSchPseudofunctor ⟶ (schemeStack Q).toSchPseudofunctor) = f := by
  have h : sliceExtensionMap α ≫ sliceToBase G = sliceToBase F :=
    sliceExtensionMap_comp_sliceToBase α
  obtain ⟨e⟩ := hb
  exact hom_schemeStack_eq_of_iso (X := M) (S := Q) (Bicategory.associator Φ (sliceExtensionMap α) (sliceToBase G) ≪≫
    eqToIso (congrArg (Φ ≫ ·) h) ≪≫ e)

/-- Over any base scheme the universal prestable curve is representable and flat over the stack of
prestable curves. -/
theorem universalCurveSlice_isRepresentableWith_flat (Q : Scheme.{0}) (n : ℕ) :
    IsRepresentableWith (HoldsViaSome @Flat)
      (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver Q)) := by
  obtain ⟨h₁, h₂, h₃⟩ := universalCurveSlice_isRepresentableWith Q n
  exact ⟨h₁, h₂, fun T t => (h₃ T t).imp fun _ h => h.2.1⟩

/-- Let `Φ` be a family of stable maps to `Y` over the complex scheme `Q` on `moduli` with target map `F`,
let the prestable curves over `Q` be smooth of dimension `m`, and let `system` be a trace for which the obstruction morphism of the family is an isomorphism on
`H⁰` and an epimorphism on `H⁻¹` (`hlow`). A two-term resolution of the obstruction complex then gives
all the data of a relative perfect obstruction theory over the prestable curves over `Q`, for every
choice of atlases. -/
theorem exists_stableMapRelativePOTData_of_family {Q : Scheme.{0}} (Y : Over Q) [Smooth Y.hom] (n : ℕ)
    [(stableMapObjectProperty Y.hom n).IsClosedUnderMapObj]
    (g : Q ⟶ S₀) (m : ℤ)
    (moduli : StackOver Q) (hN : IsSeparatedDMFiniteType moduli)
    (Φ : moduli.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (hb : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n) :
      moduli.X.toSchPseudofunctor ⟶ (schemeStack Q).toSchPseudofunctor) ≅ moduli.toBase))
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n Q)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n Q ≅ forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over Q)ᵒᵖ, IsGroupoid ((prestableCurveStack n Q).obj ⟨V⟩))
    (hBS : (prestableCurveStack n Q).IsStack (Scheme.fppfTopology.over Q))
    (hm : SmoothAlgebraicStackOfDimension (StackOver.ofSlice (prestableCurveStack n Q) hBG hBS) m)
    (hCG : ∀ V : (Over Q)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over Q).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over Q).IsStack (Scheme.fppfTopology.over Q))
    {tr : SchemeNodalTraceFamily.{0}} (htr : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr) :
    let BB := StackOver.ofSlice (prestableCurveStack n Q) hBG hBS
    let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over Q) hCG hCS
    let pp : StackInGroupoids.Hom moduli.X BB.X :=
      Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
    let qq : StackInGroupoids.Hom CC.X BB.X :=
      sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver Q)
    let UU := twoFibreProductStack pp qq
    let π : StackInGroupoids.Hom UU moduli.X := TauCeti.Stack.twoFiberProduct.fst pp qq
    let ρ : StackInGroupoids.Hom UU CC.X := TauCeti.Stack.twoFiberProduct.snd pp qq
    ∀ (F : StackInGroupoids.Hom UU (schemeStack Y.left)) (_ : IsMixedStableMapTargetMap Y n Φ p₀ mp F)
      (hU : IsDeligneMumford UU) (hB : IsAlgebraicStack BB.X) (hC : IsAlgebraicStack CC.X)
      (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
      (eF : Cell(UU, schemeStack Q; F.vcomp (schemeStackMap Y.hom), ρ.vcomp CC.toBase))
      (hc : hasAffineNodalSchemeCharts π)
      (_ : StableMapObstructionComplexWith Y.hom pp qq π ρ (twoFibreProductComm pp qq) hN.1 hU hB hC hρ
          CC.toBase F eF system hc (fun condition => ∀ a a' aS, condition a a' aS)
          (fun _ _ _ _ => True) →
        StableMapObstructionComplexWith Y.hom pp qq π ρ (twoFibreProductComm pp qq) hN.1 hU hB hC hρ
          CC.toBase F eF system hc (fun condition => ∀ a a' aS, condition a a' aS)
          (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Modules moduli.X) 0).map φ) ∧
            Epi ((DerivedCategory.homologyFunctor (Modules moduli.X) (-1)).map φ)))
      (R₀ : CochainComplex (Modules moduli.X) ℤ) (_ : R₀.IsStrictlyGE (-1)) (_ : R₀.IsStrictlyLE 0)
      (_ : ∀ n : ℤ, n = -1 ∨ n = 0 →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[moduli.X])) (R₀.X n))
      (_ : Nonempty (DerivedCategory.Q.obj R₀ ≅ relativeMapObstructionComplex F π (SDM Y.left) hU hN.1
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.hom)
          (SDM Q) (SDM Y.left)).structureMap).1))
      (a : SmoothAtlas BB.X.toSchPseudofunctor) (a' : SmoothAtlas CC.X.toSchPseudofunctor)
      (aS : SmoothAtlas (schemeStack Q).toSchPseudofunctor)
      (Good : ∀ (I : RelativeDmCotangentPresentation pp) (R : CochainComplex (Modules moduli.X) ℤ),
        (DerivedCategory.Q.obj R ⟶ I.cotangentObject hN.1 hB) → Prop)
      (_ : ∀ (I : RelativeDmCotangentPresentation pp) (E : Der[moduli.X])
        (φ : E ⟶ I.cotangentObject hN.1 hB),
        Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.left) hU hN.1
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.hom)
            (SDM Q) (SDM Y.left)).structureMap).1) →
        StableMapObstructionComplexWith Y.hom pp qq π ρ (twoFibreProductComm pp qq) hN.1 hU hB hC hρ
          CC.toBase F eF system hc (fun condition => condition a a' aS)
          (fun _ I' E' φ' => (⟨I', E', φ'⟩ : Σ (I : RelativeDmCotangentPresentation pp)
            (E : Der[moduli.X]), E ⟶ I.cotangentObject hN.1 hB) = ⟨I, E, φ⟩) →
        ∃ (R : CochainComplex (Modules moduli.X) ℤ) (_ : R.IsStrictlyGE (-1)) (_ : R.IsStrictlyLE 0)
          (_ : ∀ n : ℤ, n = -1 ∨ n = 0 →
            SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[moduli.X])) (R.X n))
          (i : DerivedCategory.Q.obj R ≅ E), Good I R (i.hom ≫ φ)),
      ∃ D : StableMapRelativePOTData (U := UU) Y.hom m moduli pp qq π ρ
          (twoFibreProductComm pp qq) (fun _ F => IsMixedStableMapTargetMap Y n Φ p₀ mp F),
        D.b = BB.toBase ∧ D.F = F ∧ D.a = a ∧ D.a' = a' ∧ D.aS = aS ∧
          Good D.pot.presentation D.pot.resolution D.pot.morphism := by
  intro BB CC pp qq UU π ρ F hF hU hB hC hρ eF hc hlow R₀ hge hle hR eR a a' aS Good hres
  have h : pp.vcomp BB.toBase = moduli.toBase :=
    vcomp_sliceExtensionMap_vcomp_sliceToBase Φ p₀ moduli.toBase hb
  exact exists_stableMapRelativePOTData_of_flat Y.hom g m moduli BB.toBase hm pp qq h hN hU hB hC
    (universalCurveSlice_isRepresentableWith_flat Q n) hρ CC.toBase
    (sliceExtensionMap_comp_sliceToBase _) F eF htr system hc _ hF hlow R₀ hge hle hR eR a a' aS Good hres

/-- The stable maps to the fibres of `Y` over `Q` form a pseudofunctor in groupoids. -/
theorem stableMapSlicePseudofunctor_isGroupoid {Q Y : Scheme.{0}} (y : Y ⟶ Q) (n : ℕ)
    (V : (Over Q)ᵒᵖ) : IsGroupoid ((stableMapSlicePseudofunctor y n).obj ⟨V⟩) := by
  have := stableMapObjectProperty_isClosed y n
  let P := stableMapObjectProperty y n
  have hFull := CategoryTheory.ObjectProperty.fullyFaithfulι (P.prop ⟨V⟩)
  refine @isGroupoid_of_reflects_iso _ _ _ _ (P.prop ⟨V⟩).ι hFull.reflectsIsomorphisms ?_
  change IsGroupoid (MarkedMapObject y V.unop.hom n)
  infer_instance

/-- The geometric hypotheses of `exists_stableMapRelativePOTData_of_family` hold. -/
theorem stableMapFamily_square_geometry {Q : Scheme.{0}} (Y : Over Q) [Smooth Y.hom] (n : ℕ)
    [(stableMapObjectProperty Y.hom n).IsClosedUnderMapObj]
    {N : StackInGroupoids.{0}} (hN : IsDeligneMumford N)
    (Φ : N.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (hΦ : ∀ T : Scheme.{0}, ((Φ.app ⟨op T⟩).toFunctor).Faithful)
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n Q)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n Q ≅ forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over Q)ᵒᵖ, IsGroupoid ((prestableCurveStack n Q).obj ⟨V⟩))
    (hBS : (prestableCurveStack n Q).IsStack (Scheme.fppfTopology.over Q))
    (hCG : ∀ V : (Over Q)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over Q).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over Q).IsStack (Scheme.fppfTopology.over Q)) :
    let BB := StackOver.ofSlice (prestableCurveStack n Q) hBG hBS
    let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over Q) hCG hCS
    let pp : StackInGroupoids.Hom N BB.X := Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
    let qq : StackInGroupoids.Hom CC.X BB.X :=
      sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver Q)
    let UU := twoFibreProductStack pp qq
    let π : StackInGroupoids.Hom UU N := TauCeti.Stack.twoFiberProduct.fst pp qq
    let ρ : StackInGroupoids.Hom UU CC.X := TauCeti.Stack.twoFiberProduct.snd pp qq
    IsDeligneMumford UU ∧ IsAlgebraicStack BB.X ∧ IsAlgebraicStack CC.X ∧
      IsRepresentableWith (fun _ _ _ => True) ρ ∧ hasAffineNodalSchemeCharts π ∧
      ∀ (F : StackInGroupoids.Hom UU (schemeStack Y.left)), IsMixedStableMapTargetMap Y n Φ p₀ mp F →
        Nonempty (Cell(UU, schemeStack Q; F.vcomp (schemeStackMap Y.hom), ρ.vcomp CC.toBase)) := by
  intro BB CC pp qq UU π ρ
  exact ⟨universalCurveSlice_pullback_isDeligneMumford Q n hBG hBS hCG hCS hN pp,
    prestableCurveSlice_isAlgebraicStack Q n hBG hBS, universalCurveSlice_isAlgebraicStack Q n hCG hCS,
    twoFibreProductSnd_isRepresentableWith pp qq
      (stableMapSlice_toPrestableCurves_isRepresentable Y.hom n hN
        (stableMapSlicePseudofunctor_isGroupoid Y.hom n) Φ hΦ p₀ mp hBG hBS),
    stableMapSlice_hasAffineNodalSchemeCharts Y.hom n N Φ p₀ mp hBG hBS hCG hCS,
    fun F hF => hF.nonempty_comp_base⟩

end HodgeAtoms
