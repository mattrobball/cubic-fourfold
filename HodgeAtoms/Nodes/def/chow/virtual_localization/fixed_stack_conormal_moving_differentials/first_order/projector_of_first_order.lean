module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.unit_evaluation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.square_section_pairs
public import Mathlib.RingTheory.RingHom.Unramified
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.projector_of_evaluation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.evaluation_vanishing

/-!
# The weight projector on a function which is semi-invariant on a first-order neighbourhood
-/

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {F X S F' X' : StackInGroupoids.{u}} {T : Scheme.{u}}

set_option quotPrecheck false in
local notation "Diff(" q "; " hS ", " hX ")" =>
  sheafDifferentialPair (Sheaf.RingedToposMorphism.structureMap
    (inducedEtaleRingedToposMorphism q hS hX))

open scoped Classical in
/-- Let `p` and `a` identify the pullbacks along `f₁` and `f₂` of the differentials of `X` with the
differentials of `X'` relative to `T`, and let `pf` be a projection formula along `g` which carries the
summand of `ψ` to multiplication by the function `z` on `T`. Let `s` be a ring map on the functions of
the chart `WX` of `X'` which vanishes to first order along the chart `WF` of `F'`. If the two pullbacks of
a function `b` to `WX` differ by the factor `z` after `s`, then the projector of `χ` for the isomorphism
descended from `p` and `a` sends the pullback of `d b` to itself when `χ = ψ` and to zero otherwise. -/
theorem weightProjectorOfMatches_descentIso_of_firstOrder (r : ℕ)
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f₁ f₂ : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (q : StackInGroupoids.Hom X S) (q' : StackInGroupoids.Hom X' (schemeStack T))
    (c₁ : Cell(F', X; g.vcomp i, i'.vcomp f₁)) (c₂ : Cell(F', X; g.vcomp i, i'.vcomp f₂))
    (p : (dmModulePullback f₁ hX hX').obj (Diff(q; hS, hX)).1 ≅
      (Diff(q'; schemeStack_isDeligneMumford T, hX')).1)
    (a : (dmModulePullback f₂ hX hX').obj (Diff(q; hS, hX)).1 ≅
      (Diff(q'; schemeStack_isDeligneMumford T, hX')).1)
    (hp : DmRelativeDifferentialOnSections hS hX
      (schemeStack_isDeligneMumford T) hX' q q' f₁ p.hom)
    (ha : DmRelativeDifferentialOnSections hS hX
      (schemeStack_isDeligneMumford T) hX' q q' f₂ a.hom)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (WX : SchemeChartEtaleObjectData X'.toSchPseudofunctor)
    (WF : SchemeChartEtaleObjectData F'.toSchPseudofunctor)
    (σ : (sectionPairPresheaf i W.object hX hF).obj (op U))
    (τ : (sectionPairPresheaf g U hF hF').obj (op WF.object))
    (hτ : ∀ W' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor,
      Function.Bijective (fun a : W' ⟶ WF.object => (sectionPairPresheaf g U hF hF').map a.op τ))
    (σ₁ : (sectionPairPresheaf f₁ W.object hX hX').obj (op WX.object))
    (σ₂ : (sectionPairPresheaf f₂ W.object hX hX').obj (op WX.object))
    (τ' : (sectionPairPresheaf i' WX.object hX' hF').obj (op WF.object))
    (H₁ : IsSectionPairSquare hF hX hF' hX' i f₁ g i' c₁ σ τ σ₁ τ')
    (H₂ : IsSectionPairSquare hF hX hF' hX' i f₂ g i' c₂ σ τ σ₂ τ')
    (h₁ h₂ : WX.U ⟶ W.U)
    (hσ₁ : σ₁.1 = WX.chart.hom ≫ AlgSpace.ofScheme.map h₁ ≫ W.chart.inv)
    (hσ₂ : σ₂.1 = WX.chart.hom ≫ AlgSpace.ofScheme.map h₂ ≫ W.chart.inv)
    (b : Γ(W.U, ⊤)) (h' : WF.U ⟶ WX.U)
    (hτ' : τ'.1 = WF.chart.hom ≫ AlgSpace.ofScheme.map h' ≫ WX.chart.inv)
    {A₀ A C₁ : Type u} [CommRing A₀] [CommRing A] [CommRing C₁] (φ : A₀ →+* A) (I : Ideal A₀)
    (f : A →+* Γ(WX.U, ⊤)) (hf : f.FormallyUnramified) (s : Γ(WX.U, ⊤) →+* C₁)
    (hs : Function.Surjective (s.comp f)) (hker : RingHom.ker (s.comp f) ≤ (I ^ 2).map φ)
    (hh : ∀ b, s b = 0 → h'.appTop b = 0) (hI : ∀ a ∈ I, h'.appTop (f (φ a)) = 0)
    (k : WX.U ⟶ T) (cell : Cell(ofAlgSpace WX.object.V, schemeStack T; WX.object.v.vcomp q',
      ofPresheafHom (WX.chart.hom.hom ≫ yoneda.map k))) (z : Γ(T, ⊤))
    (hb : s (h₁.appTop b) = s (k.appTop z) * s (h₂.appTop b))
    (m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor))))
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (hm : (m ψ).val.app (op WF.object) (show (ringCatSheaf (structureSheafCommRing
          F'.toSchPseudofunctor)).obj.obj (op WF.object) from 1) = dmChartFunction WF (h'.appTop (k.appTop z)))
    (pf : StackProjectionFormulaData g hF hF' (groupAlgebraSheaf F r))
    (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      F.toSchPseudofunctor))) ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1))
    (hpf : ProjectionFormulaMatches r g hF hF' pf m) :
    (dmModuleWeightProjectorOfProjFormula r g hF hF' pf _ hH
      (fixedModuleDescentIso i i' f₁ f₂ g g c₁ c₂ hX hF hX' hF' (Diff(q; hS, hX)).1
        (p ≪≫ a.symm)).hom χ).val.app (op U)
        (dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
          (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op W.object)
            ((Diff(q; hS, hX)).2.d (dmChartFunction W b)))) =
      if χ = ψ then dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
          (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op W.object)
            ((Diff(q; hS, hX)).2.d (dmChartFunction W b))) else 0 := by
  have hw := relativeDifferential_evaluation_eq_smul hF' hX' i' q' WX WF τ' h' hτ' φ I f hf s hs hker hh hI
    k cell z (h₁.appTop b) (h₂.appTop b) hb
  exact weightProjectorOfMatches_descentIso_of_evaluation r hF hX hS hF' hX' i f₁ f₂ g i' q q' c₁ c₂ p a
    hp ha W U WX WF σ τ hτ σ₁ σ₂ τ' H₁ H₂ h₁ h₂ hσ₁ hσ₂ b _ hw m ψ χ hm pf hH hpf

end HodgeAtoms
