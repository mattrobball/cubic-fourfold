module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_pastes
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_function_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_action_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_matches
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.groupoid_section_pairs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.neighbourhood_functions
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.projector_of_first_order
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# The descended weight projector on a function which is semi-invariant on the first-order neighbourhood
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- The split torus of rank `r` over `R`. -/
local notation "Tor(" R ", " r ")" => splitTorusOver (Spec (CommRingCat.of R)) (ULift (Fin r))
/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)
/-- The map of stacks given by a map of schemes over the base. -/
local notation "sch(" f ")" => ofPresheafHom (yoneda.map (CommaMorphism.left f))
/-- The map from `G ×_S W` to `G ×_S X`. -/
local notation "GLift(" G ", " X ", " W ")" =>
  actionProductLiftOfSchemes G W (fst (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left
    (snd (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left ((Over.w _).trans (Over.w _).symm)
local notation "GProd(" G ", " Y ")" => StackOver.X (groupSchemeActionProduct (Grp.X G) (OnBase Y))
local notation "GProj(" G ", " Y ")" => groupSchemeActionProjectionPseudofunctor (Grp.X G) (OnBase Y)
/-- The unit section of `G ×_S V`. -/
local notation "unitSec(" G "," V ")" => (λ_ V).inv ≫ η[Grp.X G] ▷ V
/-- The global functions vanishing on a closed subscheme of an affine scheme. -/
local notation "van(" j ")" =>
  (Scheme.Hom.ker j).ideal ⟨⊤, isAffineOpen_top _⟩
/-- The pullback to the source chart of the differential of a function on the target chart. -/
local notation "sec(" i "; " hX ", " hF "; " t "; " c ", " b ")" =>
  dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF (RelativeDifferentialChart.square c))
    (((dmModulePullbackAdj i hX hF).unit.app (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).1).val.app
        (op (SchemeChartEtaleObjectData.object (RelativeDifferentialChart.target c)))
      ((sheafDifferentialPair
        (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).2.d
          (dmChartFunction (RelativeDifferentialChart.target c) b)))

open scoped Classical in
/-- Let `act` be an action of the split torus `G` on `X`, and let `p` and `a` identify the pullbacks of the
differentials of `X` to `G × X` along the projection and along `act` with the differentials of `G × X`
over `G`. Let `P₁` be the first-order neighbourhood of `F` in a chart of `X`, with an action of `G` which
lifts to the scheme `V` of isomorphisms between points of the chart and their translates, and let `b` be a
function on the chart on whose restriction to `P₁` the torus acts through the character `ψ`. The projector
of the trivial character for the isomorphism descended from `p` and `a` sends the pullback of `d b` to
itself when `ψ` is trivial and to zero otherwise. -/
theorem descentProjector_of_firstOrder_semiinvariant {k : Type u} [Field k] {r : ℕ}
    {F X : FppfSliceStack (Spec (CommRingCat.of k))}
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (hGF : IsDeligneMumford GProd(Tor(k, r), F)) (hGX : IsDeligneMumford GProd(Tor(k, r), X))
    (act : StackInGroupoids.Hom GProd(Tor(k, r), X) (OnBase X).X)
    (fix : Cell(GProd(Tor(k, r), F), (OnBase X).X; GProj(Tor(k, r), F).vcomp i.left,
      (groupSchemeActionProductMap Tor(k, r).X i).left.vcomp act))
    (ηa : Cell((OnBase X).X, (OnBase X).X; (trivialDmStackGroupAction Tor(k, r) X).unitMap.vcomp act,
      Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor))
    (hunit : IsFixingUnitCompatible Tor(k, r) i act fix ηa)
    (p : (dmModulePullback GProj(Tor(k, r), X) hX hGX).obj (dmBaseDifferentials hX (OnBase X).toBase) ≅
      dmBaseDifferentials hGX (actFst (G := Tor(k, r).X) (OnBase X).toBase))
    (a : (dmModulePullback act hX hGX).obj (dmBaseDifferentials hX (OnBase X).toBase) ≅
      dmBaseDifferentials hGX (actFst (G := Tor(k, r).X) (OnBase X).toBase))
    (hp : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford _) hX
      (schemeStack_isDeligneMumford Tor(k, r).X.left) hGX (OnBase X).toBase
      (actFst (G := Tor(k, r).X) (OnBase X).toBase) GProj(Tor(k, r), X) p.hom)
    (ha : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford _) hX
      (schemeStack_isDeligneMumford Tor(k, r).X.left) hGX (OnBase X).toBase
      (actFst (G := Tor(k, r).X) (OnBase X).toBase) act a.hom)
    (qc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))
      ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
    (c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX)) (hAff : IsAffine c.target.U)
    (incl : Chart(c.source, (OnBase F).toBase) ⟶ Chart(c.target, (OnBase X).toBase))
    (hincl : incl.left = c.schemeMap) [IsClosedImmersion incl.left]
    {V : Over (Spec (CommRingCat.of k))} [IsAffine V.left]
    (m : V ⟶ Tor(k, r).X ⊗ Chart(c.target, (OnBase X).toBase)) [Etale m.left]
    (n : V ⟶ Chart(c.target, (OnBase X).toBase))
    (θ : Cell(schemeStack V.left, (OnBase X).X; sch(n).vcomp c.target.toX,
      sch(m).vcomp (GLift(Tor(k, r), X, c.target).vcomp act)))
    (u : Chart(c.target, (OnBase X).toBase) ⟶ V)
    (hu₁ : u ≫ m = unitSec(Tor(k, r), Chart(c.target, (OnBase X).toBase))) (hu₂ : u ≫ n = 𝟙 _)
    {P₁ : Over (Spec (CommRingCat.of k))} (κ : P₁ ⟶ Chart(c.target, (OnBase X).toBase))
    [IsClosedImmersion κ.left] (hι : (κ.left.ker).ideal ⟨⊤, @isAffineOpen_top _ hAff⟩ =
      (incl.left.ker).ideal ⟨⊤, @isAffineOpen_top _ hAff⟩ ^ 2)
    [ModObj Tor(k, r).X P₁] (j : Chart(c.source, (OnBase F).toBase) ⟶ P₁) (hj : j ≫ κ = incl)
    (hfix : (Tor(k, r).X ◁ j) ≫ γ[Tor(k, r).X, P₁] = snd _ _ ≫ j)
    (s : Tor(k, r).X ⊗ P₁ ⟶ V) (hs₁ : s ≫ m = Tor(k, r).X ◁ κ) (hs₂ : s ≫ n = γ[Tor(k, r).X, P₁] ≫ κ)
    (hs₃ : incl ≫ u = unitSec(Tor(k, r), Chart(c.source, (OnBase F).toBase)) ≫ (Tor(k, r).X ◁ j) ≫ s)
    (b : Γ(c.target.U, ⊤)) (ψ : TauCeti.SplitTorus.characterGroup (Fin r))
    (hb : (γ[Tor(k, r).X, P₁]).left.appTop (κ.left.appTop b) =
        (fst Tor(k, r).X P₁).left.appTop (splitTorusMonomial (Spec (CommRingCat.of k)) ψ) *
          (snd Tor(k, r).X P₁).left.appTop (κ.left.appTop b)) :
    (dmModuleWeightProjectorOfProjFormula r GProj(Tor(k, r), F) hF hGF
        (splitTorusProjectionFormula r (OnBase F) hF)
        ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)) qc
        (fixedModuleDescentIso i.left (groupSchemeActionProductMap Tor(k, r).X i).left
          GProj(Tor(k, r), X) act GProj(Tor(k, r), F) GProj(Tor(k, r), F)
          (actionProductProjectionCell Tor(k, r) i) fix hX hF hGX hGF
          (dmBaseDifferentials hX (OnBase X).toBase) (p ≪≫ a.symm)).hom 1).val.app
        (op c.source.object) sec(i.left; hX, hF; (OnBase X).toBase; c, b) =
      if ψ = 1 then sec(i.left; hX, hF; (OnBase X).toBase; c, b) else 0 := by
  let ψ' : TauCeti.SplitTorus.characterGroup (Fin r) := ψ⁻¹
  have hG : IsSplitTorusOver Tor(k, r) := ⟨ULift.{u} (Fin r), inferInstance, ⟨Iso.refl _⟩⟩
  have hs₀ : ((Tor(k, r).X ◁ j) ≫ s) ≫ m = Tor(k, r).X ◁ incl :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs₁).trans
      ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (Tor(k, r).X ◁ ·) hj)))
  have h5 := exists_groupoid_sectionPairs hG i hF hX hsep hGF hGX act fix ηa hunit c hAff m n θ u hu₁ hu₂
    incl hincl ((Tor(k, r).X ◁ j) ≫ s) hs₀ hs₃
  refine Exists.elim h5 fun QF h => ?_
  refine Exists.elim h fun QX h => ?_
  refine Exists.elim h fun eF h => ?_
  refine Exists.elim h fun eX h => ?_
  refine Exists.elim h fun τ h => ?_
  refine Exists.elim h fun σ₁ h => ?_
  refine Exists.elim h fun σ₂ h => ?_
  refine Exists.elim h fun τ' h => ?_
  have hτ := h.1
  refine Nonempty.elim h.2.1 fun cellX => ?_
  refine Nonempty.elim h.2.2.1 fun cellF => ?_
  have hσ₁ := h.2.2.2.1
  have hσ₂ := h.2.2.2.2.1
  have hτ' := h.2.2.2.2.2.1
  have H₁ := h.2.2.2.2.2.2.1
  have H₂ := h.2.2.2.2.2.2.2
  let WX : SchemeChartEtaleObjectData (groupSchemeActionProduct Tor(k, r).X (OnBase X)).X.toSchPseudofunctor :=
    ⟨QX, _, eX⟩
  let WF : SchemeChartEtaleObjectData (groupSchemeActionProduct Tor(k, r).X (OnBase F)).X.toSchPseudofunctor :=
    ⟨QF, _, eF⟩
  have : IsAffine Chart(c.target, (OnBase X).toBase).left := hAff
  have hGaff : IsAffine Tor(k, r).X.left := isAffine_of_isAffineHom Tor(k, r).X.hom
  have hGW : IsAffine (Tor(k, r).X ⊗ Chart(c.target, (OnBase X).toBase)).left :=
    inferInstanceAs (IsAffine (pullback Tor(k, r).X.hom (Chart(c.target, (OnBase X).toBase)).hom))
  have hk : RingHom.ker κ.left.appTop.hom = RingHom.ker incl.left.appTop.hom ^ 2 := by
    rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply] at hι
    exact hι
  have hm := (splitTorusMonomialMultiplication_app_one (OnBase F) ψ' WF
    (fst Tor(k, r).X Chart(c.source, (OnBase F).toBase)).left cellF).trans
      (congrArg (dmChartFunction WF) (neighbourhood_section_appTop_fst m κ s hs₁ j
        (splitTorusMonomial (Spec (CommRingCat.of k)) ψ')).symm)
  have key := weightProjectorOfMatches_descentIso_of_firstOrder
    (F := (OnBase F).X) (X := (OnBase X).X) (S := schemeStack (Spec (CommRingCat.of k)))
    (F' := GProd(Tor(k, r), F)) (X' := GProd(Tor(k, r), X)) (T := Tor(k, r).X.left)
    r hF hX (schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))
    hGF hGX i.left GProj(Tor(k, r), X) act GProj(Tor(k, r), F)
    (groupSchemeActionProductMap Tor(k, r).X i).left (OnBase X).toBase
    (actFst (G := Tor(k, r).X) (OnBase X).toBase)
    (actionProductProjectionCell Tor(k, r) i) fix p a hp ha c.target c.source.object WX WF
    c.square τ hτ σ₁ σ₂ τ' H₁ H₂ (m ≫ snd Tor(k, r).X Chart(c.target, (OnBase X).toBase)).left n.left
    hσ₁ hσ₂ b ((Tor(k, r).X ◁ j) ≫ s).left hτ'
    (snd Tor(k, r).X Chart(c.target, (OnBase X).toBase)).left.appTop.hom
    (RingHom.ker incl.left.appTop.hom) m.left.appTop.hom
    (HasRingHomProperty.appTop (P := @FormallyUnramified) m.left inferInstance) s.left.appTop.hom
    (neighbourhood_appTop_surjective m κ s hs₁) (neighbourhood_ker_le m κ s hs₁ _ hk)
    (neighbourhood_section_eq_zero_of_eq_zero s j)
    (neighbourhood_section_appTop_eq_zero m κ s hs₁ j incl hj)
    (m ≫ fst Tor(k, r).X Chart(c.target, (OnBase X).toBase)).left cellX
    (splitTorusMonomial (Spec (CommRingCat.of k)) ψ')
    (neighbourhood_semiinvariant m n κ s hs₁ γ[Tor(k, r).X, P₁] hs₂ b
      (splitTorusMonomial (Spec (CommRingCat.of k)) ψ) (splitTorusMonomial (Spec (CommRingCat.of k)) ψ')
      (splitTorusMonomial_mul_neg (Spec (CommRingCat.of k)) ψ) hb)
    (fun χ => splitTorusMonomialMultiplication (OnBase F) χ) ψ' 1 hm
    (splitTorusProjectionFormula r (OnBase F) hF) qc
    (splitTorusProjectionFormula_matches r (OnBase F) hF)
  exact key.trans (ite_one_eq_inv ψ _ _)

end HodgeAtoms
