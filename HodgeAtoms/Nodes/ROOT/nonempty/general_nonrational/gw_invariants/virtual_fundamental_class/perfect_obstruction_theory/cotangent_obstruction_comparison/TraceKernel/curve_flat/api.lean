module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.base_change_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change_iso_reduction

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- An invertible modification between two morphisms of stacks. -/
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

open CategoryTheory.Sheaf

section Ringed

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}

/-- Point evaluation of the adjoint, using the module direct image as the source
of evaluation and the module itself as the target. -/
theorem modulePullbackPointValue_of_evaluation (G : RingedToposMorphism R S)
    (N : SheafOfModules.{u+1} (ringCatSheaf R)) (Q : SheafOfModules.{u+1} (ringCatSheaf S))
    (θ : (modulePullback R S G).obj N ⟶ Q) {V : C} {V' : D}
    (p : (G.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj
        (yoneda.obj V))).obj.obj (op V')) (x : N.val.obj (op V))
    (adj : modulePullback R S G ⊣ moduleDirectImage G)
    (hadj : HEq adj (modulePullbackDirectImageAdjunction R S G))
    (ev : ((moduleDirectImage G).obj Q).val.obj (op V) → Q.val.obj (op V'))
    (hev : ∀ y, ev y = evaluateDirectImageSection (F := (SheafOfModules.toSheaf _ ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) G.geometric p y) :
    ev (((adj.homEquiv N Q θ).val.app (op V)).hom x) =
      (θ.val.app (op V')).hom (modulePullbackPointValue G N p x) := by
  rw [eq_of_heq hadj]
  exact (hev _).trans (evaluateDirectImageSection_homEquiv G N Q θ p x)

end Ringed

unseal dmModulePullback in
private theorem dmEvaluateDirectImage_homEquiv {F F' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hF' : IsDeligneMumford F')
    (g : StackInGroupoids.Hom F' F)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor)))
    (θ : (dmModulePullback g hF hF').obj N ⟶ Q)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (p : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op V')) (x : N.val.obj (op V)) :
    dmEvaluateDirectImage g hF hF' Q p
      ((((dmModulePullbackAdj g hF hF').homEquiv N Q θ).val.app (op V)).hom x) =
      (θ.val.app (op V')).hom (modulePullbackPointValue (inducedEtaleRingedToposMorphism g hF hF')
        N p x) := by
  exact modulePullbackPointValue_of_evaluation (inducedEtaleRingedToposMorphism g hF hF')
    N Q θ p x (dmModulePullbackAdj g hF hF') (dmModulePullbackAdj_heq g hF hF')
    (dmEvaluateDirectImage g hF hF' Q p) (dmEvaluateDirectImage_eq g hF hF' Q p)

/-- The conormal class on a DM stack is the section class of its étale kernel. -/
private theorem dmConormalClass_eq_cotangentKernelSectionClass
    {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)) :
    dmConormalClass i hX hF V x =
      cotangentKernelSectionClass (inducedEtaleRingedToposMorphism i hX hF).structureMap x := by
  rfl

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
private theorem isDmConormalBaseChange_of_sectionMap {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c₀ : Cell(F', X; g.vcomp i, i'.vcomp f))
    (θ : (dmModulePullback g hF hF').obj (dmConormalModule i hX hF) ⟶
      dmConormalModule i' hX' hF')
    (hθ : isConormalSectionMap
      (inducedEtaleRingedToposMorphism i hX hF).structureMap
      (inducedEtaleRingedToposMorphism i' hX' hF').structureMap
      (inducedEtaleRingedToposMorphism g hF hF')
      (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c₀) θ) :
    IsDmConormalBaseChange hF hX hF' hX' i f g i' c₀ θ := by
  intro V V' p x x' hx
  refine (dmEvaluateDirectImage_homEquiv hF hF' g (dmConormalModule i hX hF)
    (dmConormalModule i' hX' hF') θ V V' p (dmConormalClass i hX hF V x)).trans ?_
  rw [dmConormalClass_eq_cotangentKernelSectionClass, dmConormalClass_eq_cotangentKernelSectionClass]
  exact hθ V V' p x x' hx

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- The conormal map obtained from descent is invertible for a flat Cartesian
base change of a closed immersion. Only its formula on kernel sections is needed. -/
theorem isIso_of_isConormalSectionMap {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c₀ : Cell(F', X; g.vcomp i, i'.vcomp f))
    (hi : IsClosedImmersion i) (hf : IsFlatMorphismDMStacks f)
    (hc : IsTwoCartesianWithCell i f g i' c₀)
    :
    let ri := inducedEtaleRingedToposMorphism i hX hF
    let ri' := inducedEtaleRingedToposMorphism i' hX' hF'
    let rg := inducedEtaleRingedToposMorphism g hF hF'
    let rf := inducedEtaleRingedToposMorphism f hX hX'
    let σ := (ringedToposIsoSymm (etaleRingedToposCompositionIso i g hX hF hF')).trans
      ((etaleRingedToposTwoCellIso hX hF' c₀).trans
        (etaleRingedToposCompositionIso f i' hX hX' hF'))
    let a := Sheaf.RingedToposMorphism.squareBaseRingMap ri ri' rf rg σ
    ∀ θ, isConormalSectionMap ri.structureMap ri'.structureMap rg a.1 θ → IsIso θ := by
  intro ri ri' rg rf σ a θ hθ
  exact HodgeAtoms.isIso_of_isDmConormalBaseChange hF hX hF' hX' i f g i' c₀ hi hf hc θ
    (isDmConormalBaseChange_of_sectionMap hF hX hF' hX' i f g i' c₀ θ hθ)

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- The action on kernel classes characterizes the canonical conormal base change. -/
theorem traceKernel_conormal_canonical {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c₀ : Cell(F', X; g.vcomp i, i'.vcomp f))
    :
    let ri := inducedEtaleRingedToposMorphism i hX hF
    let ri' := inducedEtaleRingedToposMorphism i' hX' hF'
    let rg := inducedEtaleRingedToposMorphism g hF hF'
    let rf := inducedEtaleRingedToposMorphism f hX hX'
    let σ := (ringedToposIsoSymm (etaleRingedToposCompositionIso i g hX hF hF')).trans
      ((etaleRingedToposTwoCellIso hX hF' c₀).trans
        (etaleRingedToposCompositionIso f i' hX hX' hF'))
    let a := Sheaf.RingedToposMorphism.squareBaseRingMap ri ri' rf rg σ
    ∀ θ, isConormalSectionMap ri.structureMap ri'.structureMap rg a.1 θ ↔
      HEq θ (dmConormalBaseChange hF hX hF' hX' i f g i' c₀) := by
  intro ri ri' rg rf σ a θ
  constructor
  · intro hθ
    exact heq_of_eq $ eq_dmConormalBaseChange_of_isDmConormalBaseChange hF hX hF' hX' i f g i' c₀ θ
      (isDmConormalBaseChange_of_sectionMap hF hX hF' hX' i f g i' c₀ θ hθ)
  · intro he
    have hθ : IsDmConormalBaseChange hF hX hF' hX' i f g i' c₀ θ := by
      have hh := eq_of_heq he
      subst θ
      exact dmConormalBaseChange_spec hF hX hF' hX' i f g i' c₀
    intro V V' p x x' hx
    have hval := hθ V V' p x x' hx
    rw [dmEvaluateDirectImage_homEquiv, dmConormalClass_eq_cotangentKernelSectionClass,
      dmConormalClass_eq_cotangentKernelSectionClass] at hval
    exact hval

end HodgeAtoms.Stack
