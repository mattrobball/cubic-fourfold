module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_of_evaluation.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_of_evaluation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_detection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_projector_equivariance
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_detection
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

local notation "Torus" => T(ℂ,1)
local notation "SpecC" => Spec (CommRingCat.of ℂ)
open MonoidalClosed MonoidalCategory
local notation "wt" => Fin 1 →₀ ℤ
local notation "sc" M:max p:max b:max => Scheme.Modules.globalSectionsSmul M
  ((p).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((b) 0))))

open Opposite


open scoped Classical
set_option warn.classDefReducibility false in
attribute [local instance] _root_.Child1

/-- The two geometric comparisons after restriction to the point over the
presenting scheme, before taking coefficients of the torus action. -/
def bigJFixedChartLinearization
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (K : D.scheme.Modules) (τ : K ⟶ K)
    : Prop :=
  let G := (Torus).X
  let T := splitTorusOver SpecC (ULift.{0} (Fin 1))
  let Z := OnBase F
  let W := groupSchemeActionProduct T.X Z
  let P : StackOver G.left := ⟨(groupSchemeActionProduct G X).X, actFst (G := G) X.toBase⟩
  let Ω := dmBaseDifferentials hX X.toBase
  let Ω' := dmBaseDifferentials hTX P.toBase
  let p : StackInGroupoids.Hom P.X X.X := groupSchemeActionProjectionPseudofunctor G X
  let q : StackInGroupoids.Hom W.X Z.X := groupSchemeActionProjectionPseudofunctor T.X Z
  let B := trivialDmStackGroupAction T F
  let hP := groupSchemeActionProduct_isDeligneMumford T Z hF.1
  let hT := groupSchemeActionTriple_isDeligneMumford T Z hF.1
  let h : StackInGroupoids.Hom W.X P.X :=
    groupSchemeActionProductChangeGroup (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z ≫
      (groupSchemeActionProductMap G inc).left
  let N := (dmModulePullback inc.left hX hF.1).obj Ω
  ∀ (d : (dmModulePullback p hX hTX).obj Ω ≅ Ω')
    (e : (dmModulePullback act.smul hX hTX).obj Ω ≅ Ω'),
    DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford SpecC) hX
      (schemeStack_isDeligneMumford G.left) hTX X.toBase P.toBase p d.hom →
    DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford SpecC) hX
      (schemeStack_isDeligneMumford G.left) hTX X.toBase P.toBase act.smul e.hom →
    ∀ (c : (q ≫ inc.left : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ h ≫ p)
      (ac : (B.smul ≫ inc.left : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ h ≫ act.smul),
    let U := N
    let H := dmModulePullback q hF.1 hP
    let M := H.obj U
    let A : M ≅ M := fixedModuleDescentIso inc.left h p act.smul q B.smul c ac
      hX hF.1 hTX hP Ω (d ≪≫ e.symm) ≪≫
      (dmModulePullbackCongr hF.1 hP (trivialDmStackGroupAction_smul_eq_proj T F)).app U
    ∃ u : StackInGroupoids.Hom (schemeStack D.scheme) W.X,
    let R := dmModulePullback u hP (schemeStack_isDeligneMumford D.scheme)
    let J := H ⋙ R
    let α := R.map A.hom
    let m := fun b : Fin 1 →₀ ℤ => R.map ((λ_ M).inv ≫
      (splitTorusMonomialMultiplication Z (Multiplicative.ofAdd b) ▷ M) ≫ (λ_ M).hom)
    ∃ (W : D.scheme.Modules) (_ : SheafOfModules.isFiniteLocallyFree D.scheme.ringCatSheaf W)
    (e : (dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme)).obj U ≅
      (normalChartEtaleModule D.scheme).obj W)
      (R : D.scheme.Modules) (z : K ⟶ W) (_ : Mono z) (q : W ⟶ R)
      (hz : z ≫ q = 0) (L : W ⟶ W)
    (k : J ≅ dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme)),
    (ShortComplex.mk z q hz).Exact ∧ z ≫ L = τ ≫ z ∧ L ≫ q = q ∧
    (α ≫ (k.app U ≪≫ e).hom = (k.app U ≪≫ e).hom ≫ (normalChartEtaleModule D.scheme).map L) ∧
    (∀ b, m b ≫ (k.app U ≪≫ e).hom = (k.app U ≪≫ e).hom ≫
      (normalChartEtaleModule D.scheme).map (sc W D.structureMap b))

/-- Apply detection to the ordinary linearization, leaving the action
differential and the pullback of monomials to be computed geometrically. -/
theorem bigJFixed_torus_chart
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (K : D.scheme.Modules) (τ : K ⟶ K)
    (hgeo : bigJFixedChartLinearization F hF X hX act hTX inc D w K τ) :
    bigJFixedChartAction F hF X hX act hTX inc D w K τ := by
  unfold bigJFixedChartAction
  intro G T Z W P Ω Ω' p q B hP hT h N d e hd he c ac n qn hlin
  have hchart := hgeo d e hd he c ac
  refine hchart.elim ?_
  intro u
  dsimp only
  rintro ⟨V, hV, E, R, z, hz, f, hw, L, k, hex, hi, hl, hα, hm⟩
  let H := dmModulePullback q hF.1 hP
  let M := H.obj N
  let hD := schemeStack_isDeligneMumford D.scheme
  let A : M ≅ M := n.lin ≪≫
    (dmModulePullbackCongr hF.1 hP (trivialDmStackGroupAction_smul_eq_proj T F)).app N
  let R' := dmModulePullback u hP hD
  let J := H ⋙ R'
  let m := fun b : Fin 1 →₀ ℤ => R'.map ((λ_ M).inv ≫
    (splitTorusMonomialMultiplication Z (Multiplicative.ofAdd b) ▷ M) ≫ (λ_ M).hom)
  let Q := fun i => moduleWeightProjector 1 F hF.1 N qn n i
  have ho : ∀ i j, Q i ≫ Q j = if i = j then Q i else 0 := by
    intro i j
    refine (moduleWeightProjector_comp 1 F hF.1 N qn n i j).trans ?_
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  let Z' : StackOver SpecC := ⟨Z.X, Z.toBase⟩
  have htest := bigJFixed_pullback_detection 1 Z' hF.1 N qn Q ho A
    (fun i => moduleWeightProjector_def 1 F hF.1 N qn n i) hD u
  have hdet := htest.1
  have hval := htest.2
  have : H.Additive := dmModulePullback_additive q hF.1 hP
  have : R'.Additive := dmModulePullback_additive u hP hD
  refine ⟨V, hV, E, R, z, hz, f, hw, L, J, inferInstanceAs (H ⋙ R').PreservesZeroMorphisms,
    k, R'.map A.hom, m, hex, hi, hl, ?_, ?_, hm, fun b => hval (Multiplicative.ofAdd b)⟩
  · exact fun f g hfg => hdet f g (fun i => hfg i.toAdd)
  · have eq := congrArg (fun x => x ≪≫ (dmModulePullbackCongr hF.1 hP
        (trivialDmStackGroupAction_smul_eq_proj T F)).app N) hlin
    change A = _ at eq
    rw [eq]
    exact hα

end HodgeAtoms
