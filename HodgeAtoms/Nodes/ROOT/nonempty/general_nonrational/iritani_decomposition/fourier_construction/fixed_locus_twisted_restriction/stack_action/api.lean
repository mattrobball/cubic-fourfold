module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_comparison.api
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

/-- Comparison before realizing the scheme differential on the small etale site. -/
def bigJFixedStackAction
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (V : DifferentialStackModules (schemeStack D.scheme)) (φ : V ⟶ V)
    (s : 𝟙_ (Over SpecC) ⟶ (Torus).X)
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
    ∃ (e : (dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme)).obj U ≅
      V)
    (k : J ≅ dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme)),
    (u.vcomp (actFst (G := T.X) Z.toBase) = schemeStackMap (D.structureMap ≫
      (s ≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).left)) ∧
    (α ≫ (k.app U ≪≫ e).hom ≫ φ = (k.app U ≪≫ e).hom)

private theorem bigJFixed_inverse_conjugate {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {W : C} {U V Z : D}
    (Φ : W ⟶ W) [IsIso Φ] (E : V ≅ G.obj W) (φ : V ⟶ V)
    (he : φ ≫ E.hom = E.hom ≫ G.map Φ)
    (α : U ⟶ U) (k : U ≅ Z) (I : Z ≅ V)
    (ha : α ≫ (k ≪≫ I).hom ≫ φ = (k ≪≫ I).hom) :
    α ≫ (k ≪≫ I ≪≫ E).hom = (k ≪≫ I ≪≫ E).hom ≫ G.map (inv Φ) := by
  let J := k ≪≫ I
  change α ≫ J.hom ≫ φ = J.hom at ha
  change α ≫ k.hom ≫ I.hom ≫ E.hom = (k.hom ≫ I.hom ≫ E.hom) ≫ G.map (inv Φ)
  rw [← Category.assoc k.hom I.hom]
  change α ≫ J.hom ≫ E.hom = (J.hom ≫ E.hom) ≫ G.map (inv Φ)
  apply (cancel_mono (G.map Φ)).mp
  rw [Category.assoc, Category.assoc, ← he, Category.assoc (J.hom ≫ E.hom),
    ← G.map_comp, IsIso.inv_hom_id, G.map_id, Category.comp_id,
    ← Category.assoc J.hom, ← Category.assoc, ha]

/-- Transfer a stack action across an identification of the model and invert
the forward differential to obtain the action in the descent direction. -/
theorem bigJFixed_action_realization
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (V : DifferentialStackModules (schemeStack D.scheme)) (φ : V ⟶ V)
    (s : 𝟙_ (Over SpecC) ⟶ (Torus).X)
    (W : D.scheme.Modules) (Φ : W ⟶ W) [IsIso Φ]
    (E : V ≅ (normalChartEtaleModule D.scheme).obj W)
    (heq : φ ≫ E.hom = E.hom ≫ (normalChartEtaleModule D.scheme).map Φ)
    (hc : bigJFixedStackAction F hF X hX act hTX inc D w V φ s) :
    bigJFixedActionComparison F hF X hX act hTX inc D w W (inv Φ) s := by
  unfold bigJFixedActionComparison
  intro G T Z P P' Ω Ω' p q B hP hT h N d e hd he c ac U H M A
  have hchart := hc d e hd he c ac
  refine hchart.elim ?_
  intro u
  dsimp only
  rintro ⟨I, k, hu, hα⟩
  refine ⟨u, I ≪≫ E, k, hu, ?_⟩
  exact bigJFixed_inverse_conjugate (normalChartEtaleModule D.scheme) Φ E φ heq
    _ (k.app U) I hα

end HodgeAtoms
