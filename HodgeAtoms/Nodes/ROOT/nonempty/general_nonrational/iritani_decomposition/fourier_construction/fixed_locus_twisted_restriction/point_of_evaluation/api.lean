module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_of_point.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_of_point.api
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


/-- Compatibility of evaluation with the single point action on the
conormal sequence, without choosing any normal weight summands. -/
def bigJFixedChartAction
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
      (ac : (B.smul ≫ inc.left : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ h ≫ act.smul)
      (n : DmStackModuleLinearization SpecC T.X hF.1 B hP hT N)
      (qn : SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) N),
      n.lin = fixedModuleDescentIso inc.left h p act.smul q B.smul c ac
        hX hF.1 hTX hP Ω (d ≪≫ e.symm) →
    let U := N
    let P := fun b : Fin 1 →₀ ℤ => moduleWeightProjector 1 F hF.1 N qn n (Multiplicative.ofAdd b)
    ∃ (W : D.scheme.Modules) (_ : SheafOfModules.isFiniteLocallyFree D.scheme.ringCatSheaf W)
    (e : (dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme)).obj U ≅
      (normalChartEtaleModule D.scheme).obj W)
      (R : D.scheme.Modules) (z : K ⟶ W) (_ : Mono z) (q : W ⟶ R)
      (hz : z ≫ q = 0) (L : W ⟶ W)
    (J : DifferentialStackModules (OnBase F).X ⥤ DifferentialStackModules (schemeStack D.scheme))
      (_ : J.PreservesZeroMorphisms)
    (k : J ≅ dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme))
    (α : J.obj U ⟶ J.obj U) (m : (wt) → (J.obj U ⟶ J.obj U)),
    (ShortComplex.mk z q hz).Exact ∧ z ≫ L = τ ≫ z ∧ L ≫ q = q ∧
    (∀ f g : J.obj U ⟶ J.obj U, (∀ b, f ≫ J.map (P b) = g ≫ J.map (P b)) → f = g) ∧
    (α ≫ (k.app U ≪≫ e).hom = (k.app U ≪≫ e).hom ≫ (normalChartEtaleModule D.scheme).map L) ∧
    (∀ b, m b ≫ (k.app U ≪≫ e).hom = (k.app U ≪≫ e).hom ≫
      (normalChartEtaleModule D.scheme).map (sc W D.structureMap b)) ∧
    (∀ b, J.map (P b) ≫ α = J.map (P b) ≫ m b)


/-- Insert a splitting of the dual of the conormal module into the
single point comparison. -/
theorem bigJFixed_point_of_evaluation
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (a : Wt → Fin 1 →₀ ℤ)
    (C : FiniteLocallyFreeSheaf D.scheme) (τ : C.obj ⟶ C.obj)
    (v : ∀ j, (V j).obj ⟶ C.dual.obj) (p : ∀ j, C.dual.obj ⟶ (V j).obj)
    (hs : ∀ j, v j ≫ p j = 𝟙 _) (ho : ∀ j k, j ≠ k → v j ≫ p k = 0)
    (ht : ∑ j, p j ≫ v j = 𝟙 _)
    (hr : let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (pre (v j)).app (𝟙_ D.scheme.Modules)
      ∀ j, τ ≫ r j = r j ≫ sc (V j).dual.obj D.structureMap (a j))
    (h : bigJFixedChartAction F hF X hX act hTX inc D w C.obj τ) :
    bigJFixedPointData F hF X hX act hTX inc D V w a := by
  unfold bigJFixedPointData
  intro G T Z W P Ω Ω' pr q B hP hT g N d e hd he c ac n qn hn
  obtain ⟨W', hW, E, R, z, hmono, q', hz, L, J, hJ, k, α, m,
    hex, hiL, hl, hdet, hα, hm, hact⟩ := h d e hd he c ac n qn hn
  exact ⟨W', hW, E, C, v, p, R, z, hmono, q', hz, L, τ, J, hJ, k, α, m,
    hs, ht, ho, hex, hiL, hl, hr, hdet, hα, hm, hact⟩

end HodgeAtoms
