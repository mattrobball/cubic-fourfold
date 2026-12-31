module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_data.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_of_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_differentials
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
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

/-- At the separating point, the linearization admits a chart with a fixed
quotient and known action on the conormal pairings. This asks for no
identification of the projector images. -/
def bigJFixedPointData
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (a : Wt → Fin 1 →₀ ℤ)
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
    (C : FiniteLocallyFreeSheaf D.scheme)
    (v : ∀ j, (V j).obj ⟶ (FiniteLocallyFreeSheaf.dual C).obj)
    (p : ∀ j, (FiniteLocallyFreeSheaf.dual C).obj ⟶ (V j).obj)
      (R : D.scheme.Modules) (z : C.obj ⟶ W) (_ : Mono z) (q : W ⟶ R)
      (hz : z ≫ q = 0) (L : W ⟶ W) (T : C.obj ⟶ C.obj)
    (J : DifferentialStackModules (OnBase F).X ⥤ DifferentialStackModules (schemeStack D.scheme))
      (_ : J.PreservesZeroMorphisms)
    (k : J ≅ dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme))
    (α : J.obj U ⟶ J.obj U) (m : (wt) → (J.obj U ⟶ J.obj U)),
    (∀ j, v j ≫ p j = 𝟙 _) ∧ (∑ j, p j ≫ v j = 𝟙 _) ∧
    (∀ j k, j ≠ k → v j ≫ p k = 0) ∧
    (ShortComplex.mk z q hz).Exact ∧ z ≫ L = T ≫ z ∧ L ≫ q = q ∧
    (let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (pre (v j)).app (𝟙_ D.scheme.Modules)
      ∀ j, T ≫ r j = r j ≫ sc (FiniteLocallyFreeSheaf.dual (V j)).obj D.structureMap (a j)) ∧
    (∀ f g : J.obj U ⟶ J.obj U, (∀ b, f ≫ J.map (P b) = g ≫ J.map (P b)) → f = g) ∧
    (α ≫ (k.app U ≪≫ e).hom = (k.app U ≪≫ e).hom ≫ (normalChartEtaleModule D.scheme).map L) ∧
    (∀ b, m b ≫ (k.app U ≪≫ e).hom = (k.app U ≪≫ e).hom ≫
      (normalChartEtaleModule D.scheme).map (sc W D.structureMap b)) ∧
    (∀ b, J.map (P b) ≫ α = J.map (P b) ≫ m b)

/-- The point calculation suffices for every pair of descent cells.
Existence of the action differentials and orthogonality are independent
of the computation on the chart. -/
theorem bigJFixed_ordinary_of_point
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (hw : w.left.IsFiberwiseEquiv)
    (hi : ∀ (U : Scheme.{0}) (k : U ⟶ D.scheme),
        (((w.left.vcomp f).app ⟨op U⟩).toFunctor.obj ⟨⟨k⟩⟩).down.as = k ≫ i.left)
    (a : Wt → Fin 1 →₀ ℤ) (ha : Function.Injective a) (hn : ∀ j, a j ≠ 0)
    (hc : ∀ j, Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
            (-(a j)) = (j : ℤ) • χ)
    (hpoint : bigJFixedPointData F hF X hX act hTX inc D V w a) :
    bigJFixedOrdinaryData F hF X hX act hTX inc D i V χ f := by
  obtain ⟨d, e, hd, he⟩ := bigJFixed_action_differentials X act hX hTX
  refine ⟨d, e, hd, he, ?_⟩
  intro c ac n qn hlin
  obtain ⟨W, hW, E, C, v, p, R, z, hmono, q, hz, L, T, J, hJ, k, α, m, hs, ht,
    ho, hex, hiL, hl, hr, hdet, hα, hm, hact⟩ := hpoint d e hd he c ac n qn hlin
  have hproj := splitTorus_moduleWeightProjectors 1 F hF.1
  exact bigJFixed_ordinary_of_action F hF D i V χ f w hw hi a ha hn hc
    (fun b => moduleWeightProjector 1 F hF.1 _ qn n (Multiplicative.ofAdd b))
    (fun b => hproj.1 _ qn n _) (fun b c h => hproj.2.1 _ qn n _ _ (fun eq =>
      h (congrArg Multiplicative.toAdd eq))) hW E C v p hs ht ho z q hz hex L T hiL hl hr
    J k hdet α m hα hm hact

end HodgeAtoms
