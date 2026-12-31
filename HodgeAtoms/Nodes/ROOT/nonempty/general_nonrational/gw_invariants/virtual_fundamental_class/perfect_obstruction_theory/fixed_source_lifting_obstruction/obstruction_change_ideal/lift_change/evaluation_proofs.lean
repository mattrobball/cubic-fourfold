module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic

public section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

/-- The formulas for a map of ideals and for the evaluation of the induced map of coefficient sheaves do not depend on the chosen proofs of the
side conditions which occur in it. -/
theorem coefficientSheaf_evaluation_congr_proofs
    {S Y T T' Tn : Scheme.{u}} (q : Y ⟶ S) [Smooth q] (b₁ b₂ : T ⟶ S) (i : T ⟶ T') (i' : T ⟶ Tn)
    (α : Tn ⟶ T') (I : T'.Modules) (In : Tn.Modules) (κ : (Scheme.Modules.pullback α).obj I ⟶ In)
    {Q : T.Modules} (e : (Scheme.Modules.pullback i').obj In ⟶ Q)
    (g : (Scheme.Modules.pullback i).obj I ⟶ Q) (p p' : i = i' ≫ α)
    {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T) (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hJ hJ' : ((Scheme.Modules.pullback i).obj I).IsQuasicoherent)
    (hJn hJn' : ((Scheme.Modules.pullback i').obj In).IsQuasicoherent)
    (r₁ r₁' : π ≫ AlgSpace.ofScheme.map b₁ = π ≫ AlgSpace.ofScheme.map b₁)
    (r₂ r₂' : π ≫ AlgSpace.ofScheme.map b₂ = π ≫ AlgSpace.ofScheme.map b₂)
    (hf₁ hf₁' : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map b₁)
    (hf₂ hf₂' : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map b₂)
    (o o' : Presheaf.IsSheaf (Et X)
      (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor))
    (φ : (SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q b₁ ((Scheme.Modules.pullback i).obj I) hJ X
          (π ≫ AlgSpace.ofScheme.map b₁) π r₁ f hf₁) ⟶
      (SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q b₂ ((Scheme.Modules.pullback i').obj In) hJn X
          (π ≫ AlgSpace.ofScheme.map b₂) π r₂ f hf₂))
    (hv : ((Scheme.Modules.pullbackCongr p).hom.app I ≫
      (Scheme.Modules.pullbackComp i' α).inv.app I ≫ (Scheme.Modules.pullback i').map κ) ≫ e = g)
    (h :
      let v : (Scheme.Modules.pullback i).obj I ⟶ (Scheme.Modules.pullback i').obj In :=
        (Scheme.Modules.pullbackCongr p).hom.app I ≫
          (Scheme.Modules.pullbackComp i' α).inv.app I ≫ (Scheme.Modules.pullback i').map κ
      let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
        ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor, o⟩
      let ΩX : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
        quasiCoherentPullback X Y f (HodgeAtoms.schemeDifferentialPair q).1
          (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
      let K : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
        quasiCoherentPullback X T π ((Scheme.Modules.pullback i).obj I) hJ
      let Kn : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
        quasiCoherentPullback X T π ((Scheme.Modules.pullback i').obj In) hJn
      let F := (SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q b₁ ((Scheme.Modules.pullback i).obj I) hJ X
          (π ≫ AlgSpace.ofScheme.map b₁) π r₁ f hf₁)
      ∀ (U : Charts X) (D : F.obj.obj (op U)) (x : ΩX.val.obj (op U)),
        let t := schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom π.hom)
        let eval := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K U D).val.app (op (Over.mk (𝟙 U)))
        let evalNew := (SheafOfModules.ihomObjEquiv (R := OS) ΩX Kn U (φ.hom.app (op U) D)).val.app
          (op (Over.mk (𝟙 U)))
        evalNew x = ULift.up (((Scheme.Modules.pullback t).map v).app ⊤ (eval x).down)) :
      let v : (Scheme.Modules.pullback i).obj I ⟶ (Scheme.Modules.pullback i').obj In :=
        (Scheme.Modules.pullbackCongr p').hom.app I ≫
          (Scheme.Modules.pullbackComp i' α).inv.app I ≫ (Scheme.Modules.pullback i').map κ
      v ≫ e = g ∧
      let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
        ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor, o'⟩
      let ΩX : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
        quasiCoherentPullback X Y f (HodgeAtoms.schemeDifferentialPair q).1
          (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
      let K : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
        quasiCoherentPullback X T π ((Scheme.Modules.pullback i).obj I) hJ'
      let Kn : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
        quasiCoherentPullback X T π ((Scheme.Modules.pullback i').obj In) hJn'
      let F := (SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q b₁ ((Scheme.Modules.pullback i).obj I) hJ' X
          (π ≫ AlgSpace.ofScheme.map b₁) π r₁' f hf₁')
      let Fn := (SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q b₂ ((Scheme.Modules.pullback i').obj In) hJn' X
          (π ≫ AlgSpace.ofScheme.map b₂) π r₂' f hf₂')
      let φ' : F ⟶ Fn := φ
      ∀ (U : Charts X) (D : F.obj.obj (op U)) (x : ΩX.val.obj (op U)),
        let t := schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom π.hom)
        let eval := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K U D).val.app (op (Over.mk (𝟙 U)))
        let evalNew := (SheafOfModules.ihomObjEquiv (R := OS) ΩX Kn U (φ'.hom.app (op U) D)).val.app
          (op (Over.mk (𝟙 U)))
        evalNew x = ULift.up (((Scheme.Modules.pullback t).map v).app ⊤ (eval x).down) := by
  cases proof_irrel p p'
  cases proof_irrel hJ hJ'
  cases proof_irrel hJn hJn'
  cases proof_irrel r₁ r₁'
  cases proof_irrel hf₁ hf₁'
  cases proof_irrel r₂ r₂'
  cases proof_irrel hf₂ hf₂'
  cases proof_irrel o o'
  exact ⟨hv, h⟩

end HodgeAtoms.Stack
