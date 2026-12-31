module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
  (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

/-- The value on a function of the derivation represented by an étale coefficient
section, obtained by evaluation on its universal differential. -/
def derivationValue
    {S T Y : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map b)
    (J : T.Modules) (hJ : J.IsQuasicoherent) (A : Charts X) :
    let M := coefficientSheaf q b J hJ X (π ≫ AlgSpace.ofScheme.map b) π rfl f hf
    let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
    let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
    ((SheafOfModules.toSheaf (O X)).obj M).obj.obj (op A) →
      ∀ (U : Y.Opens), ⊤ ≤ fA ⁻¹ᵁ U →
        Γ(Y, U) → Γ((Scheme.Modules.pullback πA).obj J, ⊤) := by
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  let d := (HodgeAtoms.schemeDifferentialPair q).2
  let S := (ofAlgSpace X).toSchPseudofunctor
  let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf S, (Presheaf.isSheaf_iff_isSheaf_comp _ _
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (private_decl% (chartRealizationStructureRingPresheaf_isSheaf X))⟩
  let N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
    quasiCoherentPullback X Y f Ω
      (private_decl% (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q))
  let K : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
    quasiCoherentPullback X T π J hJ
  intro M fA πA D U hU x
  let M' : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) := M
  let ev := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf OS).obj)).unit.app
      (N.val ⊗ M'.val)) ≫ ((N.tensorUnderlyingIso M').inv ≫ (ihom.ev N).app K).val
  let dx := ((Scheme.Modules.pullback fA).obj Ω).val.map (homOfLE hU).op
    (((Scheme.Modules.pullbackPushforwardAdjunction fA).unit.app Ω).app U (d.d x))
  let y : ULift.{u + 1} Γ((Scheme.Modules.pullback πA).obj J, ⊤) :=
    (ev.app (op A)).hom (TensorProduct.tmul _ (ULift.up dx) D)
  exact y.down

end HodgeAtoms.Stack
