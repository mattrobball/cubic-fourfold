module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_congr_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_pullback_iso
public import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward

public section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Abstract sectionwise evaluation of `(restrictScalars eS.inv).mapIso (nFoldCongrIso S eX k ≪≫ ψ ≪≫ fIso)`
on a pure diagonal tensor power section, matching `g₀ ≫ g₁ ≫ nFoldDiagSheaf S E k ≫ underS.map (ψ.hom ≫ fIso.hom)`. -/
theorem rhs_nFoldCongr_comp_apply
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (S : Sheaf K CommRingCat.{w})
    {R_str : Sheaf K RingCat.{w}} (eS : ringCatSheaf S ≅ R_str)
    {E P P' : SheafOfModules.{w} (ringCatSheaf S)} (k : ℕ)
    (ψ : (TauCeti.SheafOfModules.nFoldSheafTensorPower S E k).1 ≅ P)
    (fIso : P ≅ P')
    {T₀ T₁ : Sheaf K (Type w)}
    (g₀ : T₀ ⟶ T₁)
    (g₁ : T₁ ⟶ (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).obj E)
    (w : Dᵒᵖ) (z : T₀.obj.obj w)
    (sec : ((SheafOfModules.restrictScalars.{w} eS.hom).obj
      ((SheafOfModules.restrictScalars.{w} eS.inv).obj E)).val.obj w)
    (hsec : sec = g₁.hom.app w (g₀.hom.app w z)) :
    let eX := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId eS.hom eS.inv eS.hom_inv_id E
    let ι := (SheafOfModules.restrictScalars.{w} eS.inv).mapIso
      (nFoldCongrIso S eX k ≪≫ ψ ≪≫ fIso)
    let underS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
    (ι.hom.val.app w).hom
        ((TauCeti.SheafOfModules.nFoldSheafTensorPower S
          ((SheafOfModules.restrictScalars.{w} eS.hom).obj
            ((SheafOfModules.restrictScalars.{w} eS.inv).obj E)) k).2 w (fun _ => sec)) =
      ((g₀ ≫ g₁ ≫ nFoldDiagSheaf S E k ≫ underS.map (ψ.hom ≫ fIso.hom)).hom.app w) z := by
  dsimp only
  let eX := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId eS.hom eS.inv eS.hom_inv_id E
  refine (restrictScalars_mapIso_comp3_hom_apply eS.inv
    (nFoldCongrIso S eX k) ψ fIso w _).trans ?_
  refine Eq.trans ?_ (sheaf_comp4_under_apply S g₀ g₁ (nFoldDiagSheaf S E k)
    ψ.hom fIso.hom w z).symm
  let val : E.val.obj w := g₁.hom.app w (g₀.hom.app w z)
  rw [nFoldCongrIso_pureTensor S eX k w (fun _ => sec)]
  refine congrArg (fun u => (fIso.hom.val.app w).hom ((ψ.hom.val.app w).hom u)) ?_
  refine Eq.trans ?_ (nFoldDiagSheaf_hom_app_apply S E k w val).symm
  exact congrArg ((TauCeti.SheafOfModules.nFoldSheafTensorPower S E k).2 w)
    (funext fun _ => hsec)

end HodgeAtoms.Stack
