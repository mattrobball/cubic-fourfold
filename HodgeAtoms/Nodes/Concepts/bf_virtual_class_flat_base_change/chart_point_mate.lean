module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_direct_image_mate

public section

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise form of the direct-image comparison around a ringed square. -/
theorem chartPointMate_square
    {C₀ C₁ D₀ D₁ : Type u} [SmallCategory C₀] [SmallCategory C₁] [SmallCategory D₀]
    [SmallCategory D₁]
    {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
    {K₀ : GrothendieckTopology D₀} {K₁ : GrothendieckTopology D₁}
    [J₀.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K₀.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J₀ AddCommGrpCat.{u}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify J₁ AddCommGrpCat.{u}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K₀ AddCommGrpCat.{u}] [K₀.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K₁ AddCommGrpCat.{u}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R₀ : Sheaf J₀ CommRingCat.{u}} {R₁ : Sheaf J₁ CommRingCat.{u}}
    {S₀ : Sheaf K₀ CommRingCat.{u}} {S₁ : Sheaf K₁ CommRingCat.{u}}
    (g : RingedToposMorphism R₀ R₁) (v' : RingedToposMorphism R₁ S₁)
    (v : RingedToposMorphism R₀ S₀) (g' : RingedToposMorphism S₀ S₁)
    (e : RingedToposMorphism.Iso (RingedToposMorphism.comp g v') (RingedToposMorphism.comp v g'))
    {A : SheafOfModules.{u} (ringCatSheaf S₀)} {N : SheafOfModules.{u} (ringCatSheaf S₁)}
    (m : A ⟶ (moduleDirectImage g').obj N) :
    let W0 := SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{u})
    let W' := SheafOfModules.toSheaf (ringCatSheaf S₁) ⋙ sheafCompose K₁ (forget AddCommGrpCat.{u})
    ∃ k : (moduleDirectImage v).obj A ⟶ (moduleDirectImage g).obj ((moduleDirectImage v').obj N),
      ∀ (W : C₀ᵒᵖ) (s : ((moduleDirectImage v).obj A).val.obj W),
        HEq ((e.toGeometricIso.beta.inv.app (W'.obj N)).hom.app W
          ((v.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying g')).hom.app N)).hom.app W
            ((v.geometric.R.map (W0.map m)).hom.app W
              (((eqToIso (moduleDirectImage_comp_underlying v)).hom.app A).hom.app W s)))) (k.val.app W s) := by
  intro W0 W'
  obtain ⟨k, hk⟩ := exists_moduleDirectImage_square_mate g v' v g' e m
  have hg : (eqToIso (moduleDirectImage_comp_underlying g)).hom.app
      ((moduleDirectImage v').obj N) = 𝟙 _ := by ext a x; rfl
  have hv : (eqToIso (moduleDirectImage_comp_underlying v')).hom.app N = 𝟙 _ := by ext a x; rfl
  rw [hg, hv] at hk
  erw [g.geometric.R.map_id] at hk
  refine ⟨k, ?_⟩
  intro W s
  exact heq_of_eq (congrArg (fun f => f.hom.app W s) hk.symm)

end HodgeAtoms.Stack
