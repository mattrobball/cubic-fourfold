module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change.composite.api
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change.composite.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_square_underlying

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

attribute [local irreducible] modulePullback moduleDirectImage

/-- Taking adjoints of a pullback around a square gives the opposite
direct image comparison, including both compositors. -/
theorem squareComparison_homEquiv
    {C₁ C₂ C₃ C₄ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃] [Category.{u + 1} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₄ AddCommGrpCat.{u + 1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
    {z : Sheaf.RingedToposMorphism R₁ R₂} {e' : Sheaf.RingedToposMorphism R₂ R₃}
    {e : Sheaf.RingedToposMorphism R₁ R₄} {i : Sheaf.RingedToposMorphism R₄ R₃}
    (s : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp z e')
      (Sheaf.RingedToposMorphism.comp e i))
    (M : SheafOfModules.{u+1} (ringCatSheaf R₁))
    (L : SheafOfModules.{u+1} (ringCatSheaf R₂))
    (A : SheafOfModules.{u+1} (ringCatSheaf R₄))
    (B : SheafOfModules.{u+1} (ringCatSheaf R₃))
    (m : (modulePullback _ _ i).obj A ⟶ B)
    (v : (modulePullback _ _ z).obj M ⟶ L)
    (w : L ⟶ (modulePullback _ _ z).obj M)
    (hw : v ≫ w = 𝟙 _)
    (c : (modulePullback _ _ e').obj L ⟶
      (modulePullback _ _ i).obj ((modulePullback _ _ e).obj M))
    (hc : c = (modulePullback _ _ e').map w ≫ squareComparison s M)
    (t : (modulePullback _ _ e).obj M ⟶ A)
    :
    (modulePullbackDirectImageAdjunction _ _ z).homEquiv M ((moduleDirectImage e').obj B)
      (v ≫ (modulePullbackDirectImageAdjunction _ _ e').homEquiv L B
        (c ≫
          (modulePullback _ _ i).map t ≫ m)) =
    (modulePullbackDirectImageAdjunction _ _ e).homEquiv M A t ≫
      (moduleDirectImage e).map ((modulePullbackDirectImageAdjunction _ _ i).homEquiv A B m) ≫
      (moduleDirectImageCompIso e i ≪≫ moduleDirectImageTwoIso s ≪≫
        (moduleDirectImageCompIso z e').symm).hom.app B := by
  subst c
  rw [Category.assoc, Adjunction.homEquiv_naturality_left, reassoc_of% hw]
  have h := modulePullback_square_transpose z e' e i s M B ((modulePullback _ _ i).map t ≫ m)
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv] at h
  dsimp only [Equiv.trans_apply, Functor.comp_obj] at h
  conv at h =>
    rhs
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  unfold squareComparison
  rw [← cancel_mono ((moduleDirectImageCompIso z e').hom.app B), h]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

end HodgeAtoms.Stack
