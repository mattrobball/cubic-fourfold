module
public import Mathlib.CategoryTheory.Adjunction.Mates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
public import Mathlib.CategoryTheory.Sites.Continuous

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ u

/-- Transposing a composite across a mate square agrees with transposing before restriction. -/
theorem mateTransposeComp
    {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) {G : C ⥤ E} {H : D ⥤ F}
    (β : TwoSquare R₁ H G R₂) (A : C) (B : D) (T : F)
    (v : L₁.obj A ⟶ B) (w : H.obj B ⟶ T) :
    a₂.homEquiv (G.obj A) T (((mateEquiv a₁ a₂).symm β).app A ≫ H.map v ≫ w) =
      G.map (a₁.homEquiv A B v) ≫ β.app B ≫ R₂.map w := by
  simp only [Adjunction.homEquiv_apply, Functor.map_comp, Category.assoc]
  have hm := unit_mateEquiv_symm a₁ a₂ β A
  have hn := β.naturality v
  simp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map] at hm hn
  rw [← Category.assoc (a₂.unit.app (G.obj A)), ← hm]
  simp only [Category.assoc]
  rw [← Category.assoc (β.app (L₁.obj A)), ← hn]
  simp only [Category.assoc]

/-- A ring-sheaf version of the mate-transpose identity, after forgetting rings. -/
theorem ringedMateTranspose
    {CY CX DY DX : Type (u + 1)} [SmallCategory CY] [SmallCategory CX]
    [SmallCategory DY] [SmallCategory DX]
    {JY : GrothendieckTopology CY} {JX : GrothendieckTopology CX}
    {KY : GrothendieckTopology DY} {KX : GrothendieckTopology DX}
    (g : GeometricMorphism JY JX) (gn : GeometricMorphism KY KX)
    (FY : DY ⥤ CY) [FY.IsContinuous KY JY]
    (FX : DX ⥤ CX) [FX.IsContinuous KX JX]
    (eStar : g.R ⋙ FY.sheafPushforwardContinuous (Type (u + 1)) KY JY ⟶
      FX.sheafPushforwardContinuous (Type (u + 1)) KX JX ⋙ gn.R)
    (A : Sheaf JY CommRingCat.{u + 1}) (B : Sheaf JX CommRingCat.{u + 1})
    (C : Sheaf KX CommRingCat.{u + 1})
    (α : (ringedInverseImage gn).obj
      ((FY.sheafPushforwardContinuous CommRingCat.{u + 1} KY JY).obj A) ⟶
      (FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).obj ((ringedInverseImage g).obj A))
    (d : (ringedInverseImage g).obj A ⟶ B)
    (k : (FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).obj B ⟶ C)
    (hα : (sheafCompose KX (forget CommRingCat.{u + 1})).map α =
      ((mateEquiv g.adj gn.adj).symm eStar).app
        ((sheafCompose JY (forget CommRingCat.{u + 1})).obj A)) :
    (sheafCompose KY (forget CommRingCat.{u + 1})).map
      ((RingedToposMorphism.ringedInverseDirectAdjunction gn).homEquiv _ _
        (α ≫ (FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).map d ≫ k)) =
    (FY.sheafPushforwardContinuous (Type (u + 1)) KY JY).map
      ((sheafCompose JY (forget CommRingCat.{u + 1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B d)) ≫
      eStar.app ((sheafCompose JX (forget CommRingCat.{u + 1})).obj B) ≫
      gn.R.map ((sheafCompose KX (forget CommRingCat.{u + 1})).map k) := by
  let qY := sheafCompose JY (forget CommRingCat.{u + 1})
  let qX := sheafCompose JX (forget CommRingCat.{u + 1})
  let qKY := sheafCompose KY (forget CommRingCat.{u + 1})
  let qK := sheafCompose KX (forget CommRingCat.{u + 1})
  let resY := FY.sheafPushforwardContinuous (Type (u + 1)) KY JY
  let resX := FX.sheafPushforwardContinuous (Type (u + 1)) KX JX
  let resXCR := FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX
  have hleft := RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget
    gn _ C (α ≫ resXCR.map d ≫ k)
  have hright := RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget g A B d
  have hres : qK.map (resXCR.map d) = resX.map (qX.map d) := by rfl
  rw [hleft, hright]
  simp only [Functor.map_comp, hα, hres]
  exact mateTransposeComp g.adj gn.adj eStar (qY.obj A) (qX.obj B) (qK.obj C)
    (qX.map d) (qK.map k)

/-- Compare two adjoint maps using their images after a faithful functor and an isomorphism. -/
theorem adjunction_compare_of_iso
    {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (Q : C ⥤ E) [Q.Faithful]
    (A B : C) (T : D) (i : A ≅ B) (p q : L.obj A ⟶ T)
    (l : Q.obj A ⟶ Q.obj (R.obj T)) (r : Q.obj B ⟶ Q.obj (R.obj T))
    (hp : Q.map (adj.homEquiv A T p) = l)
    (hq : Q.map (adj.homEquiv A T q) = Q.map i.hom ≫ r)
    (hpre : Q.map i.inv ≫ l = r) : p = q := by
  apply (adj.homEquiv A T).injective
  apply Q.map_injective
  rw [hp, hq]
  exact ((Q.mapIso i).symm.eq_inv_comp).2 hpre

/-- Compare a transported ring-sheaf map with an adjoint after forgetting rings. -/
theorem ringedMate_compare_of_iso
    {CY CX DY DX : Type (u + 1)} [SmallCategory CY] [SmallCategory CX]
    [SmallCategory DY] [SmallCategory DX]
    {JY : GrothendieckTopology CY} {JX : GrothendieckTopology CX}
    {KY : GrothendieckTopology DY} {KX : GrothendieckTopology DX}
    (g : GeometricMorphism JY JX) (gn : GeometricMorphism KY KX)
    (FY : DY ⥤ CY) [FY.IsContinuous KY JY]
    (FX : DX ⥤ CX) [FX.IsContinuous KX JX]
    (eStar : g.R ⋙ FY.sheafPushforwardContinuous (Type (u + 1)) KY JY ⟶
      FX.sheafPushforwardContinuous (Type (u + 1)) KX JX ⋙ gn.R)
    (A : Sheaf JY CommRingCat.{u + 1}) (B : Sheaf JX CommRingCat.{u + 1})
    (C : Sheaf KX CommRingCat.{u + 1}) (A' : Sheaf KY CommRingCat.{u + 1})
    (α : (ringedInverseImage gn).obj
      ((FY.sheafPushforwardContinuous CommRingCat.{u + 1} KY JY).obj A) ⟶
      (FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).obj ((ringedInverseImage g).obj A))
    (d : (ringedInverseImage g).obj A ⟶ B)
    (k : (FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).obj B ⟶ C)
    (i : (FY.sheafPushforwardContinuous CommRingCat.{u + 1} KY JY).obj A ≅ A')
    (s : (ringedInverseImage gn).obj A' ⟶ C)
    (r : (sheafCompose KY (forget CommRingCat.{u + 1})).obj A' ⟶
      (sheafCompose KY (forget CommRingCat.{u + 1})).obj ((ringedDirectImage gn).obj C))
    (hα : (sheafCompose KX (forget CommRingCat.{u + 1})).map α =
      ((mateEquiv g.adj gn.adj).symm eStar).app
        ((sheafCompose JY (forget CommRingCat.{u + 1})).obj A))
    (hq : (sheafCompose KY (forget CommRingCat.{u + 1})).map
      ((RingedToposMorphism.ringedInverseDirectAdjunction gn).homEquiv _ _
        ((ringedInverseImage gn).map i.hom ≫ s)) =
      (sheafCompose KY (forget CommRingCat.{u + 1})).map i.hom ≫ r)
    (hpre : (sheafCompose KY (forget CommRingCat.{u + 1})).map i.inv ≫
      ((FY.sheafPushforwardContinuous (Type (u + 1)) KY JY).map
        ((sheafCompose JY (forget CommRingCat.{u + 1})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B d)) ≫
        eStar.app ((sheafCompose JX (forget CommRingCat.{u + 1})).obj B) ≫
        gn.R.map ((sheafCompose KX (forget CommRingCat.{u + 1})).map k)) = r) :
    α ≫ (FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).map d ≫ k =
      (ringedInverseImage gn).map i.hom ≫ s := by
  let Q := sheafCompose KY (forget CommRingCat.{u + 1})
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction gn
  exact adjunction_compare_of_iso adj Q _ _ _ i _ _ _ r
    (ringedMateTranspose g gn FY FX eStar A B C α d k hα) hq hpre

/-- Compare ring-sheaf maps through their adjoint transposes. -/
theorem ringedMate_compare_of_transpose
    {CY CX DY DX : Type (u + 1)} [SmallCategory CY] [SmallCategory CX]
    [SmallCategory DY] [SmallCategory DX]
    {JY : GrothendieckTopology CY} {JX : GrothendieckTopology CX}
    {KY : GrothendieckTopology DY} {KX : GrothendieckTopology DX}
    (g : GeometricMorphism JY JX) (gn : GeometricMorphism KY KX)
    (FY : DY ⥤ CY) [FY.IsContinuous KY JY]
    (FX : DX ⥤ CX) [FX.IsContinuous KX JX]
    (eStar : g.R ⋙ FY.sheafPushforwardContinuous (Type (u + 1)) KY JY ⟶
      FX.sheafPushforwardContinuous (Type (u + 1)) KX JX ⋙ gn.R)
    (A : Sheaf JY CommRingCat.{u + 1}) (B : Sheaf JX CommRingCat.{u + 1})
    (C : Sheaf KX CommRingCat.{u + 1}) (A' : Sheaf KY CommRingCat.{u + 1})
    (α : (ringedInverseImage gn).obj
      ((FY.sheafPushforwardContinuous CommRingCat.{u + 1} KY JY).obj A) ⟶
      (FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).obj ((ringedInverseImage g).obj A))
    (d : (ringedInverseImage g).obj A ⟶ B)
    (k : (FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).obj B ⟶ C)
    (i : (FY.sheafPushforwardContinuous CommRingCat.{u + 1} KY JY).obj A ≅ A')
    (s : (ringedInverseImage gn).obj A' ⟶ C)
    (hα : (sheafCompose KX (forget CommRingCat.{u + 1})).map α =
      ((mateEquiv g.adj gn.adj).symm eStar).app
        ((sheafCompose JY (forget CommRingCat.{u + 1})).obj A))
    (hpre : (sheafCompose KY (forget CommRingCat.{u + 1})).map i.inv ≫
      ((FY.sheafPushforwardContinuous (Type (u + 1)) KY JY).map
        ((sheafCompose JY (forget CommRingCat.{u + 1})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B d)) ≫
        eStar.app ((sheafCompose JX (forget CommRingCat.{u + 1})).obj B) ≫
        gn.R.map ((sheafCompose KX (forget CommRingCat.{u + 1})).map k)) =
      (sheafCompose KY (forget CommRingCat.{u + 1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction gn).homEquiv A' C s)) :
    α ≫ (FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).map d ≫ k =
      (ringedInverseImage gn).map i.hom ≫ s := by
  let Q := sheafCompose KY (forget CommRingCat.{u + 1})
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction gn
  have hq : Q.map (adj.homEquiv _ _ ((ringedInverseImage gn).map i.hom ≫ s)) =
      Q.map i.hom ≫ Q.map (adj.homEquiv A' C s) := by
    rw [adj.homEquiv_naturality_left, Q.map_comp]
  exact ringedMate_compare_of_iso g gn FY FX eStar A B C A' α d k i s
    (Q.map (adj.homEquiv A' C s)) hα hq hpre

end HodgeAtoms.Stack
