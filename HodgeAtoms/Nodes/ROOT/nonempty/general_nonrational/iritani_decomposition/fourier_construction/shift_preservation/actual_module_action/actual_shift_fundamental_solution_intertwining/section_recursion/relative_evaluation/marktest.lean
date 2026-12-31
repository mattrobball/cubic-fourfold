module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.paste
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_compatibility

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
set_option cleanup.letToHave false in

theorem seidelSectionUnit {M U X : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hX : IsDeligneMumford X)
    {π : St U ⟶ St M} {σ : St M ⟶ St U} (g : St X ⟶ St M) (r : σ ≫ π ≅ 𝟙 _)
    (K : DerivedCategory (DifferentialStackModules M)) :
    let δ := Bicategory.associator g σ π ≪≫ Bicategory.whiskerLeftIso g r ≪≫
      Bicategory.rightUnitor g ≪≫ (Bicategory.leftUnitor g).symm
    let u := (dmDerivedPullbackCompIso π σ hM hU hM).symm ≪≫
      dmEtaleDerivedTwoMorphism hM hM r ≪≫ dmDerivedPullbackIdentityIso M hM
    (dmDerivedPullbackCompIso π (g ≫ σ) hM hU hX).inv.app K ≫
      (dmEtaleDerivedTwoMorphism hM hX δ).hom.app K ≫
      (dmDerivedPullbackCompIso g (𝟙 (St X)) hM hX hX).hom.app K =
    (dmDerivedPullbackCompIso σ g hU hM hX).hom.app ((dmStackDerivedPullback π hM hU).obj K) ≫
      (dmStackDerivedPullback g hM hX).map (u.hom.app K) ≫
      (dmDerivedPullbackIdentityIso X hX).inv.app ((dmStackDerivedPullback g hM hX).obj K) := by
  intro δ u
  have h₁ := dmDerivedPullbackCompIso_assoc_app hM hU hM hX π σ g K
  have h₂ := dmDerivedPullbackCompIso_whiskerLeft_app hM hM hX g r K
  have h₃ := dmDerivedPullback_rightLeftUnit_app hM hX g K
  let c := dmDerivedPullbackCompIso π (g ≫ σ) hM hU hX
  rw [← Iso.inv_hom_id_app_assoc c K ((dmDerivedPullbackCompIso σ g hU hM hX).hom.app _ ≫ _),
    ← Category.assoc (c.hom.app K), ← h₁]
  dsimp only [u, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp, Category.assoc]
  rw [← h₃, ← reassoc_of% h₂, Iso.hom_inv_id_app_assoc]
  unfold δ
  rw [dmEtaleDerivedTwoMorphism_trans_app hM hX (Bicategory.associator g σ π),
    dmEtaleDerivedTwoMorphism_trans_app hM hX (Bicategory.whiskerLeftIso g r)]
  simp only [Category.assoc]
  rfl

set_option cleanup.letToHave false in
theorem seidelMarkedPaste {M U X V : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hX : IsDeligneMumford X) (hV : IsDeligneMumford V)
    {π : St U ⟶ St M} {σ : St M ⟶ St U} {g : St X ⟶ St M}
    {f : St V ⟶ St U} {t : St V ⟶ St X} {m : St X ⟶ St V}
    (r : σ ≫ π ≅ 𝟙 _) (α : g ≫ σ ≅ m ≫ f) (β : 𝟙 (St X) ≅ m ≫ t)
    (δ : f ≫ π ≅ t ≫ g) (hg : Subsingleton (g ⟶ g))
    (K : DerivedCategory (DifferentialStackModules M)) :
    let u := (dmDerivedPullbackCompIso π σ hM hU hM).symm ≪≫
      dmEtaleDerivedTwoMorphism hM hM r ≪≫ dmDerivedPullbackIdentityIso M hM
    let a := (dmDerivedPullbackCompIso σ g hU hM hX).symm ≪≫
      dmEtaleDerivedTwoMorphism hU hX α ≪≫ dmDerivedPullbackCompIso f m hU hV hX
    let b := (dmDerivedPullbackIdentityIso X hX).symm ≪≫
      dmEtaleDerivedTwoMorphism hX hX β ≪≫ dmDerivedPullbackCompIso t m hX hV hX
    let e := (dmDerivedPullbackCompIso π f hM hU hV).symm ≪≫
      dmEtaleDerivedTwoMorphism hM hV δ ≪≫ dmDerivedPullbackCompIso g t hM hX hV
    (dmStackDerivedPullback g hM hX).map (u.hom.app K) ≫
      b.hom.app ((dmStackDerivedPullback g hM hX).obj K) =
      a.hom.app ((dmStackDerivedPullback π hM hU).obj K) ≫
        (dmStackDerivedPullback m hV hX).map (e.hom.app K) := by
  intro u a b e
  let d := Bicategory.associator g σ π ≪≫ Bicategory.whiskerLeftIso g r ≪≫
    Bicategory.rightUnitor g ≪≫ (Bicategory.leftUnitor g).symm
  let z := Bicategory.whiskerRightIso β g ≪≫ Bicategory.associator m t g
  have hp := seidelChartPaste hM hU hX hV hX α β δ d (by
    apply Iso.ext
    apply (Iso.homCongr (d ≪≫ Bicategory.leftUnitor g)
      (z.symm ≪≫ Bicategory.leftUnitor g)).injective
    exact hg.elim _ _) K
  have hu := seidelSectionUnit hM hU hX g r K
  dsimp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app] at hp hu
  rw [hu] at hp
  dsimp only [a,b,e,Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [Category.assoc, ← hp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

theorem seidelTestNaturality
    {C D X V : Type*} [Category* C] [Category* D] [Category* X] [Category* V]
    (L : C ⥤ D) (S : D ⥤ C) (G : C ⥤ X) (P : D ⥤ V) (T : X ⥤ V) (H : V ⥤ X)
    (u : L ⋙ S ≅ 𝟭 C) (a : S ⋙ G ≅ P ⋙ H) (b : 𝟭 X ≅ T ⋙ H)
    (e : L ⋙ P ≅ G ⋙ T) {K : C} {A : D} {B : X}
    (k : A ⟶ L.obj K) (x : G.obj K ⟶ B)
    (hp : G.map (u.hom.app K) ≫ b.hom.app (G.obj K) =
      a.hom.app (L.obj K) ≫ H.map (e.hom.app K)) :
    G.map (S.map k ≫ u.hom.app K) ≫ x =
      a.hom.app A ≫ H.map ((P.map k ≫ e.hom.app K) ≫ T.map x) ≫ b.inv.app B := by
  have ha : G.map (S.map k) ≫ a.hom.app (L.obj K) =
      a.hom.app A ≫ H.map (P.map k) := a.hom.naturality k
  have hb : H.map (T.map x) ≫ b.inv.app B = b.inv.app (G.obj K) ≫ x := b.inv.naturality x
  simp only [Functor.map_comp, Category.assoc, hb]
  rw [← reassoc_of% ha, ← reassoc_of% hp, Iso.hom_inv_id_app_assoc]

set_option cleanup.letToHave false in
theorem seidelMarkedTest {M U X V : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hX : IsDeligneMumford X) (hV : IsDeligneMumford V)
    {π : St U ⟶ St M} {σ : St M ⟶ St U} {g : St X ⟶ St M}
    {f : St V ⟶ St U} {t : St V ⟶ St X} {m : St X ⟶ St V}
    (r : σ ≫ π ≅ 𝟙 _) (α : g ≫ σ ≅ m ≫ f) (β : 𝟙 (St X) ≅ m ≫ t)
    (δ : f ≫ π ≅ t ≫ g) (hg : Subsingleton (g ⟶ g))
    {A : DerivedCategory (DifferentialStackModules U)}
    {K : DerivedCategory (DifferentialStackModules M)}
    {B : DerivedCategory (DifferentialStackModules X)}
    (k : A ⟶ (dmStackDerivedPullback π hM hU).obj K)
    (x : (dmStackDerivedPullback g hM hX).obj K ⟶ B) :
    let u := (dmDerivedPullbackCompIso π σ hM hU hM).symm ≪≫
      dmEtaleDerivedTwoMorphism hM hM r ≪≫ dmDerivedPullbackIdentityIso M hM
    let a := (dmDerivedPullbackCompIso σ g hU hM hX).symm ≪≫
      dmEtaleDerivedTwoMorphism hU hX α ≪≫ dmDerivedPullbackCompIso f m hU hV hX
    let b := (dmDerivedPullbackIdentityIso X hX).symm ≪≫
      dmEtaleDerivedTwoMorphism hX hX β ≪≫ dmDerivedPullbackCompIso t m hX hV hX
    let e := (dmDerivedPullbackCompIso π f hM hU hV).symm ≪≫
      dmEtaleDerivedTwoMorphism hM hV δ ≪≫ dmDerivedPullbackCompIso g t hM hX hV
    let S := dmStackDerivedPullback σ hU hM
    let G := dmStackDerivedPullback g hM hX
    let P := dmStackDerivedPullback f hU hV
    let H := dmStackDerivedPullback m hV hX
    let T := dmStackDerivedPullback t hX hV
    G.map (S.map k ≫ u.hom.app K) ≫ x =
      a.hom.app A ≫ H.map ((P.map k ≫ e.hom.app K) ≫ T.map x) ≫ b.inv.app B := by
  intro u a b e S G P H T
  exact seidelTestNaturality (dmStackDerivedPullback π hM hU) S G P T H u a b e k x
    (seidelMarkedPaste hM hU hX hV r α β δ hg K)

end HodgeAtoms
