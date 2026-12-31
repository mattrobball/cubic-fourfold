module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_comparison

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
namespace BigJFixedLabel

universe u
variable {S : Scheme.{u}} {H : Grp (Over S)} {X : FppfSliceStack S}
set_option quotPrecheck false
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => (trivialCoherentAction (yonedaGrp.obj H) X.val).action
local notation "M" => Pseudofunctor.CoGrothendieck.map
variable {Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
variable (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X)
local notation "v" => (yonedaGrp.obj H).singleObjSection.toFunctor.obj (op U)


section
open Pseudofunctor
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Bicategory C] {B : Type*} [Category B]
    (R : C ⥤ᵖ LocallyDiscrete B) (F : LocallyDiscrete B ⥤ᵖ Cat)
    {w : C} (f k l : w ⟶ w) (e : f ≫ k = l)

include e in
theorem projComp :
    ((R.comp F).mapComp' f k l e).hom =
      F.map₂ ((R.map₂ (eqToHom e.symm)) ≫ (R.mapComp f k).hom) ≫
      (F.mapComp (R.map f) (R.map k)).hom := by
  simp [mapComp', Pseudofunctor.comp_mapComp]
  rfl

theorem unitComp {b : LocallyDiscrete B} (i j m : b ⟶ b)
    (hi : i = 𝟙 b) (hj : j = 𝟙 b) (hm : m = 𝟙 b) (a : m ⟶ i ≫ j) :
    F.map₂ a ≫ (F.mapComp i j).hom =
      eqToHom (by rw [hm]) ≫ (λ_ (F.map (𝟙 b))).inv ≫
        (F.mapId b).inv ▷ F.map (𝟙 b) ≫ eqToHom (by rw [hi,hj]) := by
  subst i j m
  rw [Subsingleton.elim a (λ_ (𝟙 b)).inv]

  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have h : F.map₂ (λ_ (𝟙 b)).hom = (F.mapComp _ _).hom ≫
      (F.mapId b).hom ▷ F.map (𝟙 b) ≫ (λ_ _).hom := F.toOplax.map₂_leftUnitor _
  apply (cancel_epi (F.map₂ (λ_ (𝟙 b)).hom)).mp
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
    PrelaxFunctor.map₂_id, h]
  simp

include e in
theorem natComp {F' G' : C ⥤ᵖ Cat} (p : F' ⟶ G') (y : F'.obj w) :
    (p.naturality l).hom.toNatTrans.app y =
    (p.app w).toFunctor.map ((F'.mapComp' f k l e).hom.toNatTrans.app y) ≫
      (p.naturality k).hom.toNatTrans.app ((F'.map f).toFunctor.obj y) ≫
        (G'.map k).toFunctor.map ((p.naturality f).hom.toNatTrans.app y) ≫
          (G'.mapComp' f k l e).inv.toNatTrans.app ((p.app w).toFunctor.obj y) := by
  subst l
  rw [mapComp'_eq_mapComp,mapComp'_eq_mapComp]
  exact StrongTrans.naturality_comp_hom_app _ _ _ _
end

abbrev lab (a : U ⟶ H.X) : v ⟶ v := ⟨𝟙 _,a⟩
set_option backward.isDefEq.respectTransparency false
theorem labelMul (h : U ⟶ H.X) : lab U g ≫ lab U h = lab U (h*g) := by
  have a := (yonedaGrp.obj H).singleObjFiber_comp (lab U g) (lab U h)
  simp only [lab,Functor.singleObjFiber_mk] at a
  refine Grothendieck.ext _ _ (Category.id_comp _) ?_
  rw [eqToHom_refl,Category.id_comp]
  rw [Functor.singleObjFiber_def] at a
  exact a

theorem labelOne : lab U (1 : U ⟶ H.X) = 𝟙 v := by
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl,Category.id_comp]
  exact ((yonedaGrp.obj H).singleObjFiber_id v).symm.trans ((yonedaGrp.obj H).singleObjFiber_def _)

theorem labelComp (h : U ⟶ H.X)
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat) :
    (((π).comp F).mapComp' (lab U g).toLoc (lab U h).toLoc (lab U (h*g)).toLoc
      (congrArg Quiver.Hom.toLoc (labelMul U g h))).hom =
        (λ_ (F.map (𝟙 (⟨op U⟩ : LocallyDiscrete (Over S)ᵒᵖ)))).inv ≫ (F.mapId ⟨op U⟩).inv ▷ F.map (𝟙 (⟨op U⟩ : LocallyDiscrete (Over S)ᵒᵖ)) := by
  rw [projComp]
  erw [unitComp F ((π).map (lab U g).toLoc) ((π).map (lab U h).toLoc) ((π).map (lab U (h*g)).toLoc) rfl rfl rfl]
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  rfl

local notation "b₀" => (⟨op U⟩ : LocallyDiscrete (Over S)ᵒᵖ)
theorem labelInv (h : U ⟶ H.X)
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat) :
    (((π).comp F).mapComp' (lab U g).toLoc (lab U h).toLoc (lab U (h*g)).toLoc
      (congrArg Quiver.Hom.toLoc (labelMul U g h))).inv =
        (F.mapId b₀).hom ▷ F.map (𝟙 b₀) ≫ (λ_ (F.map (𝟙 b₀))).hom := by
  symm
  rw [← Iso.hom_comp_eq_id, labelComp]
  simp
  rfl

variable {W : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
def imageEnd (g : U ⟶ H.X) (p : (π).comp X.val ⟶ (π).comp W) :
    End (C := ↥(W.obj b₀)) ((p.app ⟨v⟩).toFunctor.obj x) := End.of <|
  (p.app ⟨v⟩).toFunctor.map ((X.val.mapId b₀).inv.toNatTrans.app x) ≫
    (p.naturality (lab U g).toLoc).hom.toNatTrans.app x ≫
      (W.mapId b₀).hom.toNatTrans.app _

theorem foldMul {C E : Type*} [Category C] [Category E]
    (P : C ⥤ E) (I : C ⥤ C) (J : E ⥤ E) (a : 𝟭 C ⟶ I) (u : J ⟶ 𝟭 E)
    (n m : I ⋙ P ⟶ P ⋙ J) (y : C) :
    P.map (a.app y) ≫ P.map (𝟙 _ ≫ I.map (a.app y)) ≫ m.app (I.obj y) ≫
      J.map (n.app y) ≫ J.map (u.app (P.obj y)) ≫ 𝟙 _ ≫ u.app (P.obj y) =
    P.map (a.app y) ≫ m.app y ≫ u.app (P.obj y) ≫ P.map (a.app y) ≫ n.app y ≫ u.app (P.obj y) := by
  rw [Category.id_comp,Category.id_comp,← Category.assoc _ (m.app _) _]
  erw [m.naturality (a.app y)]
  simp only [Category.assoc, Functor.comp_map, Functor.id_obj]
  have e := u.naturality (P.map (a.app y) ≫ n.app y ≫ u.app (P.obj y))
  simp only [Functor.map_comp,Category.assoc,Functor.id_map] at e
  erw [e]
  rfl

theorem imageMul (h : U ⟶ H.X) (p : (π).comp X.val ⟶ (π).comp W) :
    imageEnd U x (h*g) p = imageEnd U x g p * imageEnd U x h p := by
  apply End.ext
  change (imageEnd U x (h*g) p).asHom = (imageEnd U x h p).asHom ≫ (imageEnd U x g p).asHom
  dsimp only [imageEnd, End.of]
  erw [natComp (lab U g).toLoc (lab U h).toLoc (lab U (h*g)).toLoc (congrArg Quiver.Hom.toLoc (labelMul U g h)) p,
    labelComp, labelInv]
  simp only [Cat.Hom₂.comp_app,Cat.whiskerRight_app,Cat.leftUnitor_hom_app,
    Cat.leftUnitor_inv_app,eqToHom_refl,Category.assoc]
  exact foldMul (p.app ⟨v⟩).toFunctor (X.val.map (𝟙 b₀)).toFunctor (W.map (𝟙 b₀)).toFunctor
    (X.val.mapId b₀).inv.toNatTrans (W.mapId b₀).hom.toNatTrans
    (p.naturality (lab U g).toLoc).hom.toNatTrans
    (p.naturality (lab U h).toLoc).hom.toNatTrans x

theorem natUnit {C : Type*} [Bicategory C] {F G : C ⥤ᵖ Cat}
    (p : F ⟶ G) {c : C} (i : c ⟶ c) (e : i = 𝟙 c) (y : F.obj c) :
    (p.naturality i).hom.toNatTrans.app y ≍
      (p.app c).toFunctor.map ((F.mapId c).hom.toNatTrans.app y) ≫
        (G.mapId c).inv.toNatTrans.app ((p.app c).toFunctor.obj y) := by
  subst i
  exact heq_of_eq (Pseudofunctor.StrongTrans.naturality_id_hom_app _ _ _)

theorem foldOne {C E : Cat} (P : C ⥤ E) {I : C ⟶ C} {J : E ⟶ E}
    (a : I ≅ 𝟙 C) (u : J ≅ 𝟙 E) (y : C) :
    P.map (a.inv.toNatTrans.app y) ≫ P.map ((𝟙 I ≫ a.hom).toNatTrans.app y) ≫
    (u.inv ≫ 𝟙 J).toNatTrans.app (P.obj y) ≫ u.hom.toNatTrans.app (P.obj y) = 𝟙 _ := by
  rw [Category.id_comp,Category.comp_id,← Category.assoc,← P.map_comp,
    ← Cat.Hom₂.comp_app,← Cat.Hom₂.comp_app,Iso.inv_hom_id,Iso.inv_hom_id]
  simp

theorem imageOne (p : (π).comp X.val ⟶ (π).comp W) :
    imageEnd U x (1 : U ⟶ H.X) p = 1 := by
  apply End.ext
  dsimp only [imageEnd, End.of]
  have e := natUnit p (lab U (1 : U ⟶ H.X)).toLoc (congrArg Quiver.Hom.toLoc (labelOne (H := H) U)) x
  erw [eq_of_heq e]
  have idπ : ((π).mapId ⟨v⟩) = Iso.refl (𝟙 b₀) := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  simp only [Pseudofunctor.comp_mapId,idπ, Iso.trans_hom,Iso.trans_inv,
    PrelaxFunctor.map₂Iso_hom,PrelaxFunctor.map₂Iso_inv,Iso.refl_hom,Iso.refl_inv,
    Category.assoc]
  erw [PrelaxFunctor.map₂_id,PrelaxFunctor.map₂_id]
  exact foldOne (p.app ⟨v⟩).toFunctor (X.val.mapId b₀) (W.mapId b₀) x

/-- A torsion section acts periodically on the image of an object under
a labelled cocone from a trivial action. This holds over arbitrary tests,
without assuming a reduced base or finite automorphisms of the image. -/
theorem _root_.HodgeAtoms.bigJFixed_label_period (p : (π).comp X.val ⟶ (π).comp W)
    (hg : IsOfFinOrder g) :
    let f : v ⟶ v := ⟨𝟙 _,g⟩
    IsOfFinOrder (End.of (C := ↥(W.obj b₀))
      ((p.app ⟨v⟩).toFunctor.map ((X.val.mapId b₀).inv.toNatTrans.app x) ≫
        (p.naturality f.toLoc).hom.toNatTrans.app x ≫
          (W.mapId b₀).hom.toNatTrans.app ((p.app ⟨v⟩).toFunctor.obj x))) := by
  change IsOfFinOrder (imageEnd U x g p)
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have eq (k : ℕ) : imageEnd U x g p ^ k = imageEnd U x (g ^ k) p := by
    induction k with
    | zero => rw [pow_zero,pow_zero,imageOne]
    | succ k ih => rw [pow_succ,pow_succ',ih,imageMul]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn, by rw [eq,he,imageOne]⟩

end BigJFixedLabel
end HodgeAtoms
