module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_atlas_source_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
attribute [local instance] CategoryTheory.uliftCategory
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false in local notation "unitCell" f:arg =>
  (Bicategory.rightUnitor (B := SchPseudofunctor) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor) f).symm
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)
set_option backward.isDefEq.respectTransparency false in
/-- Two coherent paths of atlas cells have the same paste after whiskering
with the chosen comparison of the outer atlas morphism. -/
theorem atlasBasePaste_eq {A B C D S : SchPseudofunctor.{u}}
    (a : A ⟶ S) (b : B ⟶ S) (c : C ⟶ S) (d : D ⟶ S)
    (i : B ⟶ A) (j : D ⟶ C) (g : C ⟶ A) (h : D ⟶ B)
    (ei : i ≫ a ≅ b ≫ 𝟙 S) (ej : j ≫ c ≅ d ≫ 𝟙 S)
    (eg : g ≫ a ≅ c ≫ 𝟙 S) (eh : h ≫ b ≅ d ≫ 𝟙 S) (rb : h ≫ i ≅ j ≫ g)
    (hb : ∀ (W : Scheme.{u}ᵒᵖ) (n : D.obj ⟨W⟩),
      (cell W eh).inv.app n ≫ (cell W ei).inv.app ((ev W h).obj n) ≫
        (ev W a).map ((cell W rb).hom.app n) =
      (cell W ej).inv.app n ≫ (cell W eg).inv.app ((ev W j).obj n))
    {m : D ⟶ A} (s : m ≅ h ≫ i) :
    ((((whiskerRightIso s a ≪≫ α_ h i a) ≪≫ whiskerLeftIso h ei) ≪≫ (α_ h b (𝟙 S)).symm) ≪≫
      whiskerRightIso eh (𝟙 S)) ≪≫ α_ d (𝟙 S) (𝟙 S) =
    ((((whiskerRightIso (s ≪≫ rb) a ≪≫ α_ j g a) ≪≫ whiskerLeftIso j eg) ≪≫ (α_ j c (𝟙 S)).symm) ≪≫
      whiskerRightIso ej (𝟙 S)) ≪≫ α_ d (𝟙 S) (𝟙 S) := by
  apply CategoryTheory.Iso.ext_inv
  ext W n
  obtain ⟨W⟩ := W
  let F := ev W a
  let x := (cell W ei).app ((ev W h).obj n)
  let y := (cell W eg).app ((ev W j).obj n)
  let r := (cell W rb).app n
  let z := (cell W s).app n
  let v := (cell W eh).app n
  let w := (cell W ej).app n
  suffices v.inv ≫ x.inv ≫ F.map z.inv = w.inv ≫ y.inv ≫ F.map (r.inv ≫ z.inv) by
    have eq : 𝟙 _ ≫ v.inv ≫ 𝟙 _ ≫ x.inv ≫ 𝟙 _ ≫ F.map z.inv =
        𝟙 _ ≫ w.inv ≫ 𝟙 _ ≫ y.inv ≫ 𝟙 _ ≫ F.map (r.inv ≫ z.inv) := by
      simpa only [Category.id_comp] using this
    simp only [v,w,x,y,z,r,F,Iso.app_inv,Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_inv] at eq
    exact eq
  have key : v.inv ≫ x.inv ≫ F.map r.hom = w.inv ≫ y.inv := hb W n
  rw [Functor.map_comp]
  rw [← Category.assoc w.inv, ← key]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Coherence of a square of atlas maps over a stack implies equality of
the two composites of the induced maps of represented Čech diagrams. -/
theorem cechBaseSquare {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (A B C D : SmoothAtlas S.toSchPseudofunctor)
    {I : B.U ⟶ A.U} {J : D.U ⟶ C.U} {G : C.U ⟶ A.U} {H : D.U ⟶ B.U}
    (ei : SM I ≫ A.map ≅ B.map ≫ 𝟙 S.toSchPseudofunctor)
    (ej : SM J ≫ C.map ≅ D.map ≫ 𝟙 S.toSchPseudofunctor)
    (eg : SM G ≫ A.map ≅ C.map ≫ 𝟙 S.toSchPseudofunctor)
    (eh : SM H ≫ B.map ≅ D.map ≫ 𝟙 S.toSchPseudofunctor)
    (rb : SM H ≫ SM I ≅ SM J ≫ SM G)
    (hb : ∀ (W : Scheme.{u}ᵒᵖ) (n : (schemeStack D.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W eh).inv.app n ≫ (cell W ei).inv.app ((ev W (SM H)).obj n) ≫
        (ev W A.map).map ((cell W rb).hom.app n) =
      (cell W ej).inv.app n ≫ (cell W eg).inv.app ((ev W (SM J)).obj n)) :
    let b := 𝟙 S.toSchPseudofunctor
    let hs := stackIdentity_isRepresentable S
    relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) B D H eh ≫
      relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) A B I ei =
    relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) C D J ej ≫
      relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) A C G eg := by
  intro b hs
  let s : SM (H ≫ I) ≅ SM H ≫ SM I := eqToIso (schemeStackMap_comp_eq H I)
  have h₁ := relativeCechAtlasSource_paste hS hS hS b b A B D ei eh (m := H ≫ I) _ s rfl
  have h₂ := relativeCechAtlasSource_paste hS hS hS b b A C D eg ej (m := H ≫ I) _ (s ≪≫ rb) rfl
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  refine congrArg (relativeCechSquareSourceMap hS hS b b hs hs (b ≫ b) (b ≫ b) (unitCell (b ≫ b)) A D (H ≫ I)) ?_
  exact atlasBasePaste_eq A.map B.map C.map D.map (SM I) (SM J) (SM G) (SM H) ei ej eg eh rb hb s
end HodgeAtoms.Stack.CotangentLocal
