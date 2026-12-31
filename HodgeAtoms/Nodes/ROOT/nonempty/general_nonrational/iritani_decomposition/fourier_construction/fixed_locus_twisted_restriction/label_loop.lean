module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_comparison

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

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

set_option backward.isDefEq.respectTransparency false in
/-- The loop in the absolute stack obtained by evaluating a torus label
at an object of the trivial action. -/
def bigJFixed_label_loop (p : A ⟶ (π).comp ((D).comp Y)) :
    let z : Y.CoGrothendieck := ⟨U.left,(p.app ⟨v⟩).toFunctor.obj x⟩
    z ⟶ z := by
  let b : v ⟶ v := ⟨𝟙 _,g⟩
  exact ⟨𝟙 _,(p.app ⟨v⟩).toFunctor.map ((X.val.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
    (p.naturality b.toLoc).hom.toNatTrans.app x⟩

set_option backward.isDefEq.respectTransparency false in
/-- Label evaluation commutes with postcomposition on absolute stacks. -/
theorem bigJFixed_label_map (p : A ⟶ (π).comp ((D).comp Y)) (b : Y ⟶ Z) :
    (M b).map (bigJFixed_label_loop U x g p) =
      bigJFixed_label_loop U x g (p ≫ (π).whiskerLeft ((D).whiskerLeft b)) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by rfl) ?_
  let t : v ⟶ v := ⟨𝟙 _,g⟩
  let a := (X.val.mapId ⟨op U⟩).inv.toNatTrans.app x
  let B := (b.app ⟨op U.left⟩).toFunctor
  change B.map ((p.app ⟨v⟩).toFunctor.map a ≫ (p.naturality t.toLoc).hom.toNatTrans.app x) ≫
    (b.naturality (𝟙 _)).hom.toNatTrans.app _ = _
  rw [Functor.map_comp, Category.assoc,eqToHom_refl,Category.comp_id]
  simp [bigJFixed_label_loop, B, a, t]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A cocone pulled back from the base sends every label to the identity. -/
theorem bigJFixed_label_forget (j : X.val ⟶ (D).comp Y) :
    bigJFixed_label_loop U x g ((π).whiskerLeft j) = 𝟙 _ := by
  let w : X.val.CoGrothendieck := ⟨U,x⟩
  have h := Pseudofunctor.CoGrothendieck.Hom.congr ((M j).map_id w)
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by rfl) ?_
  simp [bigJFixed_label_loop]
  simp [w] at h
  erw [Category.comp_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The same vertical isomorphism intertwines all label loops for
isomorphic cocones. -/
theorem bigJFixed_label_iso {p q : A ⟶ (π).comp ((D).comp Y)} (e : p ≅ q) :
    let z := fun r : A ⟶ (π).comp ((D).comp Y) =>
      (⟨U.left,(r.app ⟨v⟩).toFunctor.obj x⟩ : Y.CoGrothendieck)
    ∃ i : z p ≅ z q, i.hom.base = 𝟙 U.left ∧
      ∀ g, bigJFixed_label_loop U x g p ≫ i.hom = i.hom ≫ bigJFixed_label_loop U x g q := by
  intro z
  obtain ⟨i,hi⟩ := bigJFixed_label_natural e ⟨v⟩ x
  let J := Pseudofunctor.CoGrothendieck.ι Y U.left
  refine ⟨J.mapIso i,rfl,?_⟩
  intro k
  let t : v ⟶ v := ⟨𝟙 _,k⟩
  let a := (X.val.mapId ⟨op U⟩).inv.toNatTrans.app x
  let u := (Y.mapId ⟨op U.left⟩).hom.toNatTrans
  let l (r : A ⟶ (π).comp ((D).comp Y)) :=
    (bigJFixed_label_loop U x k r).fiber ≫ u.app (z r).fiber
  have hl (r : A ⟶ (π).comp ((D).comp Y)) :
      bigJFixed_label_loop U x k r = J.map (l r) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by rfl) ?_
    simp [J,l,u,z,Category.assoc,← Cat.Hom₂.comp_app]
    exact (Category.comp_id _).symm
  have h : (bigJFixed_label_loop U x k p).fiber ≫
      (Y.map (𝟙 ⟨op U.left⟩)).toFunctor.map i.hom =
      i.hom ≫ (bigJFixed_label_loop U x k q).fiber := hi t.toLoc a
  rw [hl p,hl q,Functor.mapIso_hom,← J.map_comp,← J.map_comp]
  apply congrArg J.map
  dsimp only [l]
  erw [Category.assoc,← u.naturality i.hom,← Category.assoc,h,Category.assoc]

/-- Label loops lie over the identity of the test scheme. -/
theorem bigJFixed_label_base (p : A ⟶ (π).comp ((D).comp Y)) :
    (bigJFixed_label_loop U x g p).base = 𝟙 U.left := Eq.symm (Eq.refl _)

/-- The fibre arrow uses the inverse unit of the source and the naturality
cell of the cocone at the label. -/
theorem bigJFixed_label_fiber (p : A ⟶ (π).comp ((D).comp Y)) :
    let t : v ⟶ v := ⟨𝟙 _,g⟩
    (bigJFixed_label_loop U x g p).fiber ≍
      (p.app ⟨v⟩).toFunctor.map ((X.val.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
      (p.naturality t.toLoc).hom.toNatTrans.app x := HEq.rfl

end HodgeAtoms
