module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chart_cell
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_cocone
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.local_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.local_fibre
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.paste_cell
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.transfer

public section
open CategoryTheory Opposite AlgebraicGeometry Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}}
local notation "N" => CoGrothendieck.map
local notation "Pj" => CoGrothendieck.forget
local notation "J₀" => Scheme.fppfTopology.over S

/-- A fully faithful chart containing split torsors supplies both the
fibred projection and the covering lifts needed for descent. -/
theorem markedChart_over_labels (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    ∀ (I : A.action.Grothendieckᵒᵖ ⥤ P.1.CoGrothendieck) [I.Full] [I.Faithful],
    I ⋙ Pj P.1 = (Pseudofunctor.Grothendieck.forget A.action ⋙
       CategoryTheory.Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S) →
    (∀ t, (∃ s : (P.2.val.functor.obj t).base.base ⟶
       ((torsorTotalSpace G).obj (P.2.val.functor.obj t).base).X,
       s ≫ (P.2.val.functor.obj t).base.fiber.π = 𝟙 _) → I.essImage t) →
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (I ⋙ Pj P.1) ∧
    ∀ U (b : (Pj P.1).Fiber U), ∃ R ∈ J₀ U, ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l →
      ∃ a, ∃ m : I.obj a ⟶ b.val, (Pj P.1).IsHomLift l m := by
  intro P I _ _ hI hs
  have hp := (sliceStack_fibred_total (stackActionQuotientSliceStack G X A)).1
  have hf := labelledChart_fibered A (Pj P.1) hp I hI
  exact ⟨hf, markedChart_cover G X A _ hp P.2.val.functor P.2.property I hf hs⟩

/-- A pullback on covering charts gives a two-Cartesian square of the
four slice stacks with their actual four structure maps. -/
theorem markedChart_quotient_square {A B C D : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
    (X Y Z W : FppfSliceStack S)
    (k : A ⥤ B) (p : A ⥤ C) (f : B ⥤ D) (g : C ⥤ D)
    (a : X.val ⟶ Y.val) (b : X.val ⟶ Z.val) (c : Y.val ⟶ W.val) (d : Z.val ⟶ W.val)
    (I : A ⥤ X.val.CoGrothendieck) (J : B ⥤ Y.val.CoGrothendieck)
    (L : C ⥤ Z.val.CoGrothendieck) (M : D ⥤ W.val.CoGrothendieck)
    [I.Full] [I.Faithful] [J.Full] [J.Faithful] [L.Full] [L.Faithful] [M.Full] [M.Faithful]
    (hf : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (I ⋙ Pj X.val))
    (hI : ∀ U (t : (Pj X.val).Fiber U), ∃ R ∈ J₀ U, ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l →
      ∃ x, ∃ m : I.obj x ⟶ t.val, (Pj X.val).IsHomLift l m)
    (hJ : ∀ U (t : (Pj Y.val).Fiber U), ∃ R ∈ J₀ U, ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l →
      ∃ x, ∃ m : J.obj x ⟶ t.val, (Pj Y.val).IsHomLift l m)
    (hL : ∀ U (t : (Pj Z.val).Fiber U), ∃ R ∈ J₀ U, ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l →
      ∃ x, ∃ m : L.obj x ⟶ t.val, (Pj Z.val).IsHomLift l m)
    (i : k ⋙ f ≅ p ⋙ g) (u : k ⋙ J ≅ I ⋙ N a) (v : p ⋙ L ≅ I ⋙ N b)
    (r : f ⋙ M ≅ J ⋙ N c) (s : g ⋙ M ≅ L ⋙ N d)
    (hi : ∀ x, ∃ h, (M.map (i.hom.app x)).base = eqToHom h)
    (hu : ∀ x, ∃ h, (u.hom.app x).base = eqToHom h)
    (hv : ∀ x, ∃ h, (v.hom.app x).base = eqToHom h)
    (hr : ∀ y, ∃ h, (r.hom.app y).base = eqToHom h)
    (hs : ∀ z, ∃ h, (s.hom.app z).base = eqToHom h)
    (H : ∀ {x y} (n : k.obj x ⟶ k.obj y) (m : p.obj x ⟶ p.obj y),
      f.map n ≫ i.hom.app y = i.hom.app x ≫ g.map m →
      ∃! h : x ⟶ y, k.map h = n ∧ p.map h = m)
    (E : ∀ (y : B) (z : C) (e : f.obj y ≅ g.obj z),
      ∃ (x : A) (l : y ≅ k.obj x) (t : z ≅ p.obj x),
        f.map l.hom ≫ i.hom.app x = e.hom ≫ g.map t.hom) :
    Nonempty (TwoCartesianSquareAt c d a b) := by
  obtain ⟨hX, -⟩ := sliceStack_fibred_total X
  obtain ⟨hW, hsw⟩ := sliceStack_fibred_total W
  obtain ⟨w, hw, hcmp⟩ := markedChart_paste_cell k p f g (N a) (N b) (N c) (N d)
    I J L M i u v r s (Pj W.val) hi hu hv hr hs
  have vert (x) : (Pj W.val).IsHomLift (𝟙 (I.obj x).base) (w.hom.app x) := by
    obtain ⟨e, he⟩ := hw x
    apply IsHomLift.of_fac' _ _ _ rfl rfl
    exact he.trans (by simp; rfl)
  obtain ⟨j, hj, he⟩ := extend_vertical_chart J₀ _ _ hX hW hsw I hf hI
    (N a ⋙ N c) (N b ⋙ N d) rfl rfl w vert
  have hc (x) : r.hom.app (k.obj x) ≫ (N c).map (u.hom.app x) ≫ j.hom.app (I.obj x) =
      M.map (i.hom.app x) ≫ s.hom.app (p.obj x) ≫ (N d).map (v.hom.app x) := by
    rw [he]; exact hcmp x
  let q := CoGrothendieck.mapCompIso a c ≪≫ j ≪≫ (CoGrothendieck.mapCompIso b d).symm
  have hq (x) : q.hom.app x = j.hom.app x := by
    change 𝟙 _ ≫ j.hom.app x ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  obtain ⟨cell, hcell⟩ := exists_strongTransIso_of_total _ _ q (fun x => by
    rw [hq]
    have ht : (Pj W.val).IsHomLift (𝟙 x.base) (j.hom.app x) := hj x
    have hh := IsHomLift.fac' (Pj W.val) (𝟙 x.base) (j.hom.app x)
    change (j.hom.app x).base = eqToHom (show x.base = x.base from rfl) ≫
      𝟙 x.base ≫ eqToHom (show x.base = x.base from rfl) at hh
    simpa only [eqToHom_refl, Category.id_comp] using hh)
  have := X.property.2
  have := Y.property.2
  have := Z.property.2
  have := W.property.2
  exact chart_local_square c d a b cell j (fun U x => (hcell U x).trans (hq _)) J₀
    (fun U => X.property.1 (op U)) (fun U => Y.property.1 (op U))
    (fun U => W.property.1 (op U)) (fun U => Z.property.1 (op U)) I J L
    (chart_pullback_image I hX J₀ hI)
    (chart_pullback_image J (sliceStack_fibred_total Y).1 J₀ hJ)
    (chart_pullback_image L (sliceStack_fibred_total Z).1 J₀ hL)
    (markedChart_transfer_hom k p f g _ _ _ _ I J L M i u v r s j hc H)
    (markedChart_transfer_obj k p f g _ _ _ _ I J L M i u v r s j hc E)
end HodgeAtoms.Stack
