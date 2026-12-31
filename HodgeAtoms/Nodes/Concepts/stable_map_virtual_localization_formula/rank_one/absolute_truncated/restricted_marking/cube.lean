module

public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# The cube of derived pullback squares
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

/-- The calculation along the first side of the cube. -/
private theorem cube_path_first {C D : Type*} [Category* C] [Category* D] (T : C ⥤ D)
    {P1 P2 P3 P4 : C} {O0 O1 O2 O3 O4 O5 O6 O7 Q1 Q2 Q3 Q4 Q5 Q6 : D}
    {x1 : O0 ≅ O1} {x2 : O1 ≅ O2} {m1 : O1 ⟶ O3} {y1 : O3 ⟶ T.obj P2}
    {z1 : P1 ≅ P2} {m2 : P1 ⟶ P3} {w1 : P3 ⟶ P4} {y2 : O4 ≅ T.obj P4}
    {m3 : O4 ⟶ O5} {w2 : O5 ⟶ O6}
    {n1 : O0 ⟶ Q1} {u1 : Q1 ⟶ O3} {a1 : Q1 ⟶ Q2} {u2 : Q2 ⟶ T.obj P1}
    {n2 : Q2 ⟶ Q3} {u3 : Q3 ⟶ T.obj P3} {a2 : Q4 ⟶ Q3} {a2' : Q3 ⟶ Q4} {u4 : Q4 ⟶ O4}
    {n3 : Q4 ⟶ Q5} {u5 : Q5 ⟶ O5} {a3 : Q5 ⟶ Q6} {u6 : Q6 ⟶ O7} {w3 : O7 ⟶ O6}
    (W1 : n1 ≫ u1 = x1.hom ≫ m1) (A1 : a1 ≫ u2 ≫ T.map z1.hom = u1 ≫ y1)
    (W2 : n2 ≫ u3 = u2 ≫ T.map m2) (H : a2' ≫ a2 = 𝟙 Q3)
    (A2 : a2 ≫ u3 ≫ T.map w1 = u4 ≫ y2.hom) (W3 : n3 ≫ u5 = u4 ≫ m3)
    (A3 : a3 ≫ u6 ≫ w3 = u5 ≫ w2) :
    (x1 ≪≫ x2).hom ≫ (x2.inv ≫ m1 ≫ y1) ≫ T.map (z1.inv ≫ m2 ≫ w1) ≫ (y2.inv ≫ m3 ≫ w2) =
      (n1 ≫ a1 ≫ n2 ≫ a2' ≫ n3 ≫ a3) ≫ u6 ≫ w3 := by
  have h : u3 ≫ T.map w1 = a2' ≫ u4 ≫ y2.hom := by
    rw [← A2, reassoc_of% H]
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
  rw [← reassoc_of% W1, ← reassoc_of% A1, ← T.map_comp_assoc z1.hom, z1.hom_inv_id, T.map_id,
    Category.id_comp, ← reassoc_of% W2, reassoc_of% h, y2.hom_inv_id_assoc, ← reassoc_of% W3, A3]

/-- The calculation along the second side of the cube. -/
private theorem cube_path_second {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : E ⥤ D)
    {P1 P2 P3 P4 : C} {R1 R2 R3 R4 : E} {O0 O1 O3 O4 Q1 Q2 Q3 Q4 Q5 Q6 : D}
    {x1 : O0 ≅ O1} {x2 : O1 ≅ F.obj P2} {z1 : P1 ≅ P2} {m1 : P1 ⟶ P3} {w1 : P3 ⟶ P4}
    {y1 : O3 ≅ F.obj P4} {m2 : O3 ⟶ O4} {y2 : O4 ⟶ G.obj R2} {z2 : R1 ≅ R2} {m3 : R1 ⟶ R3}
    {w3 : R3 ⟶ R4}
    {b1 : O0 ⟶ Q1} {v1 : Q1 ⟶ F.obj P1} {n1 : Q1 ⟶ Q2} {v2 : Q2 ⟶ F.obj P3}
    {b2 : Q3 ⟶ Q2} {b2' : Q2 ⟶ Q3} {v3 : Q3 ⟶ O3} {n2 : Q3 ⟶ Q4} {v4 : Q4 ⟶ O4}
    {b3 : Q4 ⟶ Q5} {v5 : Q5 ⟶ G.obj R1} {n3 : Q5 ⟶ Q6} {v6 : Q6 ⟶ G.obj R3}
    (B1 : b1 ≫ v1 ≫ F.map z1.hom = x1.hom ≫ x2.hom) (W1 : n1 ≫ v2 = v1 ≫ F.map m1)
    (H : b2' ≫ b2 = 𝟙 Q2) (B2 : b2 ≫ v2 ≫ F.map w1 = v3 ≫ y1.hom)
    (W2 : n2 ≫ v4 = v3 ≫ m2) (B3 : b3 ≫ v5 ≫ G.map z2.hom = v4 ≫ y2)
    (W3 : n3 ≫ v6 = v5 ≫ G.map m3) :
    (x1 ≪≫ x2).hom ≫ F.map (z1.inv ≫ m1 ≫ w1) ≫ (y1.inv ≫ m2 ≫ y2) ≫
        G.map (z2.inv ≫ m3 ≫ w3) =
      (b1 ≫ n1 ≫ b2' ≫ n2 ≫ b3 ≫ n3) ≫ v6 ≫ G.map w3 := by
  have h : v2 ≫ F.map w1 = b2' ≫ v3 ≫ y1.hom := by
    rw [← B2, reassoc_of% H]
  simp only [Iso.trans_hom, Category.assoc, Functor.map_comp]
  rw [← reassoc_of% B1, ← F.map_comp_assoc z1.hom, z1.hom_inv_id, F.map_id, Category.id_comp,
    ← reassoc_of% W1, reassoc_of% h, y1.hom_inv_id_assoc, ← reassoc_of% W2, ← reassoc_of% B3,
    ← G.map_comp_assoc z2.hom, z2.hom_inv_id, G.map_id, Category.id_comp, ← reassoc_of% W3]

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


/-- Consider a cube of Deligne-Mumford stacks with initial corner `R'` and final corner `X`, whose six
faces commute up to the given 2-cells. If the two ways of pasting the 2-cells agree, then the two ways of
composing the comparisons of iterated derived pullbacks from `X` to `R'` given by the faces agree. -/
theorem dmDerivedPullbackSquare_cube {R' P' W' R Z P W X : StackInGroupoids.{u}}
    {a' : StackInGroupoids.Hom R' P'} {t' : StackInGroupoids.Hom R' W'} {r : StackInGroupoids.Hom R' R}
    {p' : StackInGroupoids.Hom P' Z} {κ : StackInGroupoids.Hom P' P}
    {s' : StackInGroupoids.Hom W' Z} {h : StackInGroupoids.Hom W' W}
    {a : StackInGroupoids.Hom R P} {t : StackInGroupoids.Hom R W}
    {i : StackInGroupoids.Hom Z X} {p : StackInGroupoids.Hom P X} {s : StackInGroupoids.Hom W X}
    (c' : Cell(R', Z; a'.vcomp p', t'.vcomp s')) (c : Cell(R, X; a.vcomp p, t.vcomp s))
    (β : Cell(W', X; s'.vcomp i, h.vcomp s)) (e : Cell(P', X; p'.vcomp i, κ.vcomp p))
    (d : Cell(R', P; a'.vcomp κ, r.vcomp a)) (τ : Cell(R', W; t'.vcomp h, r.vcomp t))
    (hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' i ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) t' s' i ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t' β ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) t' h s).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) τ s ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r t s =
      Bicategory.associator (B := SchPseudofunctor.{u}) a' p' i ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) a' κ p).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d p ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r a p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r c)
    (hR' : IsDeligneMumford R') (hP' : IsDeligneMumford P') (hW' : IsDeligneMumford W')
    (hR : IsDeligneMumford R) (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P)
    (hW : IsDeligneMumford W) (hX : IsDeligneMumford X)
    (K : DerivedCategory (DifferentialStackModules X)) :
    (dmDerivedPullbackSquareOfTwoCell p' a' s' t' c' hZ hP' hW' hR').hom.app
        ((dmStackDerivedPullback i hX hZ).obj K) ≫
      (dmStackDerivedPullback t' hW' hR').map
        ((dmDerivedPullbackSquareOfTwoCell i s' s h β hX hZ hW hW').hom.app K) ≫
      (dmDerivedPullbackSquareOfTwoCell h t' t r τ hW hW' hR hR').hom.app
        ((dmStackDerivedPullback s hX hW).obj K) =
    (dmStackDerivedPullback a' hP' hR').map
        ((dmDerivedPullbackSquareOfTwoCell i p' p κ e hX hZ hP hP').hom.app K) ≫
      (dmDerivedPullbackSquareOfTwoCell κ a' a r d hP hP' hR hR').hom.app
        ((dmStackDerivedPullback p hX hP).obj K) ≫
      (dmStackDerivedPullback r hR hR').map
        ((dmDerivedPullbackSquareOfTwoCell p a s t c hX hP hW hR).hom.app K) := by
  have hsq : ∀ {W U V Y : StackInGroupoids.{u}}
      (q : StackInGroupoids.Hom U Y) (a₀ : StackInGroupoids.Hom W U)
      (p₀ : StackInGroupoids.Hom V Y) (b : StackInGroupoids.Hom W V)
      (c₀ : Cell(W, Y; a₀.vcomp q, b.vcomp p₀))
      (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
      (hV : IsDeligneMumford V) (hW₀ : IsDeligneMumford W)
      (L : DerivedCategory (DifferentialStackModules Y)),
      (dmDerivedPullbackSquareOfTwoCell q a₀ p₀ b c₀ hY hU hV hW₀).hom.app L =
        (dmDerivedPullbackCompIso q a₀ hY hU hW₀).inv.app L ≫
          (dmEtaleDerivedTwoMorphism hY hW₀ c₀).hom.app L ≫
          (dmDerivedPullbackCompIso p₀ b hY hV hW₀).hom.app L := by
    intros
    simp [dmDerivedPullbackSquareOfTwoCell]
  have hinv : ∀ {Y V : StackInGroupoids.{u}} (hY : IsDeligneMumford Y) (hV : IsDeligneMumford V)
      {f g : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (c₀ : f ≅ g)
      (L : DerivedCategory (DifferentialStackModules Y)),
      (dmEtaleDerivedTwoMorphism hY hV c₀.symm).hom.app L ≫
        (dmEtaleDerivedTwoMorphism hY hV c₀).hom.app L = 𝟙 _ := by
    intro Y V hY hV f g c₀ L
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id,
      dmEtaleDerivedTwoMorphism_refl_app]
  -- the common source and target comparisons
  let Xc := (dmDerivedPullbackCompIso i (a'.vcomp p') hX hZ hR').app K ≪≫
    (dmDerivedPullbackCompIso p' a' hZ hP' hR').app ((dmStackDerivedPullback i hX hZ).obj K)
  let Yc := (dmDerivedPullbackCompIso (t.vcomp s) r hX hR hR').hom.app K ≫
    (dmStackDerivedPullback r hR hR').map ((dmDerivedPullbackCompIso s t hX hW hR).hom.app K)
  have L1 : Xc.hom ≫ (dmDerivedPullbackSquareOfTwoCell p' a' s' t' c' hZ hP' hW' hR').hom.app
        ((dmStackDerivedPullback i hX hZ).obj K) ≫
      (dmStackDerivedPullback t' hW' hR').map
        ((dmDerivedPullbackSquareOfTwoCell i s' s h β hX hZ hW hW').hom.app K) ≫
      (dmDerivedPullbackSquareOfTwoCell h t' t r τ hW hW' hR hR').hom.app
        ((dmStackDerivedPullback s hX hW).obj K) =
      (dmEtaleDerivedTwoMorphism hX hR' (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' i ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) t' s' i ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t' β ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) t' h s).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) τ s ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r t s)).hom.app K ≫ Yc := by
    simp only [hsq, dmEtaleDerivedTwoMorphism_trans_app]
    exact cube_path_first (dmStackDerivedPullback t' hW' hR')
      (x2 := (dmDerivedPullbackCompIso p' a' hZ hP' hR').app ((dmStackDerivedPullback i hX hZ).obj K))
      (z1 := (dmDerivedPullbackCompIso i s' hX hZ hW').app K)
      (y2 := (dmDerivedPullbackCompIso h t' hW hW' hR').app ((dmStackDerivedPullback s hX hW).obj K))
      (dmDerivedPullbackCompIso_whiskerRight_app hX hZ hR' i c' K)
      (dmDerivedPullbackCompIso_assoc_app hX hZ hW' hR' i s' t' K)
      (dmDerivedPullbackCompIso_whiskerLeft_app hX hW' hR' t' β K)
      (hinv hX hR' (Bicategory.associator (B := SchPseudofunctor.{u}) t' h s) K)
      (dmDerivedPullbackCompIso_assoc_app hX hW hW' hR' s h t' K)
      (dmDerivedPullbackCompIso_whiskerRight_app hX hW hR' s τ K)
      (dmDerivedPullbackCompIso_assoc_app hX hW hR hR' s t r K)
  have R1 : Xc.hom ≫ (dmStackDerivedPullback a' hP' hR').map
        ((dmDerivedPullbackSquareOfTwoCell i p' p κ e hX hZ hP hP').hom.app K) ≫
      (dmDerivedPullbackSquareOfTwoCell κ a' a r d hP hP' hR hR').hom.app
        ((dmStackDerivedPullback p hX hP).obj K) ≫
      (dmStackDerivedPullback r hR hR').map
        ((dmDerivedPullbackSquareOfTwoCell p a s t c hX hP hW hR).hom.app K) =
      (dmEtaleDerivedTwoMorphism hX hR' (Bicategory.associator (B := SchPseudofunctor.{u}) a' p' i ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) a' κ p).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d p ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r a p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r c)).hom.app K ≫ Yc := by
    simp only [hsq, dmEtaleDerivedTwoMorphism_trans_app]
    exact cube_path_second (dmStackDerivedPullback a' hP' hR') (dmStackDerivedPullback r hR hR')
      (z1 := (dmDerivedPullbackCompIso i p' hX hZ hP').app K)
      (y1 := (dmDerivedPullbackCompIso κ a' hP hP' hR').app ((dmStackDerivedPullback p hX hP).obj K))
      (z2 := (dmDerivedPullbackCompIso p a hX hP hR).app K)
      (dmDerivedPullbackCompIso_assoc_app hX hZ hP' hR' i p' a' K)
      (dmDerivedPullbackCompIso_whiskerLeft_app hX hP' hR' a' e K)
      (hinv hX hR' (Bicategory.associator (B := SchPseudofunctor.{u}) a' κ p) K)
      (dmDerivedPullbackCompIso_assoc_app hX hP hP' hR' p κ a' K)
      (dmDerivedPullbackCompIso_whiskerRight_app hX hP hR' p d K)
      (dmDerivedPullbackCompIso_assoc_app hX hP hR hR' p a r K)
      (dmDerivedPullbackCompIso_whiskerLeft_app hX hR hR' r c K)
  rw [← cancel_epi Xc.hom, L1, R1, hc]

end HodgeAtoms
