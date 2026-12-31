module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.marking.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
open DmSquare
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Lf" => dmStackDerivedPullback
local notation "Lm" => dmModulePullback
local notation "Free" Z:max => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z)))

universe u


/-- The hom of the fixed-module descent isomorphism through square comparisons. -/
private theorem descent_hom {F X TF TX : StackInGroupoids.{0}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : St TF ⟶ St X) ≅ h ≫ p)
    (after : (a' ≫ i : St TF ⟶ St X) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (M : DifferentialStackModules X)
    (δ : (Lm p hX hTX).obj M ≅ (Lm a hX hTX).obj M) :
    (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M δ).hom =
      (dmModuleSquareOfCell i p' p h before hX hF hTX hTF).hom.app M ≫
        (Lm h hTX hTF).map δ.hom ≫
        (dmModuleSquareOfCell i a' a h after hX hF hTX hTF).inv.app M := by
  have sq := (fixedModuleDescentIso_iff_commSq i h p a p' a' before after hX hF hTX hTF M δ
    (N := (Lm i hX hF).obj M) (𝟙 _)
    (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M δ).hom).mpr
    (by simp only [CategoryTheory.Functor.map_id, Category.id_comp]
        exact (Category.comp_id _).symm)
  have w := sq.w
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at w
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv ((dmModuleSquareOfCell i a' a h after hX hF hTX hTF).app M)).mpr w.symm

/-- Cancel the two comparisons in the cell equation of a pulled-back square. -/
private theorem cell_chase {K : Type*} [Category K] {x y z w v r : K}
    (A : x ⟶ y) (Ai : y ⟶ x) (s : z ⟶ y) (si : y ⟶ z) (g : z ⟶ w) (t : w ⟶ r)
    (C : x ⟶ v) (B : v ⟶ r) (h : A ≫ si ≫ g ≫ t = C ≫ B)
    (hA : Ai ≫ A = 𝟙 _) (hs : s ≫ si = 𝟙 _) : s ≫ Ai ≫ C ≫ B = g ≫ t := by
  rw [← h, reassoc_of% hA, reassoc_of% hs]

/-- Pulling a marked square back to the overlap of a common cover. -/
private theorem overlapPull {Z Z' P W R O : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (hZ' : IsDeligneMumford Z') (hP : IsDeligneMumford P)
    (hW : IsDeligneMumford W) (hR : IsDeligneMumford R) (hO : IsDeligneMumford O)
    (g : StackInGroupoids.Hom Z Z') (q : StackInGroupoids.Hom P Z')
    (π : StackInGroupoids.Hom W Z) (u : StackInGroupoids.Hom W P)
    (σ : (π ≫ g : St W ⟶ St Z') ≅ u ≫ q)
    (a b : StackInGroupoids.Hom R W) (cWW : (a ≫ π : St R ⟶ St Z) ≅ b ≫ π)
    (f s : StackInGroupoids.Hom O P) (c : (f ≫ q : St O ⟶ St Z') ≅ s ≫ q)
    (l : StackInGroupoids.Hom R O)
    (a' : (l ≫ f : St R ⟶ St P) ≅ a ≫ u) (b' : (l ≫ s : St R ⟶ St P) ≅ b ≫ u)
    (h : ∀ V y, (q.app V).toFunctor.map (cellAt a'.hom V y) ≫
        cellAt σ.inv V ((a.app V).toFunctor.obj y) ≫
        (g.app V).toFunctor.map (cellAt cWW.hom V y) ≫
        cellAt σ.hom V ((b.app V).toFunctor.obj y) =
      cellAt c.hom V ((l.app V).toFunctor.obj y) ≫
        (q.app V).toFunctor.map (cellAt b'.hom V y))
    {M : DifferentialStackModules Z'} {Y : DifferentialStackModules P}
    (n : (Lm q hZ' hP).obj M ⟶ Y)
    (e : (Lm f hP hO).obj Y ⟶ (Lm s hP hO).obj Y)
    (hn : (Lm f hP hO).map n ≫ e =
      (dmModuleSquareOfCell q f q s c hZ' hP hP hO).hom.app M ≫ (Lm s hP hO).map n) :
    (dmModuleSquareOfCell π a π b cWW hZ hW hW hR).hom.app ((Lm g hZ' hZ).obj M) ≫
      (Lm b hW hR).map
        ((dmModuleSquareOfCell g π q u σ hZ' hZ hP hW).hom.app M ≫ (Lm u hP hW).map n) =
    (Lm a hW hR).map
        ((dmModuleSquareOfCell g π q u σ hZ' hZ hP hW).hom.app M ≫ (Lm u hP hW).map n) ≫
      (dmModulePullbackComp a u hR hW hP).hom.app Y ≫
      (etalePullbackTwoIso hP hR a').inv.app Y ≫
      (dmModulePullbackComp l f hR hO hP).inv.app Y ≫
      (Lm l hO hR).map e ≫
      (dmModulePullbackComp l s hR hO hP).hom.app Y ≫
      (etalePullbackTwoIso hP hR b').hom.app Y ≫
      (dmModulePullbackComp b u hR hW hP).inv.app Y := by
  have n1 : (Lm a hW hR).map ((Lm u hP hW).map n) ≫
        (dmModulePullbackComp a u hR hW hP).hom.app Y =
      (dmModulePullbackComp a u hR hW hP).hom.app ((Lm q hZ' hP).obj M) ≫
        (Lm (a.vcomp u) hP hR).map n :=
    (dmModulePullbackComp a u hR hW hP).hom.naturality n
  have n2 : (Lm (a.vcomp u) hP hR).map n ≫ (etalePullbackTwoIso hP hR a').inv.app Y =
      (etalePullbackTwoIso hP hR a').inv.app ((Lm q hZ' hP).obj M) ≫
        (Lm (l.vcomp f) hP hR).map n :=
    (etalePullbackTwoIso hP hR a').inv.naturality n
  have n3 : (Lm (l.vcomp f) hP hR).map n ≫ (dmModulePullbackComp l f hR hO hP).inv.app Y =
      (dmModulePullbackComp l f hR hO hP).inv.app ((Lm q hZ' hP).obj M) ≫
        (Lm l hO hR).map ((Lm f hP hO).map n) :=
    (dmModulePullbackComp l f hR hO hP).inv.naturality n
  have n4 : (Lm l hO hR).map ((Lm f hP hO).map n) ≫ (Lm l hO hR).map e =
      (Lm l hO hR).map ((dmModuleSquareOfCell q f q s c hZ' hP hP hO).hom.app M) ≫
        (Lm l hO hR).map ((Lm s hP hO).map n) := by
    rw [← Functor.map_comp, hn, Functor.map_comp]
  have n5 : (Lm l hO hR).map ((Lm s hP hO).map n) ≫
        (dmModulePullbackComp l s hR hO hP).hom.app Y =
      (dmModulePullbackComp l s hR hO hP).hom.app ((Lm q hZ' hP).obj M) ≫
        (Lm (l.vcomp s) hP hR).map n :=
    (dmModulePullbackComp l s hR hO hP).hom.naturality n
  have n6 : (Lm (l.vcomp s) hP hR).map n ≫ (etalePullbackTwoIso hP hR b').hom.app Y =
      (etalePullbackTwoIso hP hR b').hom.app ((Lm q hZ' hP).obj M) ≫
        (Lm (b.vcomp u) hP hR).map n :=
    (etalePullbackTwoIso hP hR b').hom.naturality n
  have n7 : (Lm (b.vcomp u) hP hR).map n ≫ (dmModulePullbackComp b u hR hW hP).inv.app Y =
      (dmModulePullbackComp b u hR hW hP).inv.app ((Lm q hZ' hP).obj M) ≫
        (Lm b hW hR).map ((Lm u hP hW).map n) :=
    (dmModulePullbackComp b u hR hW hP).inv.naturality n
  have Sa := sq_whiskerRight_app q a'.symm hZ' hP hR M
  rw [etaleTwo_symm_hom_app hP hR a' ((Lm q hZ' hP).obj M)] at Sa
  have Sb := sq_whiskerRight_app q b' hZ' hP hR M
  have Sm := sq_whiskerLeft_app l q f q s c hZ' hP hP hO hR M
  have SW := sq_whiskerRight_app g cWW hZ' hZ hR M
  have Sσa := sq_whiskerLeft_app a g π q u σ hZ' hZ hP hW hR M
  have Sσb := sq_whiskerLeft_app b g π q u σ hZ' hZ hP hW hR M
  have hb : (dmModulePullbackComp b π hR hW hZ).inv.app ((Lm g hZ' hZ).obj M) ≫
        (Lm b hW hR).map ((dmModuleSquareOfCell g π q u σ hZ' hZ hP hW).hom.app M) =
      (dmModuleSquareOfCell g (b.vcomp π) q (b.vcomp u)
          (Pseudofunctor.StrongTrans.associator b π g ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b σ ≪≫
            (Pseudofunctor.StrongTrans.associator b u q).symm) hZ' hZ hP hR).hom.app M ≫
        (dmModulePullbackComp b u hR hW hP).inv.app ((Lm q hZ' hP).obj M) := by
    rw [Sσb]
    simp only [Category.assoc, Iso.hom_inv_id_app]
    exact congrArg _ (Category.comp_id _).symm
  have ha : (Lm a hW hR).map ((dmModuleSquareOfCell g π q u σ hZ' hZ hP hW).hom.app M) ≫
        (dmModulePullbackComp a u hR hW hP).hom.app ((Lm q hZ' hP).obj M) =
      (dmModulePullbackComp a π hR hW hZ).hom.app ((Lm g hZ' hZ).obj M) ≫
        (dmModuleSquareOfCell g (a.vcomp π) q (a.vcomp u)
          (Pseudofunctor.StrongTrans.associator a π g ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a σ ≪≫
            (Pseudofunctor.StrongTrans.associator a u q).symm) hZ' hZ hP hR).hom.app M := by
    rw [Sσa]
    erw [Iso.hom_inv_id_app_assoc]
  have cell :
      (Pseudofunctor.StrongTrans.associator a π g ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a σ ≪≫
          (Pseudofunctor.StrongTrans.associator a u q).symm) ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a'.symm q ≪≫
          (Pseudofunctor.StrongTrans.associator l f q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l c ≪≫
            (Pseudofunctor.StrongTrans.associator l s q).symm) ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b' q) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cWW g ≪≫
        (Pseudofunctor.StrongTrans.associator b π g ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b σ ≪≫
          (Pseudofunctor.StrongTrans.associator b u q).symm) := by
    apply iso_eq_of_cellAt_eq
    intro V y
    simp only [cellAt_trans_hom, cellAt_whiskerLeftIso_hom, cellAt_whiskerRightIso_hom,
      Iso.symm_hom, cellAt_associator_hom, cellAt_associator_inv, Category.id_comp,
      Category.comp_id, Category.assoc]
    have i1 : cellAt a'.inv V y ≫ cellAt a'.hom V y = 𝟙 _ := by
      change cellAt a'.symm.hom V y ≫ cellAt a'.hom V y = 𝟙 _
      rw [← cellAt_trans_hom a'.symm a', Iso.symm_self_id]
      rfl
    have i2 : ∀ w, cellAt σ.hom V w ≫ cellAt σ.inv V w = 𝟙 _ := by
      intro w
      change cellAt σ.hom V w ≫ cellAt σ.symm.hom V w = 𝟙 _
      rw [← cellAt_trans_hom σ σ.symm, Iso.self_symm_id]
      rfl
    refine cell_chase _ _ _ _ _ _ _ _ (h V y) ?_ (i2 _)
    erw [← CategoryTheory.Functor.map_comp, i1, CategoryTheory.Functor.map_id]
    rfl
  have main :
      (dmModuleSquareOfCell π a π b cWW hZ hW hW hR).hom.app ((Lm g hZ' hZ).obj M) ≫
        (Lm b hW hR).map ((dmModuleSquareOfCell g π q u σ hZ' hZ hP hW).hom.app M) =
      (Lm a hW hR).map ((dmModuleSquareOfCell g π q u σ hZ' hZ hP hW).hom.app M) ≫
        (dmModulePullbackComp a u hR hW hP).hom.app ((Lm q hZ' hP).obj M) ≫
        (etalePullbackTwoIso hP hR a').inv.app ((Lm q hZ' hP).obj M) ≫
        (dmModulePullbackComp l f hR hO hP).inv.app ((Lm q hZ' hP).obj M) ≫
        (Lm l hO hR).map ((dmModuleSquareOfCell q f q s c hZ' hP hP hO).hom.app M) ≫
        (dmModulePullbackComp l s hR hO hP).hom.app ((Lm q hZ' hP).obj M) ≫
        (etalePullbackTwoIso hP hR b').hom.app ((Lm q hZ' hP).obj M) ≫
        (dmModulePullbackComp b u hR hW hP).inv.app ((Lm q hZ' hP).obj M) := by
    have mid : (dmModulePullbackComp l f hR hO hP).inv.app ((Lm q hZ' hP).obj M) ≫
          (Lm l hO hR).map ((dmModuleSquareOfCell q f q s c hZ' hP hP hO).hom.app M) ≫
          (dmModulePullbackComp l s hR hO hP).hom.app ((Lm q hZ' hP).obj M) ≫
          (etalePullbackTwoIso hP hR b').hom.app ((Lm q hZ' hP).obj M) ≫
          (dmModulePullbackComp b u hR hW hP).inv.app ((Lm q hZ' hP).obj M) =
        (dmModuleSquareOfCell q (l.vcomp f) q (l.vcomp s)
          (Pseudofunctor.StrongTrans.associator l f q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l c ≪≫
            (Pseudofunctor.StrongTrans.associator l s q).symm) hZ' hP hP hR).hom.app M ≫
          (dmModuleSquareOfCell q (l.vcomp s) q (b.vcomp u)
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b' q)
            hZ' hP hP hR).hom.app M ≫
          (dmModulePullbackComp b u hR hW hP).inv.app ((Lm q hZ' hP).obj M) := by
      erw [Sm, Sb]
      simp only [Category.assoc]
    erw [mid, ← Sa, reassoc_of% ha]
    erw [reassoc_of% (sq_trans_app q (a.vcomp u) q (l.vcomp f)
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a'.symm q) q (l.vcomp s)
      (Pseudofunctor.StrongTrans.associator l f q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l c ≪≫
        (Pseudofunctor.StrongTrans.associator l s q).symm) hZ' hP hP hP hR M)]
    erw [reassoc_of% (sq_trans_app q (a.vcomp u) q (l.vcomp s) _ q (b.vcomp u)
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b' q) hZ' hP hP hP hR M)]
    erw [reassoc_of% (sq_trans_app g (a.vcomp π) q (a.vcomp u) _ q (b.vcomp u) _
      hZ' hZ hP hP hR M)]
    rw [dmModuleSquareOfCell_hom_app π a π b cWW]
    simp only [Category.assoc]
    erw [hb, ← SW,
      reassoc_of% (sq_trans_app g (a.vcomp π) g (b.vcomp π)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cWW g) q (b.vcomp u)
        (Pseudofunctor.StrongTrans.associator b π g ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b σ ≪≫
          (Pseudofunctor.StrongTrans.associator b u q).symm) hZ' hZ hZ hP hR M)]
    simp only [Iso.trans_assoc] at cell ⊢
    rw [cell]
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  erw [reassoc_of% n1, reassoc_of% n2, reassoc_of% n3, reassoc_of% n4, reassoc_of% n5,
    reassoc_of% n6, n7]
  have := congrArg (· ≫ (Lm b hW hR).map ((Lm u hP hW).map n)) main
  simp only [Category.assoc] at this
  exact this

/-- The transported descent isomorphism of a marked cover as two square
comparisons around the pulled-back linearization. -/
private theorem overlapTransport {X H P O W R : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hH : IsDeligneMumford H) (hP : IsDeligneMumford P)
    (hO : IsDeligneMumford O) (hW : IsDeligneMumford W) (hR : IsDeligneMumford R)
    (pr act : StackInGroupoids.Hom H X) (E : DifferentialStackModules X)
    (lin : (Lm pr hX hH).obj E ⟶ (Lm act hX hH).obj E)
    (p : StackInGroupoids.Hom P X) (f s : StackInGroupoids.Hom O P)
    (t : StackInGroupoids.Hom O H)
    (before : (f ≫ p : St O ⟶ St X) ≅ t ≫ pr)
    (after : (s ≫ p : St O ⟶ St X) ≅ t ≫ act)
    (u : StackInGroupoids.Hom W P) (a b : StackInGroupoids.Hom R W)
    (l : StackInGroupoids.Hom R O)
    (a' : (l ≫ f : St R ⟶ St P) ≅ a ≫ u) (b' : (l ≫ s : St R ⟶ St P) ≅ b ≫ u) :
    (dmModulePullbackComp a u hR hW hP).hom.app ((Lm p hX hP).obj E) ≫
      (etalePullbackTwoIso hP hR a').inv.app ((Lm p hX hP).obj E) ≫
      (dmModulePullbackComp l f hR hO hP).inv.app ((Lm p hX hP).obj E) ≫
      (Lm l hO hR).map
        ((dmModuleSquareOfCell p f pr t before hX hP hH hO).hom.app E ≫
          (Lm t hH hO).map lin ≫
          (dmModuleSquareOfCell p s act t after hX hP hH hO).inv.app E) ≫
      (dmModulePullbackComp l s hR hO hP).hom.app ((Lm p hX hP).obj E) ≫
      (etalePullbackTwoIso hP hR b').hom.app ((Lm p hX hP).obj E) ≫
      (dmModulePullbackComp b u hR hW hP).inv.app ((Lm p hX hP).obj E) =
    (dmModulePullbackComp a u hR hW hP).hom.app ((Lm p hX hP).obj E) ≫
      (dmModuleSquareOfCell p (a.vcomp u) pr (l.vcomp t)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a'.symm p ≪≫
          (Pseudofunctor.StrongTrans.associator l f p ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l before ≪≫
            (Pseudofunctor.StrongTrans.associator l t pr).symm))
        hX hP hH hR).hom.app E ≫
      (Lm (l.vcomp t) hH hR).map lin ≫
      (dmModuleSquareOfCell p (b.vcomp u) act (l.vcomp t)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b'.symm p ≪≫
          (Pseudofunctor.StrongTrans.associator l s p ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l after ≪≫
            (Pseudofunctor.StrongTrans.associator l t act).symm))
        hX hP hH hR).inv.app E ≫
      (dmModulePullbackComp b u hR hW hP).inv.app ((Lm p hX hP).obj E) := by
  have Bm := sq_whiskerLeft_app l p f pr t before hX hP hH hO hR E
  have Am := sq_whiskerLeft_app l p s act t after hX hP hH hO hR E
  have C := comp_map_eq l t hR hO hH lin
  have Sa := sq_whiskerRight_app p a'.symm hX hP hR E
  rw [etaleTwo_symm_hom_app hP hR a' ((Lm p hX hP).obj E)] at Sa
  have Sb := sq_whiskerRight_app p b'.symm hX hP hR E
  rw [etaleTwo_symm_hom_app hP hR b' ((Lm p hX hP).obj E)] at Sb
  have Ainv : (dmModuleSquareOfCell p (l.vcomp s) act (l.vcomp t)
        (Pseudofunctor.StrongTrans.associator l s p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l after ≪≫
          (Pseudofunctor.StrongTrans.associator l t act).symm) hX hP hH hR).inv.app E =
      (dmModulePullbackComp l t hR hO hH).inv.app ((Lm act hX hH).obj E) ≫
        (Lm l hO hR).map
          ((dmModuleSquareOfCell p s act t after hX hP hH hO).inv.app E) ≫
        (dmModulePullbackComp l s hR hO hP).hom.app ((Lm p hX hP).obj E) := by
    refine Iso.inv_ext (f := ((dmModuleSquareOfCell p (l.vcomp s) act (l.vcomp t)
      _ hX hP hH hR).app E)) ?_
    rw [Iso.app_hom, Am]
    simp only [Category.assoc]
    erw [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
    rfl
  have Yinv : (dmModuleSquareOfCell p (b.vcomp u) act (l.vcomp t)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b'.symm p ≪≫
          (Pseudofunctor.StrongTrans.associator l s p ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l after ≪≫
            (Pseudofunctor.StrongTrans.associator l t act).symm)) hX hP hH hR).inv.app E =
      (dmModuleSquareOfCell p (l.vcomp s) act (l.vcomp t)
        (Pseudofunctor.StrongTrans.associator l s p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l after ≪≫
          (Pseudofunctor.StrongTrans.associator l t act).symm) hX hP hH hR).inv.app E ≫
        (etalePullbackTwoIso hP hR b').hom.app ((Lm p hX hP).obj E) := by
    refine Iso.inv_ext (f := ((dmModuleSquareOfCell p (b.vcomp u) act (l.vcomp t)
      _ hX hP hH hR).app E)) ?_
    erw [Iso.app_hom,
      ← sq_trans_app p (b.vcomp u) p (l.vcomp s) _ act (l.vcomp t) _ hX hP hP hH hR E, Sb]
    simp only [Category.assoc]
    erw [Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
    rfl
  erw [← sq_trans_app p (a.vcomp u) p (l.vcomp f) _ pr (l.vcomp t) _ hX hP hP hH hR E,
    Sa, Bm, Yinv, Ainv]
  simp only [Functor.map_comp, Category.assoc]
  erw [C]
  simp only [Category.assoc]

/-- The comparison of the two ambient modules commutes with the two transported
descent isomorphisms over the overlap. -/
private theorem overlapDescent {X H P₁ P₂ O₁ O₂ W R : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hH : IsDeligneMumford H)
    (hP₁ : IsDeligneMumford P₁) (hP₂ : IsDeligneMumford P₂)
    (hO₁ : IsDeligneMumford O₁) (hO₂ : IsDeligneMumford O₂)
    (hW : IsDeligneMumford W) (hR : IsDeligneMumford R)
    (pr act : StackInGroupoids.Hom H X) (E : DifferentialStackModules X)
    (lin : (Lm pr hX hH).obj E ⟶ (Lm act hX hH).obj E)
    (p₁ : StackInGroupoids.Hom P₁ X) (f₁ s₁ : StackInGroupoids.Hom O₁ P₁)
    (t₁ : StackInGroupoids.Hom O₁ H)
    (before₁ : (f₁ ≫ p₁ : St O₁ ⟶ St X) ≅ t₁ ≫ pr)
    (after₁ : (s₁ ≫ p₁ : St O₁ ⟶ St X) ≅ t₁ ≫ act)
    (p₂ : StackInGroupoids.Hom P₂ X) (f₂ s₂ : StackInGroupoids.Hom O₂ P₂)
    (t₂ : StackInGroupoids.Hom O₂ H)
    (before₂ : (f₂ ≫ p₂ : St O₂ ⟶ St X) ≅ t₂ ≫ pr)
    (after₂ : (s₂ ≫ p₂ : St O₂ ⟶ St X) ≅ t₂ ≫ act)
    (u₁ : StackInGroupoids.Hom W P₁) (u₂ : StackInGroupoids.Hom W P₂)
    (κ : (u₂ ≫ p₂ : St W ⟶ St X) ≅ u₁ ≫ p₁)
    (a b : StackInGroupoids.Hom R W)
    (l₁ : StackInGroupoids.Hom R O₁) (l₂ : StackInGroupoids.Hom R O₂)
    (a₁ : (l₁ ≫ f₁ : St R ⟶ St P₁) ≅ a ≫ u₁) (b₁ : (l₁ ≫ s₁ : St R ⟶ St P₁) ≅ b ≫ u₁)
    (a₂ : (l₂ ≫ f₂ : St R ⟶ St P₂) ≅ a ≫ u₂) (b₂ : (l₂ ≫ s₂ : St R ⟶ St P₂) ≅ b ≫ u₂)
    (θ : (l₂ ≫ t₂ : St R ⟶ St H) ≅ l₁ ≫ t₁)
    (h3 : ∀ V y, cellAt before₂.hom V ((l₂.app V).toFunctor.obj y) ≫
        (pr.app V).toFunctor.map (cellAt θ.hom V y) =
      (p₂.app V).toFunctor.map (cellAt a₂.hom V y) ≫
        cellAt κ.hom V ((a.app V).toFunctor.obj y) ≫
        (p₁.app V).toFunctor.map (cellAt a₁.inv V y) ≫
        cellAt before₁.hom V ((l₁.app V).toFunctor.obj y))
    (h4 : ∀ V y, cellAt after₂.hom V ((l₂.app V).toFunctor.obj y) ≫
        (act.app V).toFunctor.map (cellAt θ.hom V y) =
      (p₂.app V).toFunctor.map (cellAt b₂.hom V y) ≫
        cellAt κ.hom V ((b.app V).toFunctor.obj y) ≫
        (p₁.app V).toFunctor.map (cellAt b₁.inv V y) ≫
        cellAt after₁.hom V ((l₁.app V).toFunctor.obj y)) :
    (Lm a hW hR).map ((dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app E) ≫
      (dmModulePullbackComp a u₁ hR hW hP₁).hom.app ((Lm p₁ hX hP₁).obj E) ≫
      (etalePullbackTwoIso hP₁ hR a₁).inv.app ((Lm p₁ hX hP₁).obj E) ≫
      (dmModulePullbackComp l₁ f₁ hR hO₁ hP₁).inv.app ((Lm p₁ hX hP₁).obj E) ≫
      (Lm l₁ hO₁ hR).map
        ((dmModuleSquareOfCell p₁ f₁ pr t₁ before₁ hX hP₁ hH hO₁).hom.app E ≫
          (Lm t₁ hH hO₁).map lin ≫
          (dmModuleSquareOfCell p₁ s₁ act t₁ after₁ hX hP₁ hH hO₁).inv.app E) ≫
      (dmModulePullbackComp l₁ s₁ hR hO₁ hP₁).hom.app ((Lm p₁ hX hP₁).obj E) ≫
      (etalePullbackTwoIso hP₁ hR b₁).hom.app ((Lm p₁ hX hP₁).obj E) ≫
      (dmModulePullbackComp b u₁ hR hW hP₁).inv.app ((Lm p₁ hX hP₁).obj E) =
    ((dmModulePullbackComp a u₂ hR hW hP₂).hom.app ((Lm p₂ hX hP₂).obj E) ≫
      (etalePullbackTwoIso hP₂ hR a₂).inv.app ((Lm p₂ hX hP₂).obj E) ≫
      (dmModulePullbackComp l₂ f₂ hR hO₂ hP₂).inv.app ((Lm p₂ hX hP₂).obj E) ≫
      (Lm l₂ hO₂ hR).map
        ((dmModuleSquareOfCell p₂ f₂ pr t₂ before₂ hX hP₂ hH hO₂).hom.app E ≫
          (Lm t₂ hH hO₂).map lin ≫
          (dmModuleSquareOfCell p₂ s₂ act t₂ after₂ hX hP₂ hH hO₂).inv.app E) ≫
      (dmModulePullbackComp l₂ s₂ hR hO₂ hP₂).hom.app ((Lm p₂ hX hP₂).obj E) ≫
      (etalePullbackTwoIso hP₂ hR b₂).hom.app ((Lm p₂ hX hP₂).obj E) ≫
      (dmModulePullbackComp b u₂ hR hW hP₂).inv.app ((Lm p₂ hX hP₂).obj E)) ≫
    (Lm b hW hR).map ((dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app E) := by
  rw [overlapTransport hX hH hP₁ hO₁ hW hR pr act E lin p₁ f₁ s₁ t₁ before₁ after₁ u₁ a b l₁
      a₁ b₁,
    overlapTransport hX hH hP₂ hO₂ hW hR pr act E lin p₂ f₂ s₂ t₂ before₂ after₂ u₂ a b l₂
      a₂ b₂]
  have Ka := sq_whiskerLeft_app a p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW hR E
  have Kb := sq_whiskerLeft_app b p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW hR E
  have Tpr := sq_whiskerRight_app pr θ hX hH hR E
  have Tact := sq_whiskerRight_app act θ hX hH hR E
  have nat : (Lm (l₂.vcomp t₂) hH hR).map lin ≫
        (etalePullbackTwoIso hH hR θ).hom.app ((Lm act hX hH).obj E) =
      (etalePullbackTwoIso hH hR θ).hom.app ((Lm pr hX hH).obj E) ≫
        (Lm (l₁.vcomp t₁) hH hR).map lin :=
    (etalePullbackTwoIso hH hR θ).hom.naturality lin
  have c3 :
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a₂.symm p₂ ≪≫
          (Pseudofunctor.StrongTrans.associator l₂ f₂ p₂ ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l₂ before₂ ≪≫
            (Pseudofunctor.StrongTrans.associator l₂ t₂ pr).symm)) ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) θ pr =
      (Pseudofunctor.StrongTrans.associator a u₂ p₂ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a κ ≪≫
          (Pseudofunctor.StrongTrans.associator a u₁ p₁).symm) ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a₁.symm p₁ ≪≫
          (Pseudofunctor.StrongTrans.associator l₁ f₁ p₁ ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l₁ before₁ ≪≫
            (Pseudofunctor.StrongTrans.associator l₁ t₁ pr).symm)) := by
    apply iso_eq_of_cellAt_eq
    intro V y
    simp only [cellAt_trans_hom, cellAt_whiskerLeftIso_hom, cellAt_whiskerRightIso_hom,
      Iso.symm_hom, cellAt_associator_hom, cellAt_associator_inv, Category.id_comp,
      Category.comp_id]
    have i1 : cellAt a₂.inv V y ≫ cellAt a₂.hom V y = 𝟙 _ := by
      change cellAt a₂.symm.hom V y ≫ cellAt a₂.hom V y = 𝟙 _
      rw [← cellAt_trans_hom a₂.symm a₂, Iso.symm_self_id]
      rfl
    erw [Category.assoc, h3 V y, ← Functor.map_comp_assoc, i1, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have c4 :
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b₂.symm p₂ ≪≫
          (Pseudofunctor.StrongTrans.associator l₂ s₂ p₂ ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l₂ after₂ ≪≫
            (Pseudofunctor.StrongTrans.associator l₂ t₂ act).symm)) ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) θ act =
      (Pseudofunctor.StrongTrans.associator b u₂ p₂ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b κ ≪≫
          (Pseudofunctor.StrongTrans.associator b u₁ p₁).symm) ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b₁.symm p₁ ≪≫
          (Pseudofunctor.StrongTrans.associator l₁ s₁ p₁ ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l₁ after₁ ≪≫
            (Pseudofunctor.StrongTrans.associator l₁ t₁ act).symm)) := by
    apply iso_eq_of_cellAt_eq
    intro V y
    simp only [cellAt_trans_hom, cellAt_whiskerLeftIso_hom, cellAt_whiskerRightIso_hom,
      Iso.symm_hom, cellAt_associator_hom, cellAt_associator_inv, Category.id_comp,
      Category.comp_id]
    have i1 : cellAt b₂.inv V y ≫ cellAt b₂.hom V y = 𝟙 _ := by
      change cellAt b₂.symm.hom V y ≫ cellAt b₂.hom V y = 𝟙 _
      rw [← cellAt_trans_hom b₂.symm b₂, Iso.symm_self_id]
      rfl
    erw [Category.assoc, h4 V y, ← Functor.map_comp_assoc, i1, CategoryTheory.Functor.map_id,
      Category.id_comp]
  generalize hx₁ : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a₁.symm p₁ ≪≫
    (Pseudofunctor.StrongTrans.associator l₁ f₁ p₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l₁ before₁ ≪≫
      (Pseudofunctor.StrongTrans.associator l₁ t₁ pr).symm)) = x₁ at c3 ⊢
  generalize hx₂ : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a₂.symm p₂ ≪≫
    (Pseudofunctor.StrongTrans.associator l₂ f₂ p₂ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l₂ before₂ ≪≫
      (Pseudofunctor.StrongTrans.associator l₂ t₂ pr).symm)) = x₂ at c3 ⊢
  generalize hy₁ : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b₁.symm p₁ ≪≫
    (Pseudofunctor.StrongTrans.associator l₁ s₁ p₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l₁ after₁ ≪≫
      (Pseudofunctor.StrongTrans.associator l₁ t₁ act).symm)) = y₁ at c4 ⊢
  generalize hy₂ : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b₂.symm p₂ ≪≫
    (Pseudofunctor.StrongTrans.associator l₂ s₂ p₂ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l₂ after₂ ≪≫
      (Pseudofunctor.StrongTrans.associator l₂ t₂ act).symm)) = y₂ at c4 ⊢
  have e1 : (dmModuleSquareOfCell p₂ (a.vcomp u₂) p₁ (a.vcomp u₁)
        (Pseudofunctor.StrongTrans.associator a u₂ p₂ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a κ ≪≫
          (Pseudofunctor.StrongTrans.associator a u₁ p₁).symm) hX hP₂ hP₁ hR).hom.app E ≫
        (dmModuleSquareOfCell p₁ (a.vcomp u₁) pr (l₁.vcomp t₁) x₁ hX hP₁ hH hR).hom.app E =
      (dmModuleSquareOfCell p₂ (a.vcomp u₂) pr (l₂.vcomp t₂) x₂ hX hP₂ hH hR).hom.app E ≫
        (etalePullbackTwoIso hH hR θ).hom.app ((Lm pr hX hH).obj E) := by
    erw [← Tpr, sq_trans_app, sq_trans_app, c3]
    rfl
  have e2 : (dmModuleSquareOfCell p₂ (b.vcomp u₂) p₁ (b.vcomp u₁)
        (Pseudofunctor.StrongTrans.associator b u₂ p₂ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b κ ≪≫
          (Pseudofunctor.StrongTrans.associator b u₁ p₁).symm) hX hP₂ hP₁ hR).hom.app E ≫
        (dmModuleSquareOfCell p₁ (b.vcomp u₁) act (l₁.vcomp t₁) y₁ hX hP₁ hH hR).hom.app E =
      (dmModuleSquareOfCell p₂ (b.vcomp u₂) act (l₂.vcomp t₂) y₂ hX hP₂ hH hR).hom.app E ≫
        (etalePullbackTwoIso hH hR θ).hom.app ((Lm act hX hH).obj E) := by
    erw [← Tact, sq_trans_app, sq_trans_app, c4]
    rfl
  have e3 : (dmModuleSquareOfCell p₂ (b.vcomp u₂) act (l₂.vcomp t₂) y₂ hX hP₂ hH hR).inv.app E ≫
        (dmModuleSquareOfCell p₂ (b.vcomp u₂) p₁ (b.vcomp u₁)
          (Pseudofunctor.StrongTrans.associator b u₂ p₂ ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b κ ≪≫
            (Pseudofunctor.StrongTrans.associator b u₁ p₁).symm) hX hP₂ hP₁ hR).hom.app E =
      (etalePullbackTwoIso hH hR θ).hom.app ((Lm act hX hH).obj E) ≫
        (dmModuleSquareOfCell p₁ (b.vcomp u₁) act (l₁.vcomp t₁) y₁ hX hP₁ hH hR).inv.app E := by
    refine (Iso.inv_comp_eq ((dmModuleSquareOfCell p₂ (b.vcomp u₂) act (l₂.vcomp t₂) y₂
      hX hP₂ hH hR).app E)).mpr ?_
    rw [← Category.assoc]
    refine (Iso.eq_comp_inv ((dmModuleSquareOfCell p₁ (b.vcomp u₁) act (l₁.vcomp t₁) y₁
      hX hP₁ hH hR).app E)).mpr ?_
    exact e2
  have Da : (Lm a hW hR).map ((dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app E) ≫
        (dmModulePullbackComp a u₁ hR hW hP₁).hom.app ((Lm p₁ hX hP₁).obj E) =
      (dmModulePullbackComp a u₂ hR hW hP₂).hom.app ((Lm p₂ hX hP₂).obj E) ≫
        (dmModuleSquareOfCell p₂ (a.vcomp u₂) p₁ (a.vcomp u₁)
          (Pseudofunctor.StrongTrans.associator a u₂ p₂ ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a κ ≪≫
            (Pseudofunctor.StrongTrans.associator a u₁ p₁).symm) hX hP₂ hP₁ hR).hom.app E := by
    rw [Ka]
    erw [Iso.hom_inv_id_app_assoc]
  have Db : (dmModulePullbackComp b u₂ hR hW hP₂).inv.app ((Lm p₂ hX hP₂).obj E) ≫
        (Lm b hW hR).map ((dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app E) =
      (dmModuleSquareOfCell p₂ (b.vcomp u₂) p₁ (b.vcomp u₁)
          (Pseudofunctor.StrongTrans.associator b u₂ p₂ ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b κ ≪≫
            (Pseudofunctor.StrongTrans.associator b u₁ p₁).symm) hX hP₂ hP₁ hR).hom.app E ≫
        (dmModulePullbackComp b u₁ hR hW hP₁).inv.app ((Lm p₁ hX hP₁).obj E) := by
    rw [Kb]
    simp only [Category.assoc, Iso.hom_inv_id_app]
    exact congrArg _ (Category.comp_id _).symm
  simp only [Category.assoc]
  erw [reassoc_of% Da, Db, reassoc_of% e1, reassoc_of% e3, reassoc_of% nat]

/-- When the transitions of two marked covers agree on a common cover, the
comparison of two marked modules through one linearized module is compatible
with the overlap of the common cover. -/
theorem commonModuleMap_compatible {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackOver S} {act : DmStackGroupAction (G := G) X.X X.toBase}
    {Z Z₁ Z₂ P₁ P₂ W : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X.X) (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hZ : IsDeligneMumford Z) (hZ₁ : IsDeligneMumford Z₁) (hZ₂ : IsDeligneMumford Z₂)
    (hP₁ : IsDeligneMumford P₁) (hP₂ : IsDeligneMumford P₂) (hW : IsDeligneMumford W)
    {g₁ : StackInGroupoids.Hom Z Z₁} {g₂ : StackInGroupoids.Hom Z Z₂}
    {q₁ : StackInGroupoids.Hom P₁ Z₁} {q₂ : StackInGroupoids.Hom P₂ Z₂}
    {p₁ : StackInGroupoids.Hom P₁ X.X} {p₂ : StackInGroupoids.Hom P₂ X.X}
    {π : StackInGroupoids.Hom W Z} {u₁ : StackInGroupoids.Hom W P₁} {u₂ : StackInGroupoids.Hom W P₂}
    (σ₁ : (π ≫ g₁ : St W ⟶ St Z₁) ≅ u₁ ≫ q₁) (σ₂ : (π ≫ g₂ : St W ⟶ St Z₂) ≅ u₂ ≫ q₂)
    (κ : (u₂ ≫ p₂ : St W ⟶ St X.X) ≅ u₁ ≫ p₁)
    (O₁ : DmTorsorActionOverlap q₁ p₁ act) (O₂ : DmTorsorActionOverlap q₂ p₂ act)
    (hO : TransitionsAgree σ₁ σ₂ κ O₁ O₂)
    {M₁ : DifferentialStackModules Z₁} {M₂ : DifferentialStackModules Z₂}
    {E : DifferentialStackModules X.X}
    (l : (Lm (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj E ≅
      (Lm act.smul hX hGX).obj E)
    (n₁ : (Lm q₁ hZ₁ hP₁).obj M₁ ⟶ (Lm p₁ hX hP₁).obj E) [IsIso n₁]
    (n₂ : (Lm q₂ hZ₂ hP₂).obj M₂ ⟶ (Lm p₂ hX hP₂).obj E)
    (hn₁ : DmTorsorModuleMarking q₁ p₁ act O₁ hX hP₁ hZ₁ hGX n₁ l)
    (hn₂ : DmTorsorModuleMarking q₂ p₂ act O₂ hX hP₂ hZ₂ hGX n₂ l)
    (φ : (Lm π hZ hW).obj ((Lm g₂ hZ₂ hZ).obj M₂) ⟶ (Lm π hZ hW).obj ((Lm g₁ hZ₁ hZ).obj M₁))
    (hφ : φ ≫ (dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.app M₁ ≫
        (Lm u₁ hP₁ hW).map n₁ =
      (dmModuleSquareOfCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW).hom.app M₂ ≫
        (Lm u₂ hP₂ hW).map n₂ ≫
        (dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app E) :
    let R := twoFibreProductStack π π
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford π π hW hZ hW
    let a : StackInGroupoids.Hom R W := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π
    let b : StackInGroupoids.Hom R W := TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π
    let θ := dmModuleSquareOfCell π a π b (twoFibreProductComm π π) hZ hW hW hR
    (Lm a hW hR).map φ ≫ θ.hom.app _ = θ.hom.app _ ≫ (Lm b hW hR).map φ := by
  intro R hR a b θm
  obtain ⟨l₁, l₂, a₁, b₁, a₂, b₂, θcell, h1, h2, h3, h4⟩ :=
    (TransitionsAgree_iff σ₁ σ₂ κ O₁ O₂).mp hO
  have hR₁ : IsDeligneMumford (twoFibreProductStack q₁ q₁) :=
    dmStackFibreProduct_isDeligneMumford q₁ q₁ hP₁ hZ₁ hP₁
  have hR₂ : IsDeligneMumford (twoFibreProductStack q₂ q₂) :=
    dmStackFibreProduct_isDeligneMumford q₂ q₂ hP₂ hZ₂ hP₂
  have mk1 := (DmTorsorModuleMarking_iff q₁ p₁ act O₁ hX hP₁ hZ₁ hGX n₁ l).mp hn₁
  have mk2 := (DmTorsorModuleMarking_iff q₂ p₂ act O₂ hX hP₂ hZ₂ hGX n₂ l).mp hn₂
  erw [descent_hom] at mk1 mk2
  have I1 := overlapPull hZ hZ₁ hP₁ hW hR hR₁ g₁ q₁ π u₁ σ₁ a b
    (twoFibreProductComm π π) _ _ (twoFibreProductComm q₁ q₁) l₁ a₁ b₁ h1 n₁ _ mk1
  have I2 := overlapPull hZ hZ₂ hP₂ hW hR hR₂ g₂ q₂ π u₂ σ₂ a b
    (twoFibreProductComm π π) _ _ (twoFibreProductComm q₂ q₂) l₂ a₂ b₂ h2 n₂ _ mk2
  have key := overlapDescent hX hGX hP₁ hP₂ hR₁ hR₂ hW hR
    (groupSchemeActionProjectionPseudofunctor G X) act.smul E l.hom
    p₁ _ _ O₁.transition O₁.before O₁.afterAction
    p₂ _ _ O₂.transition O₂.before O₂.afterAction
    u₁ u₂ κ a b l₁ l₂ a₁ b₁ a₂ b₂ θcell h3 h4
  have hφ' : φ ≫ ((dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.app M₁ ≫
        (Lm u₁ hP₁ hW).map n₁) =
      (dmModuleSquareOfCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW).hom.app M₂ ≫
        (Lm u₂ hP₂ hW).map n₂ ≫
        (dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app E := hφ
  have s1 := congrArg (fun k => (Lm b hW hR).map k) hφ'
  have s2 := congrArg (fun k => (Lm a hW hR).map k) hφ'
  rw [← cancel_mono ((Lm b hW hR).map
    ((dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.app M₁ ≫ (Lm u₁ hP₁ hW).map n₁))]
  simp only [Functor.map_comp, Category.assoc] at I1 I2 s1 s2 key ⊢
  erw [I1, reassoc_of% s2, s1, reassoc_of% I2, key]

end HodgeAtoms
