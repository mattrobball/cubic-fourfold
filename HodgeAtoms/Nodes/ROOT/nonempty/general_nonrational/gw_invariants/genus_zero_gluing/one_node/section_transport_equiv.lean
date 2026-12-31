module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
set_option quotPrecheck false in
/-- The map to `Y` of the stable map `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y) ((stableMapFamily Y n β).obj z).base.hom

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => (stableMapDMRealization Y n β).X
local notation "U(" T ")" => twoFibreProductStack (T).p (T).q
local notation "π(" T ")" => TauCeti.Stack.twoFiberProduct.fst.{1,0} (T).p (T).q
local notation "Cell(" X "," Y ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory (F := StackInGroupoids.toSchPseudofunctor X)
    (G := StackInGroupoids.toSchPseudofunctor Y)) f g
local notation "ob(" X "," S ")" => (StackInGroupoids.toSchPseudofunctor X).obj ⟨op S⟩
local notation "at(" S "," w ")" => CoGrothendieck.mk S w

section
variable {Q U V : StackInGroupoids.{0}} {K : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{0}}
  {b : ∀ z, (K).obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w), IsPullback ((K).map f) (b z) (b w) f.base}
  {p : StackInGroupoids.Hom U Q} {q : StackInGroupoids.Hom V Q}
theorem SectionStack.transportEquiv (A : SectionStack K b h q)
    (l : StackInGroupoids.Hom U V) (hl : l.IsFiberwiseEquiv)
    (o : Nonempty (Cell(U,Q;p,l.vcomp q))) :
    ∃ B : SectionStack K b h p, ∀ (S : Scheme.{0}) (w : ob(U,S)),
      ∃ α : fib[p,⟨op S⟩].obj w ≅ fib[q,⟨op S⟩].obj (fib[l,⟨op S⟩].obj w),
        (B.point at(S,w)).1 ≫ K.map ((CoGrothendieck.ι _ S).map α.hom) =
          (A.point at(S,fib[l,⟨op S⟩].obj w)).1 := by
  obtain ⟨oc⟩ := o
  let Bpt : ∀ w : CoGrothendieck U.toSchPseudofunctor,
      (sectionPresheaf K b h).obj (op ((CoGrothendieck.map p).obj w)) :=
    fun w => (sectionPresheaf K b h).map
      ((CoGrothendieck.ι Q.toSchPseudofunctor w.base).map
        ((oc.hom.as.app ⟨op w.base⟩).toNatTrans.app w.fiber)).op
      (A.point ((CoGrothendieck.map l).obj w))
  let a : ∀ w : CoGrothendieck U.toSchPseudofunctor, w.base ⟶ K.obj ((CoGrothendieck.map p).obj w) :=
    fun w => (Bpt w).1
  have hcdF : ∀ {S : Scheme.{0}} (x : ob(U,S)),
      (oc.hom.as.app ⟨op S⟩).toNatTrans.app x ≫ (oc.inv.as.app ⟨op S⟩).toNatTrans.app x = 𝟙 _ := by
    intro S x
    exact congrArg (fun m => (m.as.app ⟨op S⟩).toNatTrans.app x) oc.hom_inv_id
  have hdcF : ∀ {S : Scheme.{0}} (x : ob(U,S)),
      (oc.inv.as.app ⟨op S⟩).toNatTrans.app x ≫ (oc.hom.as.app ⟨op S⟩).toNatTrans.app x = 𝟙 _ := by
    intro S x
    exact congrArg (fun m => (m.as.app ⟨op S⟩).toNatTrans.app x) oc.inv_hom_id
  have hc_pull : ∀ w : CoGrothendieck U.toSchPseudofunctor,
      a w ≫ K.map ((CoGrothendieck.ι Q.toSchPseudofunctor w.base).map
        ((oc.hom.as.app ⟨op w.base⟩).toNatTrans.app w.fiber)) =
        (A.point ((CoGrothendieck.map l).obj w)).1 :=
    fun w => (sectionPresheaf_map_comp K b h _ _).trans (Category.id_comp _)
  have hc_pullF : ∀ {S : Scheme.{0}} (x : ob(U,S)),
      a (CoGrothendieck.mk S x) ≫ K.map ((CoGrothendieck.ι Q.toSchPseudofunctor S).map
        ((oc.hom.as.app ⟨op S⟩).toNatTrans.app x)) =
        (A.point (CoGrothendieck.mk S (fib[l,⟨op S⟩].obj x))).1 := by
    intro S x
    exact hc_pull (CoGrothendieck.mk S x)
  have ha2 : ∀ w : CoGrothendieck U.toSchPseudofunctor,
      a w ≫ b ((CoGrothendieck.map p).obj w) = 𝟙 w.base :=
    fun w => (Bpt w).2
  have hcomp : ∀ {w w' : CoGrothendieck U.toSchPseudofunctor} (f : w ⟶ w'),
      (CoGrothendieck.map (l.vcomp q)).map f =
        (CoGrothendieck.map q).map ((CoGrothendieck.map l).map f) :=
    fun f => coGrothendieck_map_comp_map l q f
  have ha_nat : ∀ {w w' : CoGrothendieck U.toSchPseudofunctor} (f : w ⟶ w'),
      a w ≫ K.map ((CoGrothendieck.map p).map f) = f.base ≫ a w' := by
    intro w w' f
    refine (h ((CoGrothendieck.ι Q.toSchPseudofunctor w'.base).map
      ((oc.hom.as.app ⟨op w'.base⟩).toNatTrans.app w'.fiber))).hom_ext ?_ ?_
    · calc (a w ≫ K.map ((CoGrothendieck.map p).map f)) ≫
            K.map ((CoGrothendieck.ι Q.toSchPseudofunctor w'.base).map
              ((oc.hom.as.app ⟨op w'.base⟩).toNatTrans.app w'.fiber))
          = a w ≫ K.map ((CoGrothendieck.ι Q.toSchPseudofunctor w.base).map
              ((oc.hom.as.app ⟨op w.base⟩).toNatTrans.app w.fiber)) ≫
            K.map ((CoGrothendieck.map q).map ((CoGrothendieck.map l).map f)) := by
            rw [Category.assoc, ← K.map_comp,
              coGrothendieck_map_modification_naturality p (l.vcomp q) oc.hom f,
              K.map_comp, hcomp f]
        _ = (A.point ((CoGrothendieck.map l).obj w)).1 ≫
            K.map ((CoGrothendieck.map q).map ((CoGrothendieck.map l).map f)) := by
            rw [← Category.assoc, hc_pull]
        _ = f.base ≫ (A.point ((CoGrothendieck.map l).obj w')).1 :=
            A.point_comp ((CoGrothendieck.map l).map f)
        _ = (f.base ≫ a w') ≫ K.map ((CoGrothendieck.ι Q.toSchPseudofunctor w'.base).map
              ((oc.hom.as.app ⟨op w'.base⟩).toNatTrans.app w'.fiber)) := by
            rw [Category.assoc, hc_pull]
    · show (a w ≫ K.map ((CoGrothendieck.map p).map f)) ≫ b ((CoGrothendieck.map p).obj w') =
        (f.base ≫ a w') ≫ b ((CoGrothendieck.map p).obj w')
      rw [Category.assoc, (h ((CoGrothendieck.map p).map f)).w, ← Category.assoc, ha2,
        Category.assoc, ha2, Category.id_comp, Category.comp_id]
      rfl
  have ha_lift : ∀ (T : Scheme.{0}) (u u' : ob(U,T))
      (θ : fib[p,⟨op T⟩].obj u ⟶ fib[p,⟨op T⟩].obj u'),
      a (CoGrothendieck.mk T u) ≫ K.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map θ) =
        a (CoGrothendieck.mk T u') →
      ∃! e : u ⟶ u', ((p.app ⟨op T⟩).toFunctor).map e = θ := by
    intro T u u' θ hθ
    let ψ : fib[q,⟨op T⟩].obj (fib[l,⟨op T⟩].obj u) ⟶
        fib[q,⟨op T⟩].obj (fib[l,⟨op T⟩].obj u') :=
      (oc.inv.as.app ⟨op T⟩).toNatTrans.app u ≫ θ ≫ (oc.hom.as.app ⟨op T⟩).toNatTrans.app u'
    have hψθ : (oc.hom.as.app ⟨op T⟩).toNatTrans.app u ≫ ψ =
        θ ≫ (oc.hom.as.app ⟨op T⟩).toNatTrans.app u' := by
      show (oc.hom.as.app ⟨op T⟩).toNatTrans.app u ≫
          ((oc.inv.as.app ⟨op T⟩).toNatTrans.app u ≫ θ ≫
            (oc.hom.as.app ⟨op T⟩).toNatTrans.app u') =
        θ ≫ (oc.hom.as.app ⟨op T⟩).toNatTrans.app u'
      rw [← Category.assoc, hcdF u, Category.id_comp]
    have hψ : (A.point (CoGrothendieck.mk T (fib[l,⟨op T⟩].obj u))).1 ≫
        K.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map ψ) =
        (A.point (CoGrothendieck.mk T (fib[l,⟨op T⟩].obj u'))).1 := by
      rw [← hc_pullF u, ← hc_pullF u', Category.assoc, ← K.map_comp,
        ← CategoryTheory.Functor.map_comp, hψθ, CategoryTheory.Functor.map_comp, K.map_comp,
        ← Category.assoc, hθ]
    obtain ⟨e', he', huniq⟩ := A.exists_vertical ψ hψ
    haveI : ((l.app ⟨op T⟩).toFunctor).IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff l).mp hl T
    let e : u ⟶ u' := ((l.app ⟨op T⟩).toFunctor).preimage e'
    have he : ((l.app ⟨op T⟩).toFunctor).map e = e' :=
      CategoryTheory.Functor.map_preimage _ _
    have hnat_e : ((p.app ⟨op T⟩).toFunctor).map e ≫ (oc.hom.as.app ⟨op T⟩).toNatTrans.app u' =
        (oc.hom.as.app ⟨op T⟩).toNatTrans.app u ≫
          ((q.app ⟨op T⟩).toFunctor).map (((l.app ⟨op T⟩).toFunctor).map e) :=
      (oc.hom.as.app ⟨op T⟩).toNatTrans.naturality e
    have hpe : ((p.app ⟨op T⟩).toFunctor).map e = θ := by
      refine (cancel_mono ((oc.hom.as.app ⟨op T⟩).toNatTrans.app u')).mp ?_
      rw [hnat_e, he, he', hψθ]
    refine ⟨e, hpe, fun e₂ he₂ => ?_⟩
    have hnat2 : ((p.app ⟨op T⟩).toFunctor).map e₂ ≫ (oc.hom.as.app ⟨op T⟩).toNatTrans.app u' =
        (oc.hom.as.app ⟨op T⟩).toNatTrans.app u ≫
          ((q.app ⟨op T⟩).toFunctor).map (((l.app ⟨op T⟩).toFunctor).map e₂) :=
      (oc.hom.as.app ⟨op T⟩).toNatTrans.naturality e₂
    have hq2 : ((q.app ⟨op T⟩).toFunctor).map (((l.app ⟨op T⟩).toFunctor).map e₂) = ψ := by
      refine (cancel_epi ((oc.hom.as.app ⟨op T⟩).toNatTrans.app u)).mp ?_
      rw [← hnat2, he₂, hψθ]
    exact ((l.app ⟨op T⟩).toFunctor).map_injective ((huniq _ hq2).trans he.symm)
  have ha_point : ∀ (T : Scheme.{0}) (m : ob(Q,T)) (s : T ⟶ K.obj (CoGrothendieck.mk T m)),
      s ≫ b (CoGrothendieck.mk T m) = 𝟙 T →
      ∃ (u : ob(U,T)) (θ : m ≅ ((p.app ⟨op T⟩).toFunctor).obj u),
        s ≫ K.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map θ.hom) =
          a (CoGrothendieck.mk T u) := by
    intro T m s hs
    obtain ⟨v, θ0, hσ⟩ := A.exists_point T m ⟨s, hs⟩
    have hσ1 : s ≫ K.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map θ0.hom) =
        (A.point (CoGrothendieck.mk T v)).1 := by
      have htmp := sectionPresheaf_map_comp K b h
        ((CoGrothendieck.ι Q.toSchPseudofunctor T).map θ0.hom)
        (A.point (CoGrothendieck.mk T v))
      rw [hσ] at htmp
      exact htmp.trans (Category.id_comp _)
    haveI : ((l.app ⟨op T⟩).toFunctor).IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff l).mp hl T
    let u : ob(U,T) := ((l.app ⟨op T⟩).toFunctor).objPreimage v
    let θ1 : fib[l,⟨op T⟩].obj u ≅ v := ((l.app ⟨op T⟩).toFunctor).objObjPreimageIso v
    let eu : fib[p,⟨op T⟩].obj u ≅ fib[q,⟨op T⟩].obj v :=
      { hom := (oc.hom.as.app ⟨op T⟩).toNatTrans.app u ≫ ((q.app ⟨op T⟩).toFunctor).map θ1.hom
        inv := ((q.app ⟨op T⟩).toFunctor).map θ1.inv ≫ (oc.inv.as.app ⟨op T⟩).toNatTrans.app u
        hom_inv_id := by
          rw [Category.assoc, ← Category.assoc (((q.app ⟨op T⟩).toFunctor).map θ1.hom)
            (((q.app ⟨op T⟩).toFunctor).map θ1.inv) ((oc.inv.as.app ⟨op T⟩).toNatTrans.app u),
            ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
            Category.id_comp, hcdF u]
        inv_hom_id := by
          rw [Category.assoc, ← Category.assoc ((oc.inv.as.app ⟨op T⟩).toNatTrans.app u)
            ((oc.hom.as.app ⟨op T⟩).toNatTrans.app u) (((q.app ⟨op T⟩).toFunctor).map θ1.hom),
            hdcF u, Category.id_comp, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id] }
    have heu_inv : eu.inv = ((q.app ⟨op T⟩).toFunctor).map θ1.inv ≫
        (oc.inv.as.app ⟨op T⟩).toNatTrans.app u := rfl
    have e1 : (θ0.hom ≫ (((q.app ⟨op T⟩).toFunctor).map θ1.inv ≫
        (oc.inv.as.app ⟨op T⟩).toNatTrans.app u)) ≫
        (oc.hom.as.app ⟨op T⟩).toNatTrans.app u =
        θ0.hom ≫ ((q.app ⟨op T⟩).toFunctor).map θ1.inv := by
      rw [Category.assoc, Category.assoc (((q.app ⟨op T⟩).toFunctor).map θ1.inv)
        ((oc.inv.as.app ⟨op T⟩).toNatTrans.app u) ((oc.hom.as.app ⟨op T⟩).toNatTrans.app u),
        hdcF u]
      exact congrArg (θ0.hom ≫ ·) (Category.comp_id _)
    refine ⟨u, θ0.trans eu.symm, (cancel_mono (K.map
      ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
        ((oc.hom.as.app ⟨op T⟩).toNatTrans.app u)))).mp ?_⟩
    calc (s ≫ K.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map (θ0.trans eu.symm).hom)) ≫
          K.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
            ((oc.hom.as.app ⟨op T⟩).toNatTrans.app u))
        = s ≫ K.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map θ0.hom) ≫
          K.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
            (((q.app ⟨op T⟩).toFunctor).map θ1.inv)) := by
          rw [Category.assoc, Iso.trans_hom, Iso.symm_hom, heu_inv, ← K.map_comp,
            ← CategoryTheory.Functor.map_comp, e1, CategoryTheory.Functor.map_comp, K.map_comp]
      _ = (A.point (CoGrothendieck.mk T v)).1 ≫
          K.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
            (((q.app ⟨op T⟩).toFunctor).map θ1.inv)) := by
          rw [← Category.assoc, hσ1]
      _ = (A.point (CoGrothendieck.mk T (fib[l,⟨op T⟩].obj u))).1 :=
          A.point_vertical θ1.inv
      _ = a (CoGrothendieck.mk T u) ≫ K.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
            ((oc.hom.as.app ⟨op T⟩).toNatTrans.app u)) := (hc_pullF u).symm
  obtain ⟨B, hB⟩ := exists_sectionStack_of_points K b h p a ha2 ha_nat ha_lift ha_point
  refine ⟨B, fun S w => ⟨Iso.mk ((oc.hom.as.app ⟨op S⟩).toNatTrans.app w)
    ((oc.inv.as.app ⟨op S⟩).toNatTrans.app w) (hcdF w) (hdcF w), ?_⟩⟩
  show (B.point (CoGrothendieck.mk S w)).1 ≫
      K.map ((CoGrothendieck.ι Q.toSchPseudofunctor S).map
        ((oc.hom.as.app ⟨op S⟩).toNatTrans.app w)) =
    (A.point (CoGrothendieck.mk S (fib[l,⟨op S⟩].obj w))).1
  rw [hB]
  exact hc_pullF w
end
end HodgeAtoms.Stack
