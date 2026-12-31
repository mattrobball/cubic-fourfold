module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory MonObj
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {X : StackInGroupoids.{u}} {toBaseX : StackInGroupoids.Hom X (schemeStack S)}

/-- The whiskered action face of the action groupoid is 2-Cartesian over the structure
morphism of the group. -/
theorem actionActWhisker_isTwoCartesian (a : DmStackGroupAction (G := G) X toBaseX) :
    IsTwoCartesian a.actWhisker
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
        (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase).vcomp (actFst toBaseX))
      ((actFst toBaseX).vcomp (groupToBase (G := G))) (groupToBase (G := G)) := by
  have hSsub : ∀ (b : Scheme.{u}ᵒᵖ)
      {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (p q : u ⟶ v), p = q :=
    fun b u v p q => @hom_schemeFibre_eq S b u v p q
  have hGsub : ∀ (b : Scheme.{u}ᵒᵖ)
      {u v : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩} (p q : u ⟶ v), p = q :=
    fun b u v p q => @hom_schemeFibre_eq G.left b u v p q
  have hS_obj_eq : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (e : u ≅ v), u = v := fun _ _ _ e =>
    ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom))
  have hG_obj_eq : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩}
      (e : u ≅ v), u = v := fun _ _ _ e =>
    ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom))
  have hSeqS : ∀ {K : StackInGroupoids.{u}} (f g : K.Hom (schemeStack S)),
      (∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (p : K.toSchPseudofunctor.obj b),
        ((f.app b).toFunctor.obj p) = ((g.app b).toFunctor.obj p)) → f = g := by
    intro K f g hobj
    have happ : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, f.app b = g.app b := by
      intro b
      apply CategoryTheory.Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun p => hobj b p) ?_
      intro X Y φ
      exact @hom_schemeFibre_eq S _ _ _ _ _
    match f, g, happ with
    | ⟨a1, n1, _, _, _⟩, ⟨a2, n2, _, _, _⟩, happ =>
        have ha : a1 = a2 := funext happ
        subst ha
        congr 1
        funext a b φ
        apply CategoryTheory.Iso.ext
        ext x
        exact @hom_schemeFibre_eq S _ _ _ _ _
  have hcell : a.actWhisker.vcomp ((actFst toBaseX).vcomp (groupToBase (G := G))) =
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
        (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase).vcomp
          (actFst toBaseX))).vcomp (groupToBase (G := G)) := by
    rw [← strongTrans_vcomp_assoc, a.actWhisker_fst, strongTrans_vcomp_assoc]
    apply hSeqS
    intro b q
    exact ULift.ext (Discrete.ext ((Discrete.eq_of_hom q.iso.hom).trans
      (Discrete.eq_of_hom q.snd.iso.hom).symm))
  let cell :=
    @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hcell
  let sq : TwoCartesianSquare ((actFst toBaseX).vcomp (groupToBase (G := G)))
      (groupToBase (G := G)) :=
    { isGroupoidValued_source := (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).X.isGroupoid
      isGroupoidValued_target := (schemeStack S).isGroupoid
      isGroupoidValued_base := (schemeStack G.left).isGroupoid
      apex := (twoFibreProductStack (groupToBase (G := G))
        (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase).toSchPseudofunctor
      fst := a.actWhisker
      snd := (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
        (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase).vcomp (actFst toBaseX)
      comm := cell
      isEquivalence := fun b => by
        let invF := ((schemeStackMap ((Over.forget S).map (ι[G]))).app ⟨b⟩).toFunctor
        have hInv_base : ∀ g : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩,
            ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj (invF.obj g) =
              ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj g := fun g => by
          show ULift.up (Discrete.mk ((g.down.as ≫ (Over.forget S).map (ι[G])) ≫ G.hom)) =
            ULift.up (Discrete.mk (g.down.as ≫ G.hom))
          congr 2; rw [Category.assoc]; exact congrArg (g.down.as ≫ ·) (Over.w (ι[G]))
        have hSmul_over : ∀ p : (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩,
            (toBaseX.app ⟨b⟩).toFunctor.obj ((a.smul.app ⟨b⟩).toFunctor.obj p) =
              (toBaseX.app ⟨b⟩).toFunctor.obj p.snd := fun p =>
          congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) a.smul_over
        have hToUnit : (Over.forget S).map (CartesianMonoidalCategory.toUnit G) = G.hom :=
          (Category.comp_id _).symm.trans (Over.w (CartesianMonoidalCategory.toUnit G))
        have hMul_inv : ∀ (g : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩)
            (g₁ g₂ : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩)
            (iso12 : ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj g₁ ≅
              ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj g₂)
            (m : G ⟶ G ⊗ G)
            (hm1 : m ≫ CartesianMonoidalCategory.fst G G = 𝟙 G ∨
              m ≫ CartesianMonoidalCategory.fst G G = ι[G])
            (hm_g1 : g₁ = ((schemeStackMap ((Over.forget S).map (m ≫ CartesianMonoidalCategory.fst G G))).app ⟨b⟩).toFunctor.obj g)
            (hm_g2 : g₂ = ((schemeStackMap ((Over.forget S).map (m ≫ CartesianMonoidalCategory.snd G G))).app ⟨b⟩).toFunctor.obj g)
            (hm_mul : m ≫ μ[G] = CartesianMonoidalCategory.toUnit G ≫ η[G]),
            (a.mulStack.app ⟨b⟩).toFunctor.obj
              ({ fst := g₁, snd := g₂, iso := iso12 } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩) =
              ((schemeStackMap ((Over.forget S).map (η[G]))).app ⟨b⟩).toFunctor.obj
                (((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj g) := by
          intro g g₁ g₂ iso12 m _ hm_g1 hm_g2 hm_mul
          let u : (overStack (G ⊗ G)).toSchPseudofunctor.obj ⟨b⟩ :=
            ((schemeStackMap ((Over.forget S).map m)).app ⟨b⟩).toFunctor.obj g
          let p0 : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩ :=
            { fst := g₁, snd := g₂, iso := iso12 }
          have hfst : ((a.schemeProdCompare.app ⟨b⟩).toFunctor.obj u).fst = g₁ := by
            have h := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj u) a.schemeProdCompare_fst
            rw [hm_g1]
            exact h.trans (by
              show ULift.up (Discrete.mk ((g.down.as ≫ (Over.forget S).map m) ≫
                (Over.forget S).map (CartesianMonoidalCategory.fst G G))) =
                ULift.up (Discrete.mk (g.down.as ≫ (Over.forget S).map (m ≫ CartesianMonoidalCategory.fst G G)))
              congr 2)
          have hsnd : ((a.schemeProdCompare.app ⟨b⟩).toFunctor.obj u).snd = g₂ := by
            have h := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj u) a.schemeProdCompare_snd
            rw [hm_g2]
            exact h.trans (by
              show ULift.up (Discrete.mk ((g.down.as ≫ (Over.forget S).map m) ≫
                (Over.forget S).map (CartesianMonoidalCategory.snd G G))) =
                ULift.up (Discrete.mk (g.down.as ≫ (Over.forget S).map (m ≫ CartesianMonoidalCategory.snd G G)))
              congr 2)
          let ePair : (a.schemeProdCompare.app ⟨b⟩).toFunctor.obj u ≅ p0 :=
            Limits.CategoricalPullback.mkIso (eqToIso hfst) (eqToIso hsnd) (hSsub b _ _)
          have hmul_eq : (a.mulStack.app ⟨b⟩).toFunctor.obj
              ((a.schemeProdCompare.app ⟨b⟩).toFunctor.obj u) =
              (a.mulStack.app ⟨b⟩).toFunctor.obj p0 :=
            hG_obj_eq b ((a.mulStack.app ⟨b⟩).toFunctor.mapIso ePair)
          rw [← hmul_eq]
          have hmon := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj u) a.mulStack_eq_monoidal
          refine hmon.trans ?_
          show ULift.up (Discrete.mk ((g.down.as ≫ (Over.forget S).map m) ≫ (Over.forget S).map (μ[G]))) =
            ULift.up (Discrete.mk ((g.down.as ≫ G.hom) ≫ (Over.forget S).map (η[G])))
          congr 2
          rw [Category.assoc, ← Functor.map_comp, hm_mul, Functor.map_comp, hToUnit, Category.assoc]
        -- Helper for naturality of functor equalities
        have hmap_eq : ∀ {A B : StackInGroupoids.{u}} {t₁ t₂ : A.Hom B} (ht : t₁ = t₂)
            {p₁ p₂ : A.toSchPseudofunctor.obj ⟨b⟩} (ψ : p₁ ⟶ p₂),
            (t₁.app ⟨b⟩).toFunctor.map ψ ≫
              (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₂) ht)).hom =
              (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₁) ht)).hom ≫
                (t₂.app ⟨b⟩).toFunctor.map ψ := by
          intro A B t₁ t₂ ht p₁ p₂ ψ; subst ht; simp
        -- Cancel g₁ · (g₂ · z) ≅ z when mulStack(g₁, g₂) = 1
        let cancelIso : ∀ (g₁ g₂ : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩)
            (z : X.toSchPseudofunctor.obj ⟨b⟩)
            (iso1 : ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj g₁ ≅ (toBaseX.app ⟨b⟩).toFunctor.obj z)
            (iso2 : ((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj g₂ ≅ (toBaseX.app ⟨b⟩).toFunctor.obj z)
            (hmul : (a.mulStack.app ⟨b⟩).toFunctor.obj
              ({ fst := g₁, snd := g₂, iso := iso1 ≪≫ iso2.symm } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩) =
              ((schemeStackMap ((Over.forget S).map (η[G]))).app ⟨b⟩).toFunctor.obj
                ((toBaseX.app ⟨b⟩).toFunctor.obj z)),
            (a.smul.app ⟨b⟩).toFunctor.obj
              ({ fst := g₁
                 snd := (a.smul.app ⟨b⟩).toFunctor.obj { fst := g₂, snd := z, iso := iso2 }
                 iso := iso1 ≪≫ (eqToIso (hSmul_over { fst := g₂, snd := z, iso := iso2 })).symm } :
                (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ≅ z :=
          fun g₁ g₂ z iso1 iso2 hmul =>
            let g12 : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩ :=
              { fst := g₁, snd := g₂, iso := iso1 ≪≫ iso2.symm }
            let t : (tripDom (G := G) toBaseX).toSchPseudofunctor.obj ⟨b⟩ :=
              { fst := g12, snd := z, iso := iso1 }
            let p2 : (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩ :=
              { fst := g₂, snd := z, iso := iso2 }
            let pOuter : (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩ :=
              { fst := g₁
                snd := (a.smul.app ⟨b⟩).toFunctor.obj p2
                iso := iso1 ≪≫ (eqToIso (hSmul_over p2)).symm }
            have hA1 : ((a.actWhisker.app ⟨b⟩).toFunctor.obj
                ((a.assoc.app ⟨b⟩).toFunctor.obj t)).fst = g₁ := by
              have h1 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((a.assoc.app ⟨b⟩).toFunctor.obj t))
                a.actWhisker_fst
              have h2 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.assoc_fst
              exact h1.trans h2
            have hInner_fst : (((a.assoc.app ⟨b⟩).toFunctor.obj t).snd).fst = g₂ :=
              congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.assoc_snd_fst
            have hInner_snd : (((a.assoc.app ⟨b⟩).toFunctor.obj t).snd).snd = z :=
              congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.assoc_snd_snd
            let eInner : ((a.assoc.app ⟨b⟩).toFunctor.obj t).snd ≅ p2 :=
              Limits.CategoricalPullback.mkIso (eqToIso hInner_fst) (eqToIso hInner_snd) (hSsub b _ _)
            have hA2_eq : ((a.actWhisker.app ⟨b⟩).toFunctor.obj
                ((a.assoc.app ⟨b⟩).toFunctor.obj t)).snd =
                (a.smul.app ⟨b⟩).toFunctor.obj (((a.assoc.app ⟨b⟩).toFunctor.obj t).snd) :=
              congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((a.assoc.app ⟨b⟩).toFunctor.obj t))
                a.actWhisker_snd
            let eOuter : pOuter ≅ (a.actWhisker.app ⟨b⟩).toFunctor.obj
                ((a.assoc.app ⟨b⟩).toFunctor.obj t) :=
              Limits.CategoricalPullback.mkIso (eqToIso hA1.symm)
                (((a.smul.app ⟨b⟩).toFunctor.mapIso eInner).symm ≪≫ eqToIso hA2_eq.symm)
                (hSsub b _ _)
            have hM1 : ((a.mulWhisker.app ⟨b⟩).toFunctor.obj t).fst =
                ((a.unitMap.app ⟨b⟩).toFunctor.obj z).fst := by
              have h1 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.mulWhisker_fst
              have h2 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) a.unitMap_fst
              exact h1.trans (hmul.trans h2.symm)
            have hM2 : ((a.mulWhisker.app ⟨b⟩).toFunctor.obj t).snd =
                ((a.unitMap.app ⟨b⟩).toFunctor.obj z).snd := by
              have h1 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.mulWhisker_snd
              have h2 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) a.unitMap_snd
              exact h1.trans h2.symm
            let eMul : (a.mulWhisker.app ⟨b⟩).toFunctor.obj t ≅
                (a.unitMap.app ⟨b⟩).toFunctor.obj z :=
              Limits.CategoricalPullback.mkIso (eqToIso hM1) (eqToIso hM2) (hSsub b _ _)
            have hMulSmul : (a.smul.app ⟨b⟩).toFunctor.obj
                ((a.actWhisker.app ⟨b⟩).toFunctor.obj ((a.assoc.app ⟨b⟩).toFunctor.obj t)) =
                (a.smul.app ⟨b⟩).toFunctor.obj ((a.mulWhisker.app ⟨b⟩).toFunctor.obj t) :=
              (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.mul_smul).symm
            have hOneSmul : (a.smul.app ⟨b⟩).toFunctor.obj
                ((a.unitMap.app ⟨b⟩).toFunctor.obj z) = z :=
              congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) a.one_smul
            ((a.smul.app ⟨b⟩).toFunctor.mapIso eOuter) ≪≫
              eqToIso hMulSmul ≪≫
              ((a.smul.app ⟨b⟩).toFunctor.mapIso eMul) ≪≫
              eqToIso hOneSmul
        -- Naturality of cancelIso
        have hCancel_nat : ∀ {g₁ g₂ g₁' g₂' : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩}
            {z z' : X.toSchPseudofunctor.obj ⟨b⟩}
            (iso1 iso2 iso1' iso2') (hmul hmul')
            (φ1 : g₁ ⟶ g₁') (φ2 : g₂ ⟶ g₂') (φz : z ⟶ z'),
            (a.smul.app ⟨b⟩).toFunctor.map
              ({ fst := φ1
                 snd := (a.smul.app ⟨b⟩).toFunctor.map
                   ({ fst := φ2, snd := φz, w := hSsub b _ _ } :
                     ({ fst := g₂, snd := z, iso := iso2 } :
                       (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                     { fst := g₂', snd := z', iso := iso2' })
                 w := hSsub b _ _ } :
                ({ fst := g₁
                   snd := (a.smul.app ⟨b⟩).toFunctor.obj { fst := g₂, snd := z, iso := iso2 }
                   iso := iso1 ≪≫ (eqToIso (hSmul_over { fst := g₂, snd := z, iso := iso2 })).symm } :
                  (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                { fst := g₁'
                  snd := (a.smul.app ⟨b⟩).toFunctor.obj { fst := g₂', snd := z', iso := iso2' }
                  iso := iso1' ≪≫ (eqToIso (hSmul_over { fst := g₂', snd := z', iso := iso2' })).symm }) ≫
              (cancelIso g₁' g₂' z' iso1' iso2' hmul').hom =
              (cancelIso g₁ g₂ z iso1 iso2 hmul).hom ≫ φz := by
          intro g₁ g₂ g₁' g₂' z z' iso1 iso2 iso1' iso2' hmul hmul' φ1 φ2 φz
          let g12 : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩ :=
            { fst := g₁, snd := g₂, iso := iso1 ≪≫ iso2.symm }
          let g12' : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩ :=
            { fst := g₁', snd := g₂', iso := iso1' ≪≫ iso2'.symm }
          let t : (tripDom (G := G) toBaseX).toSchPseudofunctor.obj ⟨b⟩ :=
            { fst := g12, snd := z, iso := iso1 }
          let t' : (tripDom (G := G) toBaseX).toSchPseudofunctor.obj ⟨b⟩ :=
            { fst := g12', snd := z', iso := iso1' }
          let ψt : t ⟶ t' :=
            { fst := { fst := φ1, snd := φ2, w := hSsub b _ _ }
              snd := φz
              w := hSsub b _ _ }
          -- Naturality of eOuter
          have hNatOuter :
              ({ fst := φ1
                 snd := (a.smul.app ⟨b⟩).toFunctor.map
                   ({ fst := φ2, snd := φz, w := hSsub b _ _ } :
                     ({ fst := g₂, snd := z, iso := iso2 } :
                       (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                     { fst := g₂', snd := z', iso := iso2' })
                 w := hSsub b _ _ } :
                ({ fst := g₁
                   snd := (a.smul.app ⟨b⟩).toFunctor.obj { fst := g₂, snd := z, iso := iso2 }
                   iso := iso1 ≪≫ (eqToIso (hSmul_over { fst := g₂, snd := z, iso := iso2 })).symm } :
                  (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                { fst := g₁'
                  snd := (a.smul.app ⟨b⟩).toFunctor.obj { fst := g₂', snd := z', iso := iso2' }
                  iso := iso1' ≪≫ (eqToIso (hSmul_over { fst := g₂', snd := z', iso := iso2' })).symm }) ≫
                (Limits.CategoricalPullback.mkIso
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((a.assoc.app ⟨b⟩).toFunctor.obj t'))
                    a.actWhisker_fst).trans (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.assoc_fst)).symm)
                  (((a.smul.app ⟨b⟩).toFunctor.mapIso
                    (Limits.CategoricalPullback.mkIso
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.assoc_snd_fst))
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.assoc_snd_snd))
                      (hSsub b _ _))).symm ≪≫
                    eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((a.assoc.app ⟨b⟩).toFunctor.obj t'))
                      a.actWhisker_snd).symm)
                  (hSsub b _ _)).hom =
                (Limits.CategoricalPullback.mkIso
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((a.assoc.app ⟨b⟩).toFunctor.obj t))
                    a.actWhisker_fst).trans (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.assoc_fst)).symm)
                  (((a.smul.app ⟨b⟩).toFunctor.mapIso
                    (Limits.CategoricalPullback.mkIso
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.assoc_snd_fst))
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.assoc_snd_snd))
                      (hSsub b _ _))).symm ≪≫
                    eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((a.assoc.app ⟨b⟩).toFunctor.obj t))
                      a.actWhisker_snd).symm)
                  (hSsub b _ _)).hom ≫
                  (a.actWhisker.app ⟨b⟩).toFunctor.map ((a.assoc.app ⟨b⟩).toFunctor.map ψt) := by
            apply Limits.CategoricalPullback.hom_ext
            · exact hGsub b _ _
            · -- Inner naturality
              have hNatInner :
                  ((a.assoc.app ⟨b⟩).toFunctor.map ψt).snd ≫
                    (Limits.CategoricalPullback.mkIso
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.assoc_snd_fst))
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.assoc_snd_snd))
                      (hSsub b _ _)).hom =
                    (Limits.CategoricalPullback.mkIso
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.assoc_snd_fst))
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.assoc_snd_snd))
                      (hSsub b _ _)).hom ≫
                      ({ fst := φ2, snd := φz, w := hSsub b _ _ } :
                        ({ fst := g₂, snd := z, iso := iso2 } :
                          (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                        { fst := g₂', snd := z', iso := iso2' }) := by
                apply Limits.CategoricalPullback.hom_ext
                · exact hGsub b _ _
                · exact hmap_eq a.assoc_snd_snd ψt
              let eI1 : ((a.assoc.app ⟨b⟩).toFunctor.obj t).snd ≅
                  ({ fst := g₂, snd := z, iso := iso2 } :
                    (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
                Limits.CategoricalPullback.mkIso
                  (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.assoc_snd_fst))
                  (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.assoc_snd_snd))
                  (hSsub b _ _)
              let eI2 : ((a.assoc.app ⟨b⟩).toFunctor.obj t').snd ≅
                  ({ fst := g₂', snd := z', iso := iso2' } :
                    (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
                Limits.CategoricalPullback.mkIso
                  (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.assoc_snd_fst))
                  (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.assoc_snd_snd))
                  (hSsub b _ _)
              have hInvSq : ∀ {C : Type _} [Category C] {a b' c d : C}
                  {f : a ⟶ c} {g : b' ⟶ d} (e1 : a ≅ b') (e2 : c ≅ d),
                  f ≫ e2.hom = e1.hom ≫ g → g ≫ e2.inv = e1.inv ≫ f := by
                intro C _ a b' c d f g e1 e2 h
                rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
              have hNatInnerInv :
                  ({ fst := φ2, snd := φz, w := hSsub b _ _ } :
                    ({ fst := g₂, snd := z, iso := iso2 } :
                      (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                    { fst := g₂', snd := z', iso := iso2' }) ≫ eI2.inv =
                    eI1.inv ≫ ((a.assoc.app ⟨b⟩).toFunctor.map ψt).snd :=
                hInvSq eI1 eI2 hNatInner
              have hSmulInner : (a.smul.app ⟨b⟩).toFunctor.map
                  ({ fst := φ2, snd := φz, w := hSsub b _ _ } :
                    ({ fst := g₂, snd := z, iso := iso2 } :
                      (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                    { fst := g₂', snd := z', iso := iso2' }) ≫
                  (a.smul.app ⟨b⟩).toFunctor.map eI2.inv =
                  (a.smul.app ⟨b⟩).toFunctor.map eI1.inv ≫
                  (a.smul.app ⟨b⟩).toFunctor.map ((a.assoc.app ⟨b⟩).toFunctor.map ψt).snd :=
                ((a.smul.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
                  ((congrArg ((a.smul.app ⟨b⟩).toFunctor.map) hNatInnerInv).trans
                    ((a.smul.app ⟨b⟩).toFunctor.map_comp _ _))
              have hActW' := hmap_eq a.actWhisker_snd.symm ((a.assoc.app ⟨b⟩).toFunctor.map ψt)
              calc (a.smul.app ⟨b⟩).toFunctor.map _ ≫
                    ((a.smul.app ⟨b⟩).toFunctor.map eI2.inv ≫
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((a.assoc.app ⟨b⟩).toFunctor.obj t'))
                        a.actWhisker_snd).symm).hom)
                  = ((a.smul.app ⟨b⟩).toFunctor.map _ ≫ (a.smul.app ⟨b⟩).toFunctor.map eI2.inv) ≫ _ :=
                      (Category.assoc _ _ _).symm
                _ = ((a.smul.app ⟨b⟩).toFunctor.map eI1.inv ≫
                      (a.smul.app ⟨b⟩).toFunctor.map ((a.assoc.app ⟨b⟩).toFunctor.map ψt).snd) ≫ _ :=
                      congrArg (· ≫ _) hSmulInner
                _ = (a.smul.app ⟨b⟩).toFunctor.map eI1.inv ≫
                      ((a.smul.app ⟨b⟩).toFunctor.map ((a.assoc.app ⟨b⟩).toFunctor.map ψt).snd ≫ _) :=
                      Category.assoc _ _ _
                _ = (a.smul.app ⟨b⟩).toFunctor.map eI1.inv ≫ (_ ≫ _) :=
                      congrArg ((a.smul.app ⟨b⟩).toFunctor.map eI1.inv ≫ ·) hActW'
                _ = _ := (Category.assoc _ _ _).symm
          -- Naturality of eMul
          have hNatMul :
              (a.mulWhisker.app ⟨b⟩).toFunctor.map ψt ≫
                (Limits.CategoricalPullback.mkIso
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.mulWhisker_fst).trans
                    (hmul'.trans (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z') a.unitMap_fst).symm)))
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.mulWhisker_snd).trans
                    (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z') a.unitMap_snd).symm))
                  (hSsub b _ _)).hom =
                (Limits.CategoricalPullback.mkIso
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.mulWhisker_fst).trans
                    (hmul.trans (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) a.unitMap_fst).symm)))
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.mulWhisker_snd).trans
                    (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) a.unitMap_snd).symm))
                  (hSsub b _ _)).hom ≫
                  (a.unitMap.app ⟨b⟩).toFunctor.map φz := by
            apply Limits.CategoricalPullback.hom_ext
            · exact hGsub b _ _
            · have h1 := hmap_eq a.mulWhisker_snd ψt
              have h2 := hmap_eq a.unitMap_snd.symm φz
              change ((a.mulWhisker.app ⟨b⟩).toFunctor.map ψt).snd ≫
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.mulWhisker_snd).trans
                    (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z') a.unitMap_snd).symm)).hom =
                (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.mulWhisker_snd).trans
                  (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) a.unitMap_snd).symm)).hom ≫
                  ((a.unitMap.app ⟨b⟩).toFunctor.map φz).snd
              have heq : ∀ {a₁ a₂ a₃ : X.toSchPseudofunctor.obj ⟨b⟩} (p : a₁ = a₂) (q : a₂ = a₃),
                  (eqToIso (p.trans q)).hom = (eqToIso p).hom ≫ (eqToIso q).hom := by
                intro a₁ a₂ a₃ p q; subst p; subst q; simp
              have hL := heq (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') a.mulWhisker_snd)
                (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z') a.unitMap_snd).symm
              have hR := heq (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) a.mulWhisker_snd)
                (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) a.unitMap_snd).symm
              refine Eq.trans (congrArg (((a.mulWhisker.app ⟨b⟩).toFunctor.map ψt).snd ≫ ·) hL)
                (Eq.trans ?_ (congrArg (· ≫ ((a.unitMap.app ⟨b⟩).toFunctor.map φz).snd) hR.symm))
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ _) h1).trans ?_
              refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) h2).trans ?_
              exact (Category.assoc _ _ _).symm
          have hNatMulSmul := hmap_eq a.mul_smul.symm ψt
          have hNatOneSmul := hmap_eq a.one_smul φz
          have hSOuter := ((a.smul.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
            ((congrArg ((a.smul.app ⟨b⟩).toFunctor.map) hNatOuter).trans
              ((a.smul.app ⟨b⟩).toFunctor.map_comp _ _))
          have hSMul := ((a.smul.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
            ((congrArg ((a.smul.app ⟨b⟩).toFunctor.map) hNatMul).trans
              ((a.smul.app ⟨b⟩).toFunctor.map_comp _ _))
          have h4sq : ∀ {C : Type _} [Category C]
              {x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : C}
              {f₀ : x₀ ⟶ y₀} {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂} {f₃ : x₃ ⟶ y₃} {f₄ : x₄ ⟶ y₄}
              {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {a₃ : x₂ ⟶ x₃} {a₄ : x₃ ⟶ x₄}
              {b₁ : y₀ ⟶ y₁} {b₂ : y₁ ⟶ y₂} {b₃ : y₂ ⟶ y₃} {b₄ : y₃ ⟶ y₄},
              f₀ ≫ b₁ = a₁ ≫ f₁ → f₁ ≫ b₂ = a₂ ≫ f₂ → f₂ ≫ b₃ = a₃ ≫ f₃ → f₃ ≫ b₄ = a₄ ≫ f₄ →
              f₀ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ f₄ := by
            intro _ _ _ _ _ _ _ _ _ _ _ _ _ f₁ f₂ _ _ _ _ _ _ _ b₂ b₃ _ h1 h2 h3 h4
            rw [← Category.assoc, h1, Category.assoc, ← Category.assoc f₁ b₂ _, h2,
              Category.assoc, ← Category.assoc f₂ b₃ _, h3,
              Category.assoc, h4, Category.assoc, Category.assoc, Category.assoc]
          exact h4sq hSOuter hNatMulSmul hSMul hNatOneSmul
        -- Build Φ and Ψ
        let Φ := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (((actFst toBaseX).vcomp (groupToBase (G := G))).app ⟨b⟩).toFunctor
          ((groupToBase (G := G)).app ⟨b⟩).toFunctor
          ((twoFibreProductStack (groupToBase (G := G))
            (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase).toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := (a.actWhisker.app ⟨b⟩).toFunctor
             snd := (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
               (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase).vcomp
                 (actFst toBaseX)).app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩) }))
        let pairInv : Limits.CategoricalPullback
            (((actFst toBaseX).vcomp (groupToBase (G := G))).app ⟨b⟩).toFunctor
            ((groupToBase (G := G)).app ⟨b⟩).toFunctor ⥤
            (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩ :=
          { obj := fun q =>
              { fst := invF.obj q.snd
                snd := q.fst.snd
                iso := ((eqToIso (hInv_base q.snd) ≪≫ q.iso.symm) ≪≫ q.fst.iso) }
            map := fun φ =>
              { fst := invF.map φ.snd
                snd := φ.fst.snd
                w := hSsub b _ _ }
            map_id := fun q => Limits.CategoricalPullback.hom_ext (invF.map_id q.snd) rfl
            map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext (invF.map_comp φ.snd ψ.snd) rfl }
        let Ψ : Limits.CategoricalPullback
            (((actFst toBaseX).vcomp (groupToBase (G := G))).app ⟨b⟩).toFunctor
            ((groupToBase (G := G)).app ⟨b⟩).toFunctor ⥤
            (twoFibreProductStack (groupToBase (G := G))
              (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase).toSchPseudofunctor.obj ⟨b⟩ :=
          { obj := fun q =>
              { fst := q.fst.fst
                snd := { fst := q.snd
                         snd := (a.smul.app ⟨b⟩).toFunctor.obj (pairInv.obj q)
                         iso := (q.iso.symm ≪≫ q.fst.iso) ≪≫
                           (eqToIso (hSmul_over (pairInv.obj q))).symm }
                iso := q.fst.iso ≪≫ (eqToIso (hSmul_over (pairInv.obj q))).symm }
            map := fun φ =>
              { fst := φ.fst.fst
                snd := { fst := φ.snd
                         snd := (a.smul.app ⟨b⟩).toFunctor.map (pairInv.map φ)
                         w := hSsub b _ _ }
                w := hSsub b _ _ }
            map_id := fun q => Limits.CategoricalPullback.hom_ext rfl
              (Limits.CategoricalPullback.hom_ext rfl
                (by change (a.smul.app ⟨b⟩).toFunctor.map (pairInv.map (𝟙 q)) = _; rw [pairInv.map_id, CategoryTheory.Functor.map_id]; rfl))
            map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext rfl
              (Limits.CategoricalPullback.hom_ext rfl
                (by change (a.smul.app ⟨b⟩).toFunctor.map (pairInv.map (φ ≫ ψ)) = _; rw [pairInv.map_comp, CategoryTheory.Functor.map_comp]; rfl)) }
        have hMulL : ∀ p : (twoFibreProductStack (groupToBase (G := G))
              (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase).toSchPseudofunctor.obj ⟨b⟩,
            (a.mulStack.app ⟨b⟩).toFunctor.obj
              ({ fst := invF.obj p.snd.fst
                 snd := p.snd.fst
                 iso := ((eqToIso (hInv_base p.snd.fst) ≪≫ p.snd.iso) ≪≫ p.snd.iso.symm) } :
                (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩) =
              ((schemeStackMap ((Over.forget S).map (η[G]))).app ⟨b⟩).toFunctor.obj
                ((toBaseX.app ⟨b⟩).toFunctor.obj p.snd.snd) := fun p =>
          (hMul_inv p.snd.fst (invF.obj p.snd.fst) p.snd.fst _
            (CartesianMonoidalCategory.lift (ι[G]) (𝟙 G))
            (Or.inr (by simp))
            (by rw [CartesianMonoidalCategory.lift_fst])
            (by
              rw [CartesianMonoidalCategory.lift_snd]
              show p.snd.fst = ULift.up (Discrete.mk (p.snd.fst.down.as ≫ (Over.forget S).map (𝟙 G)))
              rcases p.snd.fst with ⟨⟨gf⟩⟩
              exact congrArg (fun k => ULift.up (Discrete.mk k)) (by dsimp; exact (Category.comp_id _).symm))
            (GrpObj.left_inv G)).trans (congrArg _ (hS_obj_eq b p.snd.iso))
        let pairIso : ∀ p : (twoFibreProductStack (groupToBase (G := G))
              (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase).toSchPseudofunctor.obj ⟨b⟩,
            pairInv.obj (Φ.obj p) ≅
              ({ fst := invF.obj p.snd.fst
                 snd := (a.smul.app ⟨b⟩).toFunctor.obj p.snd
                 iso := (eqToIso (hInv_base p.snd.fst) ≪≫ p.snd.iso) ≪≫ (eqToIso (hSmul_over p.snd)).symm } :
                (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
          fun p => Limits.CategoricalPullback.mkIso (Iso.refl _)
            (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj p) a.actWhisker_snd)) (hSsub b _ _)
        let eSnd : ∀ p : (twoFibreProductStack (groupToBase (G := G))
              (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase).toSchPseudofunctor.obj ⟨b⟩,
            p.snd.snd ≅ ((Φ ⋙ Ψ).obj p).snd.snd := fun p =>
          ((a.smul.app ⟨b⟩).toFunctor.mapIso (pairIso p) ≪≫
            cancelIso (invF.obj p.snd.fst) p.snd.fst p.snd.snd
              (eqToIso (hInv_base p.snd.fst) ≪≫ p.snd.iso) p.snd.iso (hMulL p)).symm
        have hη : 𝟭 _ ≅ Φ ⋙ Ψ := NatIso.ofComponents
          (fun p => Limits.CategoricalPullback.mkIso
            (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj p) a.actWhisker_fst)).symm
            (Limits.CategoricalPullback.mkIso (Iso.refl _) (eSnd p) (hSsub b _ _))
            (hSsub b _ _))
          (fun {p₁ p₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact hmap_eq a.actWhisker_fst.symm φ
            · apply Limits.CategoricalPullback.hom_ext
              · exact hGsub b _ _
              · have hnat := hCancel_nat
                    (eqToIso (hInv_base p₁.snd.fst) ≪≫ p₁.snd.iso) p₁.snd.iso
                    (eqToIso (hInv_base p₂.snd.fst) ≪≫ p₂.snd.iso) p₂.snd.iso
                    (hMulL p₁) (hMulL p₂) (invF.map φ.snd.fst) φ.snd.fst φ.snd.snd
                have hPairNat : pairInv.map (Φ.map φ) ≫ (pairIso p₂).hom =
                    (pairIso p₁).hom ≫
                      ({ fst := invF.map φ.snd.fst
                         snd := (a.smul.app ⟨b⟩).toFunctor.map φ.snd
                         w := hSsub b _ _ } :
                        ({ fst := invF.obj p₁.snd.fst
                           snd := (a.smul.app ⟨b⟩).toFunctor.obj p₁.snd
                           iso := (eqToIso (hInv_base p₁.snd.fst) ≪≫ p₁.snd.iso) ≪≫ (eqToIso (hSmul_over p₁.snd)).symm } :
                          (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                        { fst := invF.obj p₂.snd.fst
                          snd := (a.smul.app ⟨b⟩).toFunctor.obj p₂.snd
                          iso := (eqToIso (hInv_base p₂.snd.fst) ≪≫ p₂.snd.iso) ≪≫ (eqToIso (hSmul_over p₂.snd)).symm }) := by
                  apply Limits.CategoricalPullback.hom_ext
                  · exact hGsub b _ _
                  · exact hmap_eq a.actWhisker_snd φ
                have hSPair := ((a.smul.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
                  ((congrArg ((a.smul.app ⟨b⟩).toFunctor.map) hPairNat).trans
                    ((a.smul.app ⟨b⟩).toFunctor.map_comp _ _))
                let iso1 := (a.smul.app ⟨b⟩).toFunctor.mapIso (pairIso p₁) ≪≫
                  cancelIso (invF.obj p₁.snd.fst) p₁.snd.fst p₁.snd.snd
                    (eqToIso (hInv_base p₁.snd.fst) ≪≫ p₁.snd.iso) p₁.snd.iso (hMulL p₁)
                let iso2 := (a.smul.app ⟨b⟩).toFunctor.mapIso (pairIso p₂) ≪≫
                  cancelIso (invF.obj p₂.snd.fst) p₂.snd.fst p₂.snd.snd
                    (eqToIso (hInv_base p₂.snd.fst) ≪≫ p₂.snd.iso) p₂.snd.iso (hMulL p₂)
                have hTotal : (a.smul.app ⟨b⟩).toFunctor.map (pairInv.map (Φ.map φ)) ≫ iso2.hom =
                    iso1.hom ≫ φ.snd.snd := by
                  have h2sq : ∀ {C : Type _} [Category C]
                      {x₀ x₁ x₂ y₀ y₁ y₂ : C}
                      {f₀ : x₀ ⟶ y₀} {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂}
                      {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {b₁ : y₀ ⟶ y₁} {b₂ : y₁ ⟶ y₂},
                      f₀ ≫ b₁ = a₁ ≫ f₁ → f₁ ≫ b₂ = a₂ ≫ f₂ →
                      f₀ ≫ (b₁ ≫ b₂) = (a₁ ≫ a₂) ≫ f₂ := by
                    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
                    rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
                  exact h2sq hSPair hnat
                change φ.snd.snd ≫ iso2.inv = iso1.inv ≫
                  (a.smul.app ⟨b⟩).toFunctor.map (pairInv.map (Φ.map φ))
                rw [Iso.comp_inv_eq, Category.assoc, hTotal, ← Category.assoc, Iso.inv_hom_id,
                  Category.id_comp])
        have hMulR : ∀ q : Limits.CategoricalPullback
              (((actFst toBaseX).vcomp (groupToBase (G := G))).app ⟨b⟩).toFunctor
              ((groupToBase (G := G)).app ⟨b⟩).toFunctor,
            (a.mulStack.app ⟨b⟩).toFunctor.obj
              ({ fst := q.snd
                 snd := invF.obj q.snd
                 iso := (q.iso.symm ≪≫ q.fst.iso) ≪≫
                   (((eqToIso (hInv_base q.snd) ≪≫ q.iso.symm) ≪≫ q.fst.iso).symm) } :
                (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩) =
              ((schemeStackMap ((Over.forget S).map (η[G]))).app ⟨b⟩).toFunctor.obj
                ((toBaseX.app ⟨b⟩).toFunctor.obj q.fst.snd) := fun q =>
          (hMul_inv q.snd q.snd (invF.obj q.snd) _
            (CartesianMonoidalCategory.lift (𝟙 G) (ι[G]))
            (Or.inl (by simp))
            (by
              rw [CartesianMonoidalCategory.lift_fst]
              show q.snd = ULift.up (Discrete.mk (q.snd.down.as ≫ (Over.forget S).map (𝟙 G)))
              rcases q.snd with ⟨⟨gs⟩⟩
              exact congrArg (fun k => ULift.up (Discrete.mk k)) (by dsimp; exact (Category.comp_id _).symm))
            (by rw [CartesianMonoidalCategory.lift_snd])
            (GrpObj.right_inv G)).trans (congrArg _ (hS_obj_eq b (q.iso.symm ≪≫ q.fst.iso)))
        have hε : Ψ ⋙ Φ ≅ 𝟭 _ := NatIso.ofComponents
          (fun q => Limits.CategoricalPullback.mkIso
            (Limits.CategoricalPullback.mkIso
              (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ψ.obj q)) a.actWhisker_fst))
              ((eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ψ.obj q)) a.actWhisker_snd)) ≪≫
                cancelIso q.snd (invF.obj q.snd) q.fst.snd
                  (q.iso.symm ≪≫ q.fst.iso)
                  (((eqToIso (hInv_base q.snd) ≪≫ q.iso.symm) ≪≫ q.fst.iso))
                  (hMulR q))
              (hSsub b _ _))
            (Iso.refl _) (hSsub b _ _))
          (fun {q₁ q₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · apply Limits.CategoricalPullback.hom_ext
              · exact hmap_eq a.actWhisker_fst (Ψ.map φ)
              · have hnat := hCancel_nat
                    (q₁.iso.symm ≪≫ q₁.fst.iso)
                    (((eqToIso (hInv_base q₁.snd) ≪≫ q₁.iso.symm) ≪≫ q₁.fst.iso))
                    (q₂.iso.symm ≪≫ q₂.fst.iso)
                    (((eqToIso (hInv_base q₂.snd) ≪≫ q₂.iso.symm) ≪≫ q₂.fst.iso))
                    (hMulR q₁) (hMulR q₂) φ.snd (invF.map φ.snd) φ.fst.snd
                have hAW := hmap_eq a.actWhisker_snd (Ψ.map φ)
                calc ((a.actWhisker.app ⟨b⟩).toFunctor.map (Ψ.map φ)).snd ≫
                      (((eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ψ.obj q₂)) a.actWhisker_snd)) ≪≫
                        cancelIso q₂.snd (invF.obj q₂.snd) q₂.fst.snd (q₂.iso.symm ≪≫ q₂.fst.iso)
                          (((eqToIso (hInv_base q₂.snd) ≪≫ q₂.iso.symm) ≪≫ q₂.fst.iso)) (hMulR q₂)).hom)
                    = (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ψ.obj q₁)) a.actWhisker_snd)).hom ≫
                        (((a.smul.app ⟨b⟩).toFunctor.map (Ψ.map φ).snd) ≫
                          (cancelIso q₂.snd (invF.obj q₂.snd) q₂.fst.snd (q₂.iso.symm ≪≫ q₂.fst.iso)
                            (((eqToIso (hInv_base q₂.snd) ≪≫ q₂.iso.symm) ≪≫ q₂.fst.iso)) (hMulR q₂)).hom) := by
                      rw [Iso.trans_hom, ← Category.assoc]
                      exact (congrArg (· ≫ (cancelIso q₂.snd (invF.obj q₂.snd) q₂.fst.snd
                        (q₂.iso.symm ≪≫ q₂.fst.iso)
                        (((eqToIso (hInv_base q₂.snd) ≪≫ q₂.iso.symm) ≪≫ q₂.fst.iso)) (hMulR q₂)).hom) hAW).trans
                        (Category.assoc _ _ _)
                  _ = (((eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ψ.obj q₁)) a.actWhisker_snd)) ≪≫
                        cancelIso q₁.snd (invF.obj q₁.snd) q₁.fst.snd (q₁.iso.symm ≪≫ q₁.fst.iso)
                          (((eqToIso (hInv_base q₁.snd) ≪≫ q₁.iso.symm) ≪≫ q₁.fst.iso)) (hMulR q₁)).hom) ≫ φ.fst.snd := by
                      rw [Iso.trans_hom, ← Category.assoc]
                      exact (Category.assoc _ _ _).trans
                        ((congrArg
                          ((eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ψ.obj q₁)) a.actWhisker_snd)).hom ≫ ·)
                          hnat).trans (Category.assoc _ _ _).symm)
            · exact hGsub b _ _)
        exact (CategoryTheory.Equivalence.mk Φ Ψ hη hε).isEquivalence_functor }
  exact ⟨sq, rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms
