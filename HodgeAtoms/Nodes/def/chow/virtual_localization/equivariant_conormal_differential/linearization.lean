module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.TensorPower.Basic
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.lowered
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.transfer
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.differential
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory MonObj

universe u

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory






variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {F X : StackInGroupoids.{u}}
  {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBaseX : StackInGroupoids.Hom X (schemeStack S)}
  {i : StackInGroupoids.Hom F X}
  {actionF : DmStackGroupAction (G := G) F toBaseF}
  {actionX : DmStackGroupAction (G := G) X toBaseX}

local notation "pr" => groupSchemeActionProjectionPseudofunctor (S := S) G

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp





private theorem flat_of_isRepresentableWith_flat {U' T' : Scheme.{u}}
    (h : (schemeStack U').toSchPseudofunctor.StrongTrans
      (schemeStack T').toSchPseudofunctor)
    (hh : IsRepresentableWith (HoldsViaSome @Flat) h) :
    Flat (yoneda.preimage (homOfStrongTrans h)) := by
  obtain ⟨R, hR⟩ := hh.2.2 T'
    (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor))
  obtain ⟨k, hpb⟩ := SpaceRep.exists_isPullback
    (X := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U')
    (Y := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T') R
  have ht : homOfStrongTrans
      (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor)) =
      𝟙 (yoneda.obj T') := by
    ext b x
    rfl
  have hi : IsIso (homOfStrongTrans
      (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor))) := by
    rw [ht]
    infer_instance
  have : IsIso k := hpb.isIso_fst_of_isIso (inst := hi)
  have hk_eq : k ≫ homOfStrongTrans h = R.toBase := by
    calc k ≫ homOfStrongTrans h =
          R.toBase ≫ homOfStrongTrans
            (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor)) :=
        hpb.w
      _ = R.toBase := by
        rw [ht]
        simp
  obtain ⟨π, hπ⟩ := hR
  have hsome : HoldsViaSome @Flat
      (yoneda.map (yoneda.preimage (homOfStrongTrans h))) := by
    rw [yoneda.map_preimage]
    refine ⟨{ U := π.U
              a := π.a ≫ k
              isEtaleAtlas := π.isEtaleAtlas.comp_iso (asIso k) }, ?_⟩
    show Flat (yoneda.preimage ((π.a ≫ k) ≫ homOfStrongTrans h))
    have hcomp : (π.a ≫ k) ≫ homOfStrongTrans h = π.a ≫ R.toBase := by
      rw [Category.assoc, hk_eq]
    rw [hcomp]
    exact hπ
  exact ((scheme_agreement _).2.2.1).mp hsome

/-- The projection `G ×_S X ⟶ X` is flat when `G ⟶ S` is. -/
@[blueprint "group_action_projection_flat"]
theorem isFlat_groupSchemeActionProjection [Flat G.hom] :
    IsFlatMorphismDMStacks (pr ⟨X, toBaseX⟩) := by
  have hprRep : IsRepresentableWith (HoldsViaSome @Flat) (pr ⟨X, toBaseX⟩) :=
    twoFibreProductSnd_isRepresentableWith (schemeOverStack G).toBase toBaseX
      (schemeStackMap_representableFlat G.hom)
  intro T t U p hpE _hpS
  apply flat_of_isRepresentableWith_flat
  have hsndRep := twoFibreProductSnd_isRepresentableWith (X := (groupSchemeActionProduct G ⟨X, toBaseX⟩).X) (S := X) (H := schemeStack T) (pr ⟨X, toBaseX⟩) t hprRep
  refine compositionRepresentable_of_comp ?_ p _ hpE hsndRep
  intro A B C k l hk hl
  have : Etale k := hk
  have : Flat l := hl
  exact MorphismProperty.comp_mem (W := @Flat) k l inferInstance inferInstance

/-- The action `G ×_S X ⟶ X` is the base change of `G ⟶ S` along `X ⟶ S`. -/
@[blueprint "group_action_map_cartesian"]
theorem isTwoCartesian_groupSchemeAction
    (actionX : DmStackGroupAction (G := G) X toBaseX) :
    IsTwoCartesian actionX.smul (actFst (G := G) toBaseX) toBaseX
      (groupToBase (G := G)) := by
  have hS_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun b u v p q => @hom_schemeFibre_eq S b u v p q
  have hG_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun b u v p q => @hom_schemeFibre_eq G.left b u v p q
  have hS_obj_eq : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (e : u ≅ v), u = v := fun _ _ _ e =>
    ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom))
  have hG_obj_eq : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩}
      (e : u ≅ v), u = v := fun _ _ _ e =>
    ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom))
  let cell :
      @CategoryTheory.Iso
        ((groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor ⟶
          (schemeStack S).toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (actionX.smul.vcomp toBaseX)
        ((actFst (G := G) toBaseX).vcomp (groupToBase (G := G))) :=
    eqToIso actionX.smul_over ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (groupToBase (G := G)) toBaseX).symm
  let sq : TwoCartesianSquare toBaseX (groupToBase (G := G)) :=
    { isGroupoidValued_source := X.isGroupoid
      isGroupoidValued_target := (schemeStack S).isGroupoid
      isGroupoidValued_base := (schemeStack G.left).isGroupoid
      apex := (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor
      fst := actionX.smul
      snd := actFst (G := G) toBaseX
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
            (toBaseX.app ⟨b⟩).toFunctor.obj ((actionX.smul.app ⟨b⟩).toFunctor.obj p) =
              (toBaseX.app ⟨b⟩).toFunctor.obj p.snd := fun p =>
          congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) actionX.smul_over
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
            (actionX.mulStack.app ⟨b⟩).toFunctor.obj
              ({ fst := g₁, snd := g₂, iso := iso12 } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩) =
              ((schemeStackMap ((Over.forget S).map (η[G]))).app ⟨b⟩).toFunctor.obj
                (((groupToBase (G := G)).app ⟨b⟩).toFunctor.obj g) := by
          intro g g₁ g₂ iso12 m _ hm_g1 hm_g2 hm_mul
          let u : (overStack (G ⊗ G)).toSchPseudofunctor.obj ⟨b⟩ :=
            ((schemeStackMap ((Over.forget S).map m)).app ⟨b⟩).toFunctor.obj g
          let p0 : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩ :=
            { fst := g₁, snd := g₂, iso := iso12 }
          have hfst : ((actionX.schemeProdCompare.app ⟨b⟩).toFunctor.obj u).fst = g₁ := by
            have h := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj u) actionX.schemeProdCompare_fst
            rw [hm_g1]
            exact h.trans (by
              show ULift.up (Discrete.mk ((g.down.as ≫ (Over.forget S).map m) ≫
                (Over.forget S).map (CartesianMonoidalCategory.fst G G))) =
                ULift.up (Discrete.mk (g.down.as ≫ (Over.forget S).map (m ≫ CartesianMonoidalCategory.fst G G)))
              congr 2)
          have hsnd : ((actionX.schemeProdCompare.app ⟨b⟩).toFunctor.obj u).snd = g₂ := by
            have h := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj u) actionX.schemeProdCompare_snd
            rw [hm_g2]
            exact h.trans (by
              show ULift.up (Discrete.mk ((g.down.as ≫ (Over.forget S).map m) ≫
                (Over.forget S).map (CartesianMonoidalCategory.snd G G))) =
                ULift.up (Discrete.mk (g.down.as ≫ (Over.forget S).map (m ≫ CartesianMonoidalCategory.snd G G)))
              congr 2)
          let ePair : (actionX.schemeProdCompare.app ⟨b⟩).toFunctor.obj u ≅ p0 :=
            Limits.CategoricalPullback.mkIso (eqToIso hfst) (eqToIso hsnd) (hS_sub b _ _)
          have hmul_eq : (actionX.mulStack.app ⟨b⟩).toFunctor.obj
              ((actionX.schemeProdCompare.app ⟨b⟩).toFunctor.obj u) =
              (actionX.mulStack.app ⟨b⟩).toFunctor.obj p0 :=
            hG_obj_eq b ((actionX.mulStack.app ⟨b⟩).toFunctor.mapIso ePair)
          rw [← hmul_eq]
          have hmon := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj u) actionX.mulStack_eq_monoidal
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
            (hmul : (actionX.mulStack.app ⟨b⟩).toFunctor.obj
              ({ fst := g₁, snd := g₂, iso := iso1 ≪≫ iso2.symm } : (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩) =
              ((schemeStackMap ((Over.forget S).map (η[G]))).app ⟨b⟩).toFunctor.obj
                ((toBaseX.app ⟨b⟩).toFunctor.obj z)),
            (actionX.smul.app ⟨b⟩).toFunctor.obj
              ({ fst := g₁
                 snd := (actionX.smul.app ⟨b⟩).toFunctor.obj { fst := g₂, snd := z, iso := iso2 }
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
                snd := (actionX.smul.app ⟨b⟩).toFunctor.obj p2
                iso := iso1 ≪≫ (eqToIso (hSmul_over p2)).symm }
            have hA1 : ((actionX.actWhisker.app ⟨b⟩).toFunctor.obj
                ((actionX.assoc.app ⟨b⟩).toFunctor.obj t)).fst = g₁ := by
              have h1 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((actionX.assoc.app ⟨b⟩).toFunctor.obj t))
                actionX.actWhisker_fst
              have h2 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.assoc_fst
              exact h1.trans h2
            have hInner_fst : (((actionX.assoc.app ⟨b⟩).toFunctor.obj t).snd).fst = g₂ :=
              congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.assoc_snd_fst
            have hInner_snd : (((actionX.assoc.app ⟨b⟩).toFunctor.obj t).snd).snd = z :=
              congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.assoc_snd_snd
            let eInner : ((actionX.assoc.app ⟨b⟩).toFunctor.obj t).snd ≅ p2 :=
              Limits.CategoricalPullback.mkIso (eqToIso hInner_fst) (eqToIso hInner_snd) (hS_sub b _ _)
            have hA2_eq : ((actionX.actWhisker.app ⟨b⟩).toFunctor.obj
                ((actionX.assoc.app ⟨b⟩).toFunctor.obj t)).snd =
                (actionX.smul.app ⟨b⟩).toFunctor.obj (((actionX.assoc.app ⟨b⟩).toFunctor.obj t).snd) :=
              congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((actionX.assoc.app ⟨b⟩).toFunctor.obj t))
                actionX.actWhisker_snd
            let eOuter : pOuter ≅ (actionX.actWhisker.app ⟨b⟩).toFunctor.obj
                ((actionX.assoc.app ⟨b⟩).toFunctor.obj t) :=
              Limits.CategoricalPullback.mkIso (eqToIso hA1.symm)
                (((actionX.smul.app ⟨b⟩).toFunctor.mapIso eInner).symm ≪≫ eqToIso hA2_eq.symm)
                (hS_sub b _ _)
            have hM1 : ((actionX.mulWhisker.app ⟨b⟩).toFunctor.obj t).fst =
                ((actionX.unitMap.app ⟨b⟩).toFunctor.obj z).fst := by
              have h1 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.mulWhisker_fst
              have h2 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) actionX.unitMap_fst
              exact h1.trans (hmul.trans h2.symm)
            have hM2 : ((actionX.mulWhisker.app ⟨b⟩).toFunctor.obj t).snd =
                ((actionX.unitMap.app ⟨b⟩).toFunctor.obj z).snd := by
              have h1 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.mulWhisker_snd
              have h2 := congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) actionX.unitMap_snd
              exact h1.trans h2.symm
            let eMul : (actionX.mulWhisker.app ⟨b⟩).toFunctor.obj t ≅
                (actionX.unitMap.app ⟨b⟩).toFunctor.obj z :=
              Limits.CategoricalPullback.mkIso (eqToIso hM1) (eqToIso hM2) (hS_sub b _ _)
            have hMulSmul : (actionX.smul.app ⟨b⟩).toFunctor.obj
                ((actionX.actWhisker.app ⟨b⟩).toFunctor.obj ((actionX.assoc.app ⟨b⟩).toFunctor.obj t)) =
                (actionX.smul.app ⟨b⟩).toFunctor.obj ((actionX.mulWhisker.app ⟨b⟩).toFunctor.obj t) :=
              (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.mul_smul).symm
            have hOneSmul : (actionX.smul.app ⟨b⟩).toFunctor.obj
                ((actionX.unitMap.app ⟨b⟩).toFunctor.obj z) = z :=
              congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) actionX.one_smul
            ((actionX.smul.app ⟨b⟩).toFunctor.mapIso eOuter) ≪≫
              eqToIso hMulSmul ≪≫
              ((actionX.smul.app ⟨b⟩).toFunctor.mapIso eMul) ≪≫
              eqToIso hOneSmul
        -- Naturality of cancelIso
        have hCancel_nat : ∀ {g₁ g₂ g₁' g₂' : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩}
            {z z' : X.toSchPseudofunctor.obj ⟨b⟩}
            (iso1 iso2 iso1' iso2') (hmul hmul')
            (φ1 : g₁ ⟶ g₁') (φ2 : g₂ ⟶ g₂') (φz : z ⟶ z'),
            (actionX.smul.app ⟨b⟩).toFunctor.map
              ({ fst := φ1
                 snd := (actionX.smul.app ⟨b⟩).toFunctor.map
                   ({ fst := φ2, snd := φz, w := hS_sub b _ _ } :
                     ({ fst := g₂, snd := z, iso := iso2 } :
                       (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                     { fst := g₂', snd := z', iso := iso2' })
                 w := hS_sub b _ _ } :
                ({ fst := g₁
                   snd := (actionX.smul.app ⟨b⟩).toFunctor.obj { fst := g₂, snd := z, iso := iso2 }
                   iso := iso1 ≪≫ (eqToIso (hSmul_over { fst := g₂, snd := z, iso := iso2 })).symm } :
                  (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                { fst := g₁'
                  snd := (actionX.smul.app ⟨b⟩).toFunctor.obj { fst := g₂', snd := z', iso := iso2' }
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
            { fst := { fst := φ1, snd := φ2, w := hS_sub b _ _ }
              snd := φz
              w := hS_sub b _ _ }
          -- Naturality of eOuter
          have hNatOuter :
              ({ fst := φ1
                 snd := (actionX.smul.app ⟨b⟩).toFunctor.map
                   ({ fst := φ2, snd := φz, w := hS_sub b _ _ } :
                     ({ fst := g₂, snd := z, iso := iso2 } :
                       (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                     { fst := g₂', snd := z', iso := iso2' })
                 w := hS_sub b _ _ } :
                ({ fst := g₁
                   snd := (actionX.smul.app ⟨b⟩).toFunctor.obj { fst := g₂, snd := z, iso := iso2 }
                   iso := iso1 ≪≫ (eqToIso (hSmul_over { fst := g₂, snd := z, iso := iso2 })).symm } :
                  (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                { fst := g₁'
                  snd := (actionX.smul.app ⟨b⟩).toFunctor.obj { fst := g₂', snd := z', iso := iso2' }
                  iso := iso1' ≪≫ (eqToIso (hSmul_over { fst := g₂', snd := z', iso := iso2' })).symm }) ≫
                (Limits.CategoricalPullback.mkIso
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((actionX.assoc.app ⟨b⟩).toFunctor.obj t'))
                    actionX.actWhisker_fst).trans (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.assoc_fst)).symm)
                  (((actionX.smul.app ⟨b⟩).toFunctor.mapIso
                    (Limits.CategoricalPullback.mkIso
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.assoc_snd_fst))
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.assoc_snd_snd))
                      (hS_sub b _ _))).symm ≪≫
                    eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((actionX.assoc.app ⟨b⟩).toFunctor.obj t'))
                      actionX.actWhisker_snd).symm)
                  (hS_sub b _ _)).hom =
                (Limits.CategoricalPullback.mkIso
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((actionX.assoc.app ⟨b⟩).toFunctor.obj t))
                    actionX.actWhisker_fst).trans (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.assoc_fst)).symm)
                  (((actionX.smul.app ⟨b⟩).toFunctor.mapIso
                    (Limits.CategoricalPullback.mkIso
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.assoc_snd_fst))
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.assoc_snd_snd))
                      (hS_sub b _ _))).symm ≪≫
                    eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((actionX.assoc.app ⟨b⟩).toFunctor.obj t))
                      actionX.actWhisker_snd).symm)
                  (hS_sub b _ _)).hom ≫
                  (actionX.actWhisker.app ⟨b⟩).toFunctor.map ((actionX.assoc.app ⟨b⟩).toFunctor.map ψt) := by
            apply Limits.CategoricalPullback.hom_ext
            · exact hG_sub b _ _
            · -- Inner naturality
              have hNatInner :
                  ((actionX.assoc.app ⟨b⟩).toFunctor.map ψt).snd ≫
                    (Limits.CategoricalPullback.mkIso
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.assoc_snd_fst))
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.assoc_snd_snd))
                      (hS_sub b _ _)).hom =
                    (Limits.CategoricalPullback.mkIso
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.assoc_snd_fst))
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.assoc_snd_snd))
                      (hS_sub b _ _)).hom ≫
                      ({ fst := φ2, snd := φz, w := hS_sub b _ _ } :
                        ({ fst := g₂, snd := z, iso := iso2 } :
                          (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                        { fst := g₂', snd := z', iso := iso2' }) := by
                apply Limits.CategoricalPullback.hom_ext
                · exact hG_sub b _ _
                · exact hmap_eq actionX.assoc_snd_snd ψt
              let eI1 : ((actionX.assoc.app ⟨b⟩).toFunctor.obj t).snd ≅
                  ({ fst := g₂, snd := z, iso := iso2 } :
                    (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
                Limits.CategoricalPullback.mkIso
                  (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.assoc_snd_fst))
                  (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.assoc_snd_snd))
                  (hS_sub b _ _)
              let eI2 : ((actionX.assoc.app ⟨b⟩).toFunctor.obj t').snd ≅
                  ({ fst := g₂', snd := z', iso := iso2' } :
                    (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
                Limits.CategoricalPullback.mkIso
                  (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.assoc_snd_fst))
                  (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.assoc_snd_snd))
                  (hS_sub b _ _)
              have hInvSq : ∀ {C : Type _} [Category C] {a b' c d : C}
                  {f : a ⟶ c} {g : b' ⟶ d} (e1 : a ≅ b') (e2 : c ≅ d),
                  f ≫ e2.hom = e1.hom ≫ g → g ≫ e2.inv = e1.inv ≫ f := by
                intro C _ a b' c d f g e1 e2 h
                rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
              have hNatInnerInv :
                  ({ fst := φ2, snd := φz, w := hS_sub b _ _ } :
                    ({ fst := g₂, snd := z, iso := iso2 } :
                      (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                    { fst := g₂', snd := z', iso := iso2' }) ≫ eI2.inv =
                    eI1.inv ≫ ((actionX.assoc.app ⟨b⟩).toFunctor.map ψt).snd :=
                hInvSq eI1 eI2 hNatInner
              have hSmulInner : (actionX.smul.app ⟨b⟩).toFunctor.map
                  ({ fst := φ2, snd := φz, w := hS_sub b _ _ } :
                    ({ fst := g₂, snd := z, iso := iso2 } :
                      (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                    { fst := g₂', snd := z', iso := iso2' }) ≫
                  (actionX.smul.app ⟨b⟩).toFunctor.map eI2.inv =
                  (actionX.smul.app ⟨b⟩).toFunctor.map eI1.inv ≫
                  (actionX.smul.app ⟨b⟩).toFunctor.map ((actionX.assoc.app ⟨b⟩).toFunctor.map ψt).snd :=
                ((actionX.smul.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
                  ((congrArg ((actionX.smul.app ⟨b⟩).toFunctor.map) hNatInnerInv).trans
                    ((actionX.smul.app ⟨b⟩).toFunctor.map_comp _ _))
              have hActW' := hmap_eq actionX.actWhisker_snd.symm ((actionX.assoc.app ⟨b⟩).toFunctor.map ψt)
              calc (actionX.smul.app ⟨b⟩).toFunctor.map _ ≫
                    ((actionX.smul.app ⟨b⟩).toFunctor.map eI2.inv ≫
                      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj ((actionX.assoc.app ⟨b⟩).toFunctor.obj t'))
                        actionX.actWhisker_snd).symm).hom)
                  = ((actionX.smul.app ⟨b⟩).toFunctor.map _ ≫ (actionX.smul.app ⟨b⟩).toFunctor.map eI2.inv) ≫ _ :=
                      (Category.assoc _ _ _).symm
                _ = ((actionX.smul.app ⟨b⟩).toFunctor.map eI1.inv ≫
                      (actionX.smul.app ⟨b⟩).toFunctor.map ((actionX.assoc.app ⟨b⟩).toFunctor.map ψt).snd) ≫ _ :=
                      congrArg (· ≫ _) hSmulInner
                _ = (actionX.smul.app ⟨b⟩).toFunctor.map eI1.inv ≫
                      ((actionX.smul.app ⟨b⟩).toFunctor.map ((actionX.assoc.app ⟨b⟩).toFunctor.map ψt).snd ≫ _) :=
                      Category.assoc _ _ _
                _ = (actionX.smul.app ⟨b⟩).toFunctor.map eI1.inv ≫ (_ ≫ _) :=
                      congrArg ((actionX.smul.app ⟨b⟩).toFunctor.map eI1.inv ≫ ·) hActW'
                _ = _ := (Category.assoc _ _ _).symm
          -- Naturality of eMul
          have hNatMul :
              (actionX.mulWhisker.app ⟨b⟩).toFunctor.map ψt ≫
                (Limits.CategoricalPullback.mkIso
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.mulWhisker_fst).trans
                    (hmul'.trans (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z') actionX.unitMap_fst).symm)))
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.mulWhisker_snd).trans
                    (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z') actionX.unitMap_snd).symm))
                  (hS_sub b _ _)).hom =
                (Limits.CategoricalPullback.mkIso
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.mulWhisker_fst).trans
                    (hmul.trans (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) actionX.unitMap_fst).symm)))
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.mulWhisker_snd).trans
                    (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) actionX.unitMap_snd).symm))
                  (hS_sub b _ _)).hom ≫
                  (actionX.unitMap.app ⟨b⟩).toFunctor.map φz := by
            apply Limits.CategoricalPullback.hom_ext
            · exact hG_sub b _ _
            · have h1 := hmap_eq actionX.mulWhisker_snd ψt
              have h2 := hmap_eq actionX.unitMap_snd.symm φz
              change ((actionX.mulWhisker.app ⟨b⟩).toFunctor.map ψt).snd ≫
                  (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.mulWhisker_snd).trans
                    (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z') actionX.unitMap_snd).symm)).hom =
                (eqToIso ((congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.mulWhisker_snd).trans
                  (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) actionX.unitMap_snd).symm)).hom ≫
                  ((actionX.unitMap.app ⟨b⟩).toFunctor.map φz).snd
              have heq : ∀ {a₁ a₂ a₃ : X.toSchPseudofunctor.obj ⟨b⟩} (p : a₁ = a₂) (q : a₂ = a₃),
                  (eqToIso (p.trans q)).hom = (eqToIso p).hom ≫ (eqToIso q).hom := by
                intro a₁ a₂ a₃ p q; subst p; subst q; simp
              have hL := heq (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t') actionX.mulWhisker_snd)
                (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z') actionX.unitMap_snd).symm
              have hR := heq (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj t) actionX.mulWhisker_snd)
                (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj z) actionX.unitMap_snd).symm
              refine Eq.trans (congrArg (((actionX.mulWhisker.app ⟨b⟩).toFunctor.map ψt).snd ≫ ·) hL)
                (Eq.trans ?_ (congrArg (· ≫ ((actionX.unitMap.app ⟨b⟩).toFunctor.map φz).snd) hR.symm))
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ _) h1).trans ?_
              refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) h2).trans ?_
              exact (Category.assoc _ _ _).symm
          have hNatMulSmul := hmap_eq actionX.mul_smul.symm ψt
          have hNatOneSmul := hmap_eq actionX.one_smul φz
          have hSOuter := ((actionX.smul.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
            ((congrArg ((actionX.smul.app ⟨b⟩).toFunctor.map) hNatOuter).trans
              ((actionX.smul.app ⟨b⟩).toFunctor.map_comp _ _))
          have hSMul := ((actionX.smul.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
            ((congrArg ((actionX.smul.app ⟨b⟩).toFunctor.map) hNatMul).trans
              ((actionX.smul.app ⟨b⟩).toFunctor.map_comp _ _))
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
          (toBaseX.app ⟨b⟩).toFunctor ((groupToBase (G := G)).app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := (actionX.smul.app ⟨b⟩).toFunctor
             snd := ((actFst (G := G) toBaseX).app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩) }))
        let pairInv : Limits.CategoricalPullback (toBaseX.app ⟨b⟩).toFunctor
            ((groupToBase (G := G)).app ⟨b⟩).toFunctor ⥤
            ((groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
          { obj := fun q =>
              { fst := invF.obj q.snd
                snd := q.fst
                iso := eqToIso (hInv_base q.snd) ≪≫ q.iso.symm }
            map := fun φ =>
              { fst := invF.map φ.snd
                snd := φ.fst
                w := hS_sub b _ _ }
            map_id := fun q => Limits.CategoricalPullback.hom_ext (invF.map_id q.snd) rfl
            map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext (invF.map_comp φ.snd ψ.snd) rfl }
        let Ψ : Limits.CategoricalPullback (toBaseX.app ⟨b⟩).toFunctor
            ((groupToBase (G := G)).app ⟨b⟩).toFunctor ⥤
            ((groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
          { obj := fun q =>
              { fst := q.snd
                snd := (actionX.smul.app ⟨b⟩).toFunctor.obj (pairInv.obj q)
                iso := q.iso.symm ≪≫ (eqToIso (hSmul_over (pairInv.obj q))).symm }
            map := fun φ =>
              { fst := φ.snd
                snd := (actionX.smul.app ⟨b⟩).toFunctor.map (pairInv.map φ)
                w := hS_sub b _ _ }
            map_id := fun q => Limits.CategoricalPullback.hom_ext rfl
              (by change (actionX.smul.app ⟨b⟩).toFunctor.map (pairInv.map (𝟙 q)) = _; rw [pairInv.map_id, CategoryTheory.Functor.map_id]; rfl)
            map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext rfl
              (by change (actionX.smul.app ⟨b⟩).toFunctor.map (pairInv.map (φ ≫ ψ)) = _; rw [pairInv.map_comp, CategoryTheory.Functor.map_comp]; rfl) }
        -- Unit η : 𝟭 ≅ Φ ⋙ Ψ (using g⁻¹ · (g · x) ≅ x)
        have hMulL : ∀ (p : (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩),
            (actionX.mulStack.app ⟨b⟩).toFunctor.obj
              ({ fst := invF.obj p.fst
                 snd := p.fst
                 iso := (eqToIso (hInv_base p.fst) ≪≫ p.iso) ≪≫ p.iso.symm } :
                (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩) =
              ((schemeStackMap ((Over.forget S).map (η[G]))).app ⟨b⟩).toFunctor.obj
                ((toBaseX.app ⟨b⟩).toFunctor.obj p.snd) := fun p => by
          exact (hMul_inv p.fst (invF.obj p.fst) p.fst _
            (CartesianMonoidalCategory.lift (ι[G]) (𝟙 G))
            (Or.inr (by simp))
            (by rw [CartesianMonoidalCategory.lift_fst])
            (by
              rw [CartesianMonoidalCategory.lift_snd]
              show p.fst = ULift.up (Discrete.mk (p.fst.down.as ≫ (Over.forget S).map (𝟙 G)))
              rcases p.fst with ⟨⟨gf⟩⟩
              exact congrArg (fun k => ULift.up (Discrete.mk k)) (by dsimp; exact (Category.comp_id _).symm))
            (GrpObj.left_inv G)).trans (congrArg _ (hS_obj_eq b p.iso))
        let ePairη (p : (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :
            pairInv.obj (Φ.obj p) ≅
              ({ fst := invF.obj p.fst
                 snd := (actionX.smul.app ⟨b⟩).toFunctor.obj { fst := p.fst, snd := p.snd, iso := p.iso }
                 iso := (eqToIso (hInv_base p.fst) ≪≫ p.iso) ≪≫ (eqToIso (hSmul_over p)).symm } :
                (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
          Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (hS_sub b _ _)
        have hη : 𝟭 _ ≅ Φ ⋙ Ψ := NatIso.ofComponents
          (fun p =>
            let eSnd : ((Φ ⋙ Ψ).obj p).snd ≅ p.snd :=
              (actionX.smul.app ⟨b⟩).toFunctor.mapIso (ePairη p) ≪≫
                cancelIso (invF.obj p.fst) p.fst p.snd
                  (eqToIso (hInv_base p.fst) ≪≫ p.iso) p.iso (hMulL p)
            Limits.CategoricalPullback.mkIso (Iso.refl p.fst) eSnd.symm (hS_sub b _ _))
          (fun {p₁ p₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact hG_sub b _ _
            · have hnat := hCancel_nat
                (eqToIso (hInv_base p₁.fst) ≪≫ p₁.iso) p₁.iso
                (eqToIso (hInv_base p₂.fst) ≪≫ p₂.iso) p₂.iso
                (hMulL p₁) (hMulL p₂) (invF.map φ.fst) φ.fst φ.snd
              have hPairNat : pairInv.map (Φ.map φ) ≫ (ePairη p₂).hom =
                  (ePairη p₁).hom ≫
                    ({ fst := invF.map φ.fst
                       snd := (actionX.smul.app ⟨b⟩).toFunctor.map φ
                       w := hS_sub b _ _ } :
                      ({ fst := invF.obj p₁.fst
                         snd := (actionX.smul.app ⟨b⟩).toFunctor.obj p₁
                         iso := (eqToIso (hInv_base p₁.fst) ≪≫ p₁.iso) ≪≫ (eqToIso (hSmul_over p₁)).symm } :
                        (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⟶
                      { fst := invF.obj p₂.fst
                        snd := (actionX.smul.app ⟨b⟩).toFunctor.obj p₂
                        iso := (eqToIso (hInv_base p₂.fst) ≪≫ p₂.iso) ≪≫ (eqToIso (hSmul_over p₂)).symm }) := by
                apply Limits.CategoricalPullback.hom_ext
                · exact hG_sub b _ _
                · exact (Category.comp_id _).trans (Category.id_comp _).symm
              have hSPair := ((actionX.smul.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
                ((congrArg ((actionX.smul.app ⟨b⟩).toFunctor.map) hPairNat).trans
                  ((actionX.smul.app ⟨b⟩).toFunctor.map_comp _ _))
              let iso1 := (actionX.smul.app ⟨b⟩).toFunctor.mapIso (ePairη p₁) ≪≫
                cancelIso (invF.obj p₁.fst) p₁.fst p₁.snd
                  (eqToIso (hInv_base p₁.fst) ≪≫ p₁.iso) p₁.iso (hMulL p₁)
              let iso2 := (actionX.smul.app ⟨b⟩).toFunctor.mapIso (ePairη p₂) ≪≫
                cancelIso (invF.obj p₂.fst) p₂.fst p₂.snd
                  (eqToIso (hInv_base p₂.fst) ≪≫ p₂.iso) p₂.iso (hMulL p₂)
              have hTotal : (actionX.smul.app ⟨b⟩).toFunctor.map (pairInv.map (Φ.map φ)) ≫ iso2.hom =
                  iso1.hom ≫ φ.snd := by
                have h2sq : ∀ {C : Type _} [Category C]
                    {x₀ x₁ x₂ y₀ y₁ y₂ : C}
                    {f₀ : x₀ ⟶ y₀} {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂}
                    {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {b₁ : y₀ ⟶ y₁} {b₂ : y₁ ⟶ y₂},
                    f₀ ≫ b₁ = a₁ ≫ f₁ → f₁ ≫ b₂ = a₂ ≫ f₂ →
                    f₀ ≫ (b₁ ≫ b₂) = (a₁ ≫ a₂) ≫ f₂ := by
                  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
                  rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
                exact h2sq hSPair hnat
              change φ.snd ≫ iso2.inv = iso1.inv ≫ (actionX.smul.app ⟨b⟩).toFunctor.map (pairInv.map (Φ.map φ))
              rw [Iso.comp_inv_eq, Category.assoc, hTotal, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
        -- Counit ε : Ψ ⋙ Φ ≅ 𝟭 (using g · (g⁻¹ · y) ≅ y)
        have hMulR : ∀ (q : Limits.CategoricalPullback (toBaseX.app ⟨b⟩).toFunctor
            ((groupToBase (G := G)).app ⟨b⟩).toFunctor),
            (actionX.mulStack.app ⟨b⟩).toFunctor.obj
              ({ fst := q.snd
                 snd := invF.obj q.snd
                 iso := q.iso.symm ≪≫ (eqToIso (hInv_base q.snd) ≪≫ q.iso.symm).symm } :
                (gSq (G := G)).toSchPseudofunctor.obj ⟨b⟩) =
              ((schemeStackMap ((Over.forget S).map (η[G]))).app ⟨b⟩).toFunctor.obj
                ((toBaseX.app ⟨b⟩).toFunctor.obj q.fst) := fun q => by
          exact (hMul_inv q.snd q.snd (invF.obj q.snd) _
            (CartesianMonoidalCategory.lift (𝟙 G) (ι[G]))
            (Or.inl (by simp))
            (by
              rw [CartesianMonoidalCategory.lift_fst]
              show q.snd = ULift.up (Discrete.mk (q.snd.down.as ≫ (Over.forget S).map (𝟙 G)))
              rcases q.snd with ⟨⟨gs⟩⟩
              exact congrArg (fun k => ULift.up (Discrete.mk k)) (by dsimp; exact (Category.comp_id _).symm))
            (by rw [CartesianMonoidalCategory.lift_snd])
            (GrpObj.right_inv G)).trans (congrArg _ (hS_obj_eq b q.iso).symm)
        have hε : Ψ ⋙ Φ ≅ 𝟭 _ := NatIso.ofComponents
          (fun q =>
            let eFst : ((Ψ ⋙ Φ).obj q).fst ≅ q.fst :=
              cancelIso q.snd (invF.obj q.snd) q.fst
                q.iso.symm (eqToIso (hInv_base q.snd) ≪≫ q.iso.symm) (hMulR q)
            Limits.CategoricalPullback.mkIso eFst (Iso.refl q.snd) (hS_sub b _ _))
          (fun {q₁ q₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact hCancel_nat
                q₁.iso.symm (eqToIso (hInv_base q₁.snd) ≪≫ q₁.iso.symm)
                q₂.iso.symm (eqToIso (hInv_base q₂.snd) ≪≫ q₂.iso.symm)
                (hMulR q₁) (hMulR q₂) φ.snd (invF.map φ.snd) φ.fst
            · exact hG_sub b _ _)
        exact (CategoryTheory.Equivalence.mk Φ Ψ hη hε).isEquivalence_functor }
  exact ⟨sq, rfl, HEq.rfl, HEq.rfl⟩

/-- The action `G ×_S X ⟶ X` is flat when `G ⟶ S` is. -/
@[blueprint "group_action_map_flat"]
theorem isFlat_groupSchemeAction [Flat G.hom]
    (actionX : DmStackGroupAction (G := G) X toBaseX) :
    IsFlatMorphismDMStacks actionX.smul := by
  have hG : IsRepresentableWith (HoldsViaSome @Flat) (groupToBase (G := G)) :=
    schemeStackMap_representableFlat G.hom
  have hAct : IsRepresentableWith (HoldsViaSome @Flat) actionX.smul :=
    HodgeAtoms.Stack.isRepresentableWith_fst_of_isTwoCartesian
      (isTwoCartesian_groupSchemeAction actionX) hG
  intro T t U p hpE _hpS
  apply flat_of_isRepresentableWith_flat
  have hsndRep := twoFibreProductSnd_isRepresentableWith
    (X := (groupSchemeActionProduct G ⟨X, toBaseX⟩).X) (S := X) (H := schemeStack T)
    actionX.smul t hAct
  refine compositionRepresentable_of_comp ?_ p _ hpE hsndRep
  intro A B C k l hk hl
  have : Etale k := hk
  have : Flat l := hl
  exact MorphismProperty.comp_mem (W := @Flat) k l inferInstance inferInstance

/-- The projection `G ×_S X ⟶ X` is the base change of `G ⟶ S` along `X ⟶ S`. -/
@[blueprint "group_action_projection_cartesian"]
theorem isTwoCartesian_groupSchemeActionProjection :
    IsTwoCartesian (pr ⟨X, toBaseX⟩) (actFst (G := G) toBaseX) toBaseX
      (groupToBase (G := G)) := by
  let sq : TwoCartesianSquare toBaseX (groupToBase (G := G)) :=
    { isGroupoidValued_source := X.isGroupoid
      isGroupoidValued_target := (schemeStack S).isGroupoid
      isGroupoidValued_base := (schemeStack G.left).isGroupoid
      apex := (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor
      fst := pr ⟨X, toBaseX⟩
      snd := actFst (G := G) toBaseX
      comm := (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (groupToBase (G := G)) toBaseX).symm
      isEquivalence := fun b => by
        let F := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (toBaseX.app ⟨b⟩).toFunctor ((groupToBase (G := G)).app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := ((pr ⟨X, toBaseX⟩).app ⟨b⟩).toFunctor
             snd := ((actFst (G := G) toBaseX).app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
               (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
                 (groupToBase (G := G)) toBaseX).symm ⟨b⟩) }))
        let Ginv : Limits.CategoricalPullback (toBaseX.app ⟨b⟩).toFunctor
            ((groupToBase (G := G)).app ⟨b⟩).toFunctor ⥤
            ((groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
          { obj := fun p => ⟨p.snd, p.fst, p.iso.symm⟩
            map := fun φ => ⟨φ.snd, φ.fst, by
              have h := φ.w
              exact (by
                rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc,
                  Iso.inv_hom_id, Category.id_comp] :
                ((groupToBase (G := G)).app ⟨b⟩).toFunctor.map φ.snd ≫ _ =
                  _ ≫ (toBaseX.app ⟨b⟩).toFunctor.map φ.fst)⟩
            map_id := fun p => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext rfl rfl }
        refine (CategoryTheory.Equivalence.mk F Ginv
          (NatIso.ofComponents (fun p => Limits.CategoricalPullback.mkIso (Iso.refl p.fst) (Iso.refl p.snd) (by
            have hiso : ((F ⋙ Ginv).obj p).iso.hom = p.iso.hom := by
              change ((Pseudofunctor.StrongTrans.isoApp
                (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
                  (groupToBase (G := G)) toBaseX).symm ⟨b⟩).inv.toNatTrans.app p) = p.iso.hom
              rw [Pseudofunctor.StrongTrans.isoApp_inv]
              rfl
            change ((groupToBase (G := G)).app ⟨b⟩).toFunctor.map (𝟙 p.fst) ≫ ((F ⋙ Ginv).obj p).iso.hom =
              p.iso.hom ≫ (toBaseX.app ⟨b⟩).toFunctor.map (𝟙 p.snd)
            rw [hiso]
            exact (by simp :
              ((schemeOverStack G).toBase.app ⟨b⟩).toFunctor.map (𝟙 p.fst) ≫ p.iso.hom =
                p.iso.hom ≫ (toBaseX.app ⟨b⟩).toFunctor.map (𝟙 p.snd)))) (fun φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact (Category.comp_id φ.fst).trans (Category.id_comp φ.fst).symm
            · exact (Category.comp_id φ.snd).trans (Category.id_comp φ.snd).symm))
          (NatIso.ofComponents (fun p => Limits.CategoricalPullback.mkIso (Iso.refl p.fst) (Iso.refl p.snd) (by
            have hiso : ((Ginv ⋙ F).obj p).iso.hom = p.iso.hom := by
              change ((Pseudofunctor.StrongTrans.isoApp
                (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
                  (groupToBase (G := G)) toBaseX).symm ⟨b⟩).hom.toNatTrans.app (Ginv.obj p)) = p.iso.hom
              rw [Pseudofunctor.StrongTrans.isoApp_hom]
              rfl
            change (toBaseX.app ⟨b⟩).toFunctor.map (𝟙 p.fst) ≫ p.iso.hom =
              ((Ginv ⋙ F).obj p).iso.hom ≫ ((groupToBase (G := G)).app ⟨b⟩).toFunctor.map (𝟙 p.snd)
            rw [hiso]
            exact (by simp : (toBaseX.app ⟨b⟩).toFunctor.map (𝟙 p.fst) ≫ p.iso.hom =
              p.iso.hom ≫ ((groupToBase (G := G)).app ⟨b⟩).toFunctor.map (𝟙 p.snd)))) (fun φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact (Category.comp_id φ.fst).trans (Category.id_comp φ.fst).symm
            · exact (Category.comp_id φ.snd).trans (Category.id_comp φ.snd).symm))).isEquivalence_functor }
  exact ⟨sq, rfl, HEq.rfl, HEq.rfl⟩



/-- The isomorphism `pr^* Ω_{X/S} ≅ act^* Ω_{X/S}` on `G ×_S X`: both sides are `Ω_{G×X/G}` by
base change of differentials. -/
@[blueprint "equivariant_relative_differentials_iso"]
def equivariantDifferentialsIso
    (hX : IsDeligneMumford X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (actionX : DmStackGroupAction (G := G) X toBaseX) :
    (dmModulePullback (pr ⟨X, toBaseX⟩) hX hProdX).obj (dmBaseDifferentials hX toBaseX) ≅
      (dmModulePullback actionX.smul hX hProdX).obj (dmBaseDifferentials hX toBaseX) :=
  (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (groupToBase (G := G)) (pr ⟨X, toBaseX⟩)
      isTwoCartesian_groupSchemeActionProjection).exists.choose ≪≫
    (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (groupToBase (G := G)) actionX.smul
      (isTwoCartesian_groupSchemeAction actionX)).exists.choose.symm

/-- The isomorphism `pr^* i^* Ω_{X/S} ≅ act^* i^* Ω_{X/S}` on `G ×_S F`: the pullback along
`id_G × i` of `pr^* Ω_{X/S} ≅ act^* Ω_{X/S}`, written on `F` by equivariance of `i`. -/
@[blueprint "equivariant_pulled_back_differentials_iso"]
def equivariantDifferentialsLin
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hProdF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (e : EquivariantDmStackMorphism F X toBaseF toBaseX i actionF actionX) :
    (dmModulePullback (pr ⟨F, toBaseF⟩) hF hProdF).obj
        ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX)) ≅
      (dmModulePullback actionF.smul hF hProdF).obj
        ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX)) :=
  ((dmModulePullbackSquare hProdF hProdX hF hX e.onProduct (pr ⟨X, toBaseX⟩)
      (pr ⟨F, toBaseF⟩) i e.onProduct_snd).app (dmBaseDifferentials hX toBaseX)).symm ≪≫
    (dmModulePullback e.onProduct hProdX hProdF).mapIso
      (equivariantDifferentialsIso hX hProdX actionX) ≪≫
    (dmModulePullbackSquare hProdF hProdX hF hX e.onProduct actionX.smul
      actionF.smul i e.smul_hom.symm).app (dmBaseDifferentials hX toBaseX)


/-- `pr_X ≫ toBaseX` and `actFst ≫ groupToBase` agree on every test scheme, hence as strong
transformations into `schemeStack S` they are equal. -/
lemma equivariantDifferentials_projToBase_eq :
    (pr ⟨X, toBaseX⟩) ≫ₛ toBaseX =
      (actFst (G := G) toBaseX) ≫ₛ groupToBase (G := G) := by
  apply strongTrans_eq_of_pt (P := yoneda.obj S)
  intro V x
  let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (groupToBase (G := G)) toBaseX).symm ⟨op V⟩)
  exact congrArg (pt (yoneda.obj S)) (eq_of_hom_schemeFibre (e.hom.app x))

/-- `act_X ≫ toBaseX` and `actFst ≫ groupToBase` are equal as strong transformations into
`schemeStack S`. -/
lemma equivariantDifferentials_smulToBase_eq
    (actionX : DmStackGroupAction (G := G) X toBaseX) :
    actionX.smul ≫ₛ toBaseX = (actFst (G := G) toBaseX) ≫ₛ groupToBase (G := G) := by
  rw [actionX.smul_over]
  apply strongTrans_eq_of_pt (P := yoneda.obj S)
  intro V x
  let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (groupToBase (G := G)) toBaseX).symm ⟨op V⟩)
  exact congrArg (pt (yoneda.obj S)) (eq_of_hom_schemeFibre (e.hom.app x))

/-- General unit condition: given two isomorphisms from `pr^* Ω` and `act^* Ω` to a common
module on `G ×_S X` that satisfy the section equations of the projection and action squares, their
ratio satisfies the unit condition pulled back along the unit section. -/
lemma equivariantDifferentials_unit_of
    (hX : IsDeligneMumford X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (actionX : DmStackGroupAction (G := G) X toBaseX)
    (ePr : (dmModulePullback (pr ⟨X, toBaseX⟩) hX hProdX).obj (dmBaseDifferentials hX toBaseX) ≅
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (actFst (G := G) toBaseX)
        (schemeStack_isDeligneMumford G.left) hProdX).structureMap).1)
    (eAct : (dmModulePullback actionX.smul hX hProdX).obj (dmBaseDifferentials hX toBaseX) ≅
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (actFst (G := G) toBaseX)
        (schemeStack_isDeligneMumford G.left) hProdX).structureMap).1)
    (hPr : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (pr ⟨X, toBaseX⟩) ePr.hom)
    (hAct : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      actionX.smul eAct.hom) :
    HEq (dmModulePullbackHom actionX.unitMap hX hProdX hX (ePr ≪≫ eAct.symm).hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj
        (dmBaseDifferentials hX toBaseX))) := by
  have hS : IsDeligneMumford (schemeStack S) := schemeStack_isDeligneMumford S
  have hG : IsDeligneMumford (schemeStack G.left) := schemeStack_isDeligneMumford G.left
  have hp : (pr ⟨X, toBaseX⟩) ≫ₛ toBaseX = (actFst (G := G) toBaseX) ≫ₛ groupToBase (G := G) :=
    equivariantDifferentials_projToBase_eq
  have ha : actionX.smul ≫ₛ toBaseX = (actFst (G := G) toBaseX) ≫ₛ groupToBase (G := G) :=
    equivariantDifferentials_smulToBase_eq actionX
  have hθ : (ePr ≪≫ eAct.symm).hom ≫ eAct.hom = ePr.hom := by
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  have cartId : IsTwoCartesian (A := X) (B := X) (C := schemeStack S) (D := schemeStack S)
      (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) toBaseX toBaseX
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) :=
    (isTwoCartesianWithCell_identity toBaseX).exists_square.elim fun sq h => ⟨sq, h.1, h.2.1, h.2.2.1⟩
  have hi : DmRelativeDifferentialOnSections hS hX hS hX toBaseX toBaseX
      (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
      (dmRelativeDifferentialBaseChange hS hX hS hX toBaseX toBaseX
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) cartId).exists.choose.hom :=
    (dmRelativeDifferentialBaseChange hS hX hS hX toBaseX toBaseX
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) cartId).exists.choose_spec
  exact relativeDifferentialComparison_unit (X := schemeStack S) (C := X) (D := schemeStack G.left)
    (E := (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    hS hX hG hProdX hp ha
    (dp := ePr.hom) (da := eAct.hom) hPr hAct
    (w := actionX.unitMap)
    (w₀ := schemeStackMap ((Over.forget S).map (η[G])))
    (by exact actionX.unitMap_fst)
    actionX.unitMap_snd actionX.one_smul hi _ hθ

/-- The unit condition for the total-space comparison `equivariantDifferentialsIso`. -/
lemma equivariantDifferentials_unit
    (hX : IsDeligneMumford X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (actionX : DmStackGroupAction (G := G) X toBaseX) :
    HEq (dmModulePullbackHom actionX.unitMap hX hProdX hX
        (equivariantDifferentialsIso hX hProdX actionX).hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj
        (dmBaseDifferentials hX toBaseX))) := by
  unfold equivariantDifferentialsIso
  exact equivariantDifferentials_unit_of hX hProdX actionX
    (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (groupToBase (G := G)) (pr ⟨X, toBaseX⟩)
      isTwoCartesian_groupSchemeActionProjection).exists.choose
    (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (groupToBase (G := G)) actionX.smul
      (isTwoCartesian_groupSchemeAction actionX)).exists.choose
    (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (groupToBase (G := G)) (pr ⟨X, toBaseX⟩)
      isTwoCartesian_groupSchemeActionProjection).exists.choose_spec
    (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (groupToBase (G := G)) actionX.smul
      (isTwoCartesian_groupSchemeAction actionX)).exists.choose_spec

/-- The action face `(g, h, x) ↦ (g, h x)` of the action groupoid keeps the outer group element. -/
lemma equivariantDifferentials_actFace_fst (actionX : DmStackGroupAction (G := G) X toBaseX) :
    (actionX.assoc ≫ₛ actionX.actWhisker) ≫ₛ actFst (G := G) toBaseX =
      tripFst (G := G) toBaseX ≫ₛ gSqFst (G := G) := by
  rw [strongTrans_vcomp_assoc, actionX.actWhisker_fst, actionX.assoc_fst]

/-- The cocycle identity for a map between two pull-backs of a module transports along an equality of
modules. It lets a proof pass between two written forms of the same sheaf at one place. -/
lemma pullbackHom_cocycle_congr {T E C : StackInGroupoids.{u}} (hT : IsDeligneMumford T)
    (hE : IsDeligneMumford E) (hC : IsDeligneMumford C) {q a : StackInGroupoids.Hom E C}
    (m b r : StackInGroupoids.Hom T E) (c : b ≫ₛ q = r ≫ₛ a)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (hMN : M = N) {θ : (dmModulePullback a hC hE).obj M ⟶ (dmModulePullback q hC hE).obj M}
    {θ' : (dmModulePullback a hC hE).obj N ⟶ (dmModulePullback q hC hE).obj N} (hθ : HEq θ θ')
    (h : HEq (dmModulePullbackHom m hT hE hC θ)
      (dmModulePullbackHom b hT hE hC θ ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hC hT).obj M) c) ≫
        dmModulePullbackHom r hT hE hC θ)) :
    HEq (dmModulePullbackHom m hT hE hC θ')
      (dmModulePullbackHom b hT hE hC θ' ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hC hT).obj N) c) ≫
        dmModulePullbackHom r hT hE hC θ') := by
  subst hMN
  cases hθ
  exact h

/-- General cocycle condition. Let `q` and `a` be maps from the product to `X` over the base, and
let `m`, `b`, `r` be maps from the triple product to the product lying over faces `m₀`, `b₀`, `r₀`
of the group. Given maps `dq`, `da` from the pull-backs of the differentials to the relative
differentials of the product, with their section equations, and a comparison `i₀` for the composite
`r ≫ q`, a map `θ` with `θ ≫ dq = da` satisfies the cocycle identity along the three faces. -/
lemma equivariantDifferentials_cocycle_step
    (hX : IsDeligneMumford X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (hTripleX : IsDeligneMumford (tripDom (G := G) toBaseX))
    (hgSq : IsDeligneMumford (gSq (S := S) (G := G)))
    {q a : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBaseX⟩).X X}
    (hq : q ≫ₛ toBaseX = actFst (G := G) toBaseX ≫ₛ groupToBase (G := G))
    (ha : a ≫ₛ toBaseX = actFst (G := G) toBaseX ≫ₛ groupToBase (G := G))
    {dq : (dmModulePullback q hX hProdX).obj (dmBaseDifferentials hX toBaseX) ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (actFst (G := G) toBaseX)
        (schemeStack_isDeligneMumford G.left) hProdX).structureMap).1}
    {da : (dmModulePullback a hX hProdX).obj (dmBaseDifferentials hX toBaseX) ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (actFst (G := G) toBaseX)
        (schemeStack_isDeligneMumford G.left) hProdX).structureMap).1}
    (hdq : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX) q dq)
    (hda : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX) a da)
    {m b r : StackInGroupoids.Hom (tripDom (G := G) toBaseX) (groupSchemeActionProduct G ⟨X, toBaseX⟩).X}
    {m₀ b₀ r₀ : StackInGroupoids.Hom (gSq (S := S) (G := G)) (schemeStack G.left)}
    (hm : m ≫ₛ actFst (G := G) toBaseX = tripFst (G := G) toBaseX ≫ₛ m₀)
    (hb : b ≫ₛ actFst (G := G) toBaseX = tripFst (G := G) toBaseX ≫ₛ b₀)
    (hr : r ≫ₛ actFst (G := G) toBaseX = tripFst (G := G) toBaseX ≫ₛ r₀)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {i₀ : (dmModulePullback (r ≫ₛ q) hX hTripleX).obj (dmBaseDifferentials hX toBaseX) ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (tripFst (G := G) toBaseX)
        hgSq hTripleX).structureMap).1}
    (hi₀ : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX hgSq hTripleX
      toBaseX (tripFst (G := G) toBaseX) (r ≫ₛ q) i₀)
    [Mono i₀]
    (θ : (dmModulePullback a hX hProdX).obj (dmBaseDifferentials hX toBaseX) ⟶
      (dmModulePullback q hX hProdX).obj (dmBaseDifferentials hX toBaseX))
    (hθ : θ ≫ dq = da) :
    HEq (dmModulePullbackHom m hTripleX hProdX hX θ)
      (dmModulePullbackHom b hTripleX hProdX hX θ ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hTripleX).obj
          (dmBaseDifferentials hX toBaseX)) c₃) ≫
        dmModulePullbackHom r hTripleX hProdX hX θ) := by
  have h := relativeDifferentialComparison_cocycle (schemeStack_isDeligneMumford S) hX
    (schemeStack_isDeligneMumford G.left) hProdX hq ha hdq hda hgSq hTripleX hm hb hr c₁ c₂ c₃
    hi₀ θ hθ
  exact pullbackHom_cocycle_congr hTripleX hProdX hX m b r c₃
    (M := (sheafDifferentialPair (inducedEtaleRingedToposMorphism toBaseX
      (schemeStack_isDeligneMumford S) hX).structureMap).1)
    (N := dmBaseDifferentials hX toBaseX) rfl (θ := θ) (θ' := θ) (HEq.refl θ) h

/-- The cocycle condition for the total-space comparison `equivariantDifferentialsIso`, in the
pull-back form: pulling back its inverse along the multiplication face is the composite of its
pull-backs along the action face and the projection face. -/
lemma equivariantDifferentials_cocycle_of
    (hX : IsDeligneMumford X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (hTripleX : IsDeligneMumford (tripDom (G := G) toBaseX))
    (actionX : DmStackGroupAction (G := G) X toBaseX)
    (ePr : (dmModulePullback (pr ⟨X, toBaseX⟩) hX hProdX).obj (dmBaseDifferentials hX toBaseX) ≅
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (actFst (G := G) toBaseX)
        (schemeStack_isDeligneMumford G.left) hProdX).structureMap).1)
    (eAct : (dmModulePullback actionX.smul hX hProdX).obj (dmBaseDifferentials hX toBaseX) ≅
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (actFst (G := G) toBaseX)
        (schemeStack_isDeligneMumford G.left) hProdX).structureMap).1)
    (hPr : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (pr ⟨X, toBaseX⟩) ePr.hom)
    (hAct : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      actionX.smul eAct.hom) :
    let θ : (dmModulePullback actionX.smul hX hProdX).obj (dmBaseDifferentials hX toBaseX) ⟶
        (dmModulePullback (pr ⟨X, toBaseX⟩) hX hProdX).obj (dmBaseDifferentials hX toBaseX) :=
      (ePr ≪≫ eAct.symm).inv
    HEq (dmModulePullbackHom actionX.mulWhisker hTripleX hProdX hX θ)
      (dmModulePullbackHom (actionX.assoc ≫ₛ actionX.actWhisker) hTripleX hProdX hX θ ≫
        eqToHom (congrArg (fun k : StackInGroupoids.Hom (tripDom (G := G) toBaseX) X =>
          (dmModulePullback k hX hTripleX).obj (dmBaseDifferentials hX toBaseX))
          (equivariantLinearization_hbq S G actionX)) ≫
        dmModulePullbackHom actionX.faceDrop hTripleX hProdX hX θ) := by
  have hS : IsDeligneMumford (schemeStack S) := schemeStack_isDeligneMumford S
  have hG : IsDeligneMumford (schemeStack G.left) := schemeStack_isDeligneMumford G.left
  have hgSq : IsDeligneMumford (gSq (S := S) (G := G)) :=
    dmStackFibreProduct_isDeligneMumford (groupToBase (G := G)) (groupToBase (G := G))
      (schemeStack_isDeligneMumford G.left) (schemeStack_isDeligneMumford S)
      (schemeStack_isDeligneMumford G.left)
  have hcart : IsTwoCartesian (actionX.faceDrop ≫ₛ (pr ⟨X, toBaseX⟩))
      (tripFst (G := G) toBaseX) toBaseX (gSqToS (S := S) (G := G)) := by
    rw [actionX.faceDrop_snd]
    exact isTwoCartesian_snd_fst (gSqToS (S := S) (G := G)) toBaseX
  have hi₀ : DmRelativeDifferentialOnSections hS hX hgSq hTripleX toBaseX
      (tripFst (G := G) toBaseX) (actionX.faceDrop ≫ₛ (pr ⟨X, toBaseX⟩))
      (dmRelativeDifferentialBaseChange hS hX hgSq hTripleX toBaseX
        (tripFst (G := G) toBaseX) (gSqToS (S := S) (G := G))
        (actionX.faceDrop ≫ₛ (pr ⟨X, toBaseX⟩)) hcart).exists.choose.hom :=
    (dmRelativeDifferentialBaseChange hS hX hgSq hTripleX toBaseX
      (tripFst (G := G) toBaseX) (gSqToS (S := S) (G := G))
      (actionX.faceDrop ≫ₛ (pr ⟨X, toBaseX⟩)) hcart).exists.choose_spec
  have hθ : (ePr ≪≫ eAct.symm).inv ≫ ePr.hom = eAct.hom := by
    rw [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact equivariantDifferentials_cocycle_step hX hProdX hTripleX hgSq
    (q := pr ⟨X, toBaseX⟩) (a := actionX.smul)
    equivariantDifferentials_projToBase_eq (equivariantDifferentials_smulToBase_eq actionX)
    hPr hAct (m := actionX.mulWhisker) (b := actionX.assoc ≫ₛ actionX.actWhisker)
    (r := actionX.faceDrop)
    actionX.mulWhisker_fst (equivariantDifferentials_actFace_fst actionX) actionX.faceDrop_fst
    (actionX.mulWhisker_snd.trans actionX.faceDrop_snd.symm) actionX.mul_smul
    (equivariantLinearization_hbq S G actionX) hi₀ _ hθ

/-- The cocycle condition for the total-space comparison `equivariantDifferentialsIso`, in the
pull-back form: pulling back its inverse along the multiplication face is the composite of its
pull-backs along the action face and the projection face. -/
lemma equivariantDifferentials_cocycle
    (hX : IsDeligneMumford X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (hTripleX : IsDeligneMumford (tripDom (G := G) toBaseX))
    (actionX : DmStackGroupAction (G := G) X toBaseX) :
    let θ : (dmModulePullback actionX.smul hX hProdX).obj (dmBaseDifferentials hX toBaseX) ⟶
        (dmModulePullback (pr ⟨X, toBaseX⟩) hX hProdX).obj (dmBaseDifferentials hX toBaseX) :=
      (equivariantDifferentialsIso hX hProdX actionX).inv
    HEq (dmModulePullbackHom actionX.mulWhisker hTripleX hProdX hX θ)
      (dmModulePullbackHom (actionX.assoc ≫ₛ actionX.actWhisker) hTripleX hProdX hX θ ≫
        eqToHom (congrArg (fun k : StackInGroupoids.Hom (tripDom (G := G) toBaseX) X =>
          (dmModulePullback k hX hTripleX).obj (dmBaseDifferentials hX toBaseX))
          (equivariantLinearization_hbq S G actionX)) ≫
        dmModulePullbackHom actionX.faceDrop hTripleX hProdX hX θ) := by
  unfold equivariantDifferentialsIso
  exact equivariantDifferentials_cocycle_of hX hProdX hTripleX actionX
    (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (groupToBase (G := G)) (pr ⟨X, toBaseX⟩)
      isTwoCartesian_groupSchemeActionProjection).exists.choose
    (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (groupToBase (G := G)) actionX.smul
      (isTwoCartesian_groupSchemeAction actionX)).exists.choose
    (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (groupToBase (G := G)) (pr ⟨X, toBaseX⟩)
      isTwoCartesian_groupSchemeActionProjection).exists.choose_spec
    (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.left) hProdX toBaseX (actFst (G := G) toBaseX)
      (groupToBase (G := G)) actionX.smul
      (isTwoCartesian_groupSchemeAction actionX)).exists.choose_spec

@[blueprint "equivariant_differentials_linearization_laws"]
theorem equivariantDifferentialsLin_laws
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hProdF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (hTripleF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (_hTripleX : IsDeligneMumford (tripDom (G := G) toBaseX))
    (e : EquivariantDmStackMorphism F X toBaseF toBaseX i actionF actionX) :
    twoTermUnitLaw S G hF actionF hProdF
        (equivariantDifferentialsLin hF hX hProdF hProdX e) ∧
      twoTermCocycleLaw S G hF actionF hProdF hTripleF
        (equivariantDifferentialsLin hF hX hProdF hProdX e) := by
  have hR := dmModulePullbackSquare_conjugate_eq_lower hF hX i hProdF hProdX e.onProduct
    e.onProduct_snd e.smul_hom.symm (equivariantDifferentialsIso hX hProdX actionX)
    (equivariantDifferentialsLin hF hX hProdF hProdX e) rfl
  constructor
  · refine twoTermUnitLaw_of_pullbackHom_heq_id hF actionF hProdF _ ?_
    rw [hR.1]
    exact dmModulePullbackLower_unit hF hX hProdF hProdX e.onProduct_snd e.smul_hom.symm
      e.unitMap_onProduct (vcomp_id_eq_id_vcomp i)
      actionF.unitMap_snd actionF.one_smul actionX.unitMap_snd actionX.one_smul
      (Ω := dmBaseDifferentials hX toBaseX)
      (θ := (equivariantDifferentialsIso hX hProdX actionX).hom)
      (equivariantDifferentials_unit hX hProdX actionX)
  · obtain ⟨k, hk⟩ := e.exists_tripleMap
    refine twoTermCocycleLaw_of_pullbackHom_heq hF actionF hProdF hTripleF _ rfl rfl rfl rfl rfl
      (equivariantLinearization_hbq S G actionF) (heq_of_eq hR.2) ?_
    exact dmModulePullbackLower_cocycle hF hX hProdF hProdX e.onProduct_snd e.smul_hom.symm
      hTripleF _hTripleX k hk.1 hk.2.1 hk.2.2.1
      (actionF.mulWhisker_snd.trans actionF.faceDrop_snd.symm) actionF.mul_smul
      (equivariantLinearization_hbq S G actionF)
      (actionX.mulWhisker_snd.trans actionX.faceDrop_snd.symm) actionX.mul_smul
      (equivariantLinearization_hbq S G actionX)
      (Ω := dmBaseDifferentials hX toBaseX)
      (θ := (equivariantDifferentialsIso hX hProdX actionX).inv)
      (equivariantDifferentials_cocycle hX hProdX _hTripleX actionX)

end HodgeAtoms
