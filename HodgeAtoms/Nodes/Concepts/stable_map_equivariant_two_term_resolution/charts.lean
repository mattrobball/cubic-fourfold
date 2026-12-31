module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.tripDom
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSq
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSqFst
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSqSnd
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSqToS
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.tripFst
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.groupToBase
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.StackMorphismHasTransportNaturality
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.comp
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.cat_strongTrans_eq_of_transport
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.schemeStackPullbackPair_hasTransportNaturality
import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.def.stack_layer.split_torus_over_scheme
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open MonoidalCategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Given a smooth affine complex group of finite presentation identified with a standard torus acting on a DM stack with DM action and triple products, there are coordinate maps to the standard products over the stack and over the action product. They respect the projections, induce equivalences on modules and send the first coordinates to the chosen torus coordinate and its outer pullback. -/
theorem dmOrbitCharts {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X)
    (T : Grp (Over (Spec (.of ℂ))))
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (hp : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
    (ht : IsDeligneMumford (tripDom (G := T.X) X.toBase)) (r : ℕ)
    (φ : T ≅ splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) :
    let V := splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))
    let W := groupSchemeActionProduct T.X X
    let D₀ := Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker
    ∃ (k : StackInGroupoids.Hom W.X (groupSchemeActionProduct V.X X).X)
      (j : StackInGroupoids.Hom (tripDom (G := T.X) X.toBase) (groupSchemeActionProduct V.X W).X),
      Pseudofunctor.StrongTrans.vcomp k (groupSchemeActionProjectionPseudofunctor V.X X) =
        groupSchemeActionProjectionPseudofunctor T.X X ∧
      Pseudofunctor.StrongTrans.vcomp j (groupSchemeActionProjectionPseudofunctor V.X W) =
        a.faceDrop ∧
      (dmModulePullback k (groupSchemeActionProduct_isDeligneMumford V X hX) hp).IsEquivalence ∧
      (dmModulePullback j (groupSchemeActionProduct_isDeligneMumford V W hp) ht).IsEquivalence ∧
      Pseudofunctor.StrongTrans.vcomp k (actFst (G:=V.X) X.toBase) =
        Pseudofunctor.StrongTrans.vcomp (actFst (G:=T.X) X.toBase)
          (schemeStackMap φ.hom.hom.hom.left) ∧
      Pseudofunctor.StrongTrans.vcomp j (actFst (G:=V.X) W.toBase) =
        Pseudofunctor.StrongTrans.vcomp D₀
          (Pseudofunctor.StrongTrans.vcomp k (actFst (G:=V.X) X.toBase)) := by
  classical
  let V := splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))
  let W := groupSchemeActionProduct T.X X
  let D₀ := Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker
  change ∃ (k : StackInGroupoids.Hom W.X (groupSchemeActionProduct V.X X).X)
      (j : StackInGroupoids.Hom (tripDom (G := T.X) X.toBase) (groupSchemeActionProduct V.X W).X),
      Pseudofunctor.StrongTrans.vcomp k (groupSchemeActionProjectionPseudofunctor V.X X) =
        groupSchemeActionProjectionPseudofunctor T.X X ∧
      Pseudofunctor.StrongTrans.vcomp j (groupSchemeActionProjectionPseudofunctor V.X W) =
        a.faceDrop ∧
      (dmModulePullback k (groupSchemeActionProduct_isDeligneMumford V X hX) hp).IsEquivalence ∧
      (dmModulePullback j (groupSchemeActionProduct_isDeligneMumford V W hp) ht).IsEquivalence ∧
      Pseudofunctor.StrongTrans.vcomp k (actFst (G:=V.X) X.toBase) =
        Pseudofunctor.StrongTrans.vcomp (actFst (G:=T.X) X.toBase)
          (schemeStackMap φ.hom.hom.hom.left) ∧
      Pseudofunctor.StrongTrans.vcomp j (actFst (G:=V.X) W.toBase) =
        Pseudofunctor.StrongTrans.vcomp D₀
          (Pseudofunctor.StrongTrans.vcomp k (actFst (G:=V.X) X.toBase))
  let ρ : T.X ⟶ V.X := φ.hom.hom.hom
  let σ : V.X ⟶ T.X := φ.inv.hom.hom
  let k : StackInGroupoids.Hom W.X (groupSchemeActionProduct V.X X).X :=
    groupSchemeActionProductChangeGroup ρ X
  let j : StackInGroupoids.Hom (tripDom (G := T.X) X.toBase)
      (groupSchemeActionProduct V.X W).X :=
    Pseudofunctor.StrongTrans.vcomp a.assoc (groupSchemeActionProductChangeGroup ρ W)
  have hρσ_left : ρ.left ≫ σ.left = 𝟙 T.X.left := by
    have h' : ρ ≫ σ = 𝟙 T.X := by
      have h0 := congrArg (fun f : T ⟶ T => f.hom.hom) φ.hom_inv_id
      rw [CategoryTheory.Grp.comp_hom_hom] at h0
      rw [CategoryTheory.Grp.id_hom_hom T] at h0
      exact h0
    have h'' := congrArg (fun f : T.X ⟶ T.X => f.left) h'
    simpa using h''
  have hσρ_left : σ.left ≫ ρ.left = 𝟙 V.X.left := by
    have h' : σ ≫ ρ = 𝟙 V.X := by
      have h0 := congrArg (fun f : V ⟶ V => f.hom.hom) φ.inv_hom_id
      rw [CategoryTheory.Grp.comp_hom_hom] at h0
      rw [CategoryTheory.Grp.id_hom_hom V] at h0
      exact h0
    have h'' := congrArg (fun f : V.X ⟶ V.X => f.left) h'
    simpa using h''
  have strongTrans_id_vcomp : ∀ {A B : StackInGroupoids.{0}}
      (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.id A.toSchPseudofunctor) f = f := by
    intro A B f
    apply cat_strongTrans_ext
    · intro V
      simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
        Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
        Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
        Pseudofunctor.StrongTrans.id]
      rfl
    · intro V W v x
      refine heq_of_eq ?_
      have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app
        (Pseudofunctor.StrongTrans.id A.toSchPseudofunctor) f v x
      have hc' : ((Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.id A.toSchPseudofunctor) f).naturality v).hom.toNatTrans.app x =
          (f.app W).toFunctor.map
              (((Pseudofunctor.StrongTrans.id A.toSchPseudofunctor).naturality v).hom.toNatTrans.app x) ≫
            (f.naturality v).hom.toNatTrans.app
              (((Pseudofunctor.StrongTrans.id A.toSchPseudofunctor).app V).toFunctor.obj x) := hc
      have hidnat : ((Pseudofunctor.StrongTrans.id A.toSchPseudofunctor).naturality v).hom.toNatTrans.app x =
          𝟙 ((A.toSchPseudofunctor.map v).toFunctor.obj x) := by
        simp only [Pseudofunctor.StrongTrans.id]
        exact Pseudofunctor.StrongTrans.id_naturality_hom_app
          (F := A.toSchPseudofunctor) v x
      have hobj : (((Pseudofunctor.StrongTrans.id A.toSchPseudofunctor).app V).toFunctor.obj x) = x := by
        simp only [Pseudofunctor.StrongTrans.id]
        exact CategoryTheory.Cat.Hom.id_obj x
      have hmap : (f.app W).toFunctor.map (𝟙 ((A.toSchPseudofunctor.map v).toFunctor.obj x)) =
          𝟙 ((f.app W).toFunctor.obj ((A.toSchPseudofunctor.map v).toFunctor.obj x)) :=
        CategoryTheory.Functor.map_id _ _
      rw [hc', hidnat, hmap]
      exact Category.id_comp _
  have strongTrans_vcomp_id : ∀ {A B : StackInGroupoids.{0}}
      (f : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.vcomp f
        (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor) = f := by
    intro A B f
    apply cat_strongTrans_ext
    · intro V
      simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
        Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
        Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
        Pseudofunctor.StrongTrans.id]
      rfl
    · intro V W v x
      refine heq_of_eq ?_
      have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app
        f (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor) v x
      have hc' : ((Pseudofunctor.StrongTrans.vcomp f
          (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor)).naturality v).hom.toNatTrans.app x =
          ((Pseudofunctor.StrongTrans.id B.toSchPseudofunctor).app W).toFunctor.map
              ((f.naturality v).hom.toNatTrans.app x) ≫
            ((Pseudofunctor.StrongTrans.id B.toSchPseudofunctor).naturality v).hom.toNatTrans.app
              ((f.app V).toFunctor.obj x) := hc
      have hidnat : ((Pseudofunctor.StrongTrans.id B.toSchPseudofunctor).naturality v).hom.toNatTrans.app
              ((f.app V).toFunctor.obj x) =
          𝟙 ((B.toSchPseudofunctor.map v).toFunctor.obj ((f.app V).toFunctor.obj x)) := by
        simp only [Pseudofunctor.StrongTrans.id]
        exact Pseudofunctor.StrongTrans.id_naturality_hom_app
          (F := B.toSchPseudofunctor) v ((f.app V).toFunctor.obj x)
      have hidapp : ((Pseudofunctor.StrongTrans.id B.toSchPseudofunctor).app W).toFunctor.map
            ((f.naturality v).hom.toNatTrans.app x) = (f.naturality v).hom.toNatTrans.app x := by
        simp only [Pseudofunctor.StrongTrans.id]
        exact CategoryTheory.Cat.Hom.id_map _
      rw [hc', hidnat, hidapp]
      exact Category.comp_id _
  have cg_inverse : ∀ (Y : StackOver (Spec (CommRingCat.of ℂ))),
      Pseudofunctor.StrongTrans.vcomp
        (groupSchemeActionProductChangeGroup ρ Y)
        (groupSchemeActionProductChangeGroup σ Y) =
        Pseudofunctor.StrongTrans.id
          (groupSchemeActionProduct T.X Y).X.toSchPseudofunctor ∧
      Pseudofunctor.StrongTrans.vcomp
        (groupSchemeActionProductChangeGroup σ Y)
        (groupSchemeActionProductChangeGroup ρ Y) =
        Pseudofunctor.StrongTrans.id
          (groupSchemeActionProduct V.X Y).X.toSchPseudofunctor := by
    intro Y
    constructor
    · apply equivariantLinearization_hbq_action_product_hom_ext
        (G := T.X) (X := Y.X) (toBase := Y.toBase)
      · have h : Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp
              (groupSchemeActionProductChangeGroup ρ Y)
              (groupSchemeActionProductChangeGroup σ Y))
            (actFst (G := T.X) Y.toBase) =
            actFst (G := T.X) Y.toBase := by
          rw [HodgeAtoms.Stack.strongTrans_vcomp_assoc,
            groupSchemeActionProductChangeGroup_fst]
          rw [← HodgeAtoms.Stack.strongTrans_vcomp_assoc,
            groupSchemeActionProductChangeGroup_fst,
            HodgeAtoms.Stack.strongTrans_vcomp_assoc,
            ← HodgeAtoms.Stack.schemeStackMap_comp_eq ρ.left σ.left,
            hρσ_left, HodgeAtoms.Stack.schemeStackMap_id_eq,
            strongTrans_vcomp_id]
        exact h.trans (strongTrans_id_vcomp
          (A := (groupSchemeActionProduct T.X Y).X) (B := schemeStack T.X.left)
          (actFst (G := T.X) Y.toBase)).symm
      · have h : Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp
              (groupSchemeActionProductChangeGroup ρ Y)
              (groupSchemeActionProductChangeGroup σ Y))
            (groupSchemeActionProjectionPseudofunctor T.X Y) =
            groupSchemeActionProjectionPseudofunctor T.X Y := by
          rw [HodgeAtoms.Stack.strongTrans_vcomp_assoc,
            groupSchemeActionProductChangeGroup_snd,
            groupSchemeActionProductChangeGroup_snd]
        exact h.trans
          (strongTrans_id_vcomp (A := (groupSchemeActionProduct T.X Y).X) (B := Y.X)
            (groupSchemeActionProjectionPseudofunctor T.X Y)).symm
    · apply equivariantLinearization_hbq_action_product_hom_ext
        (G := V.X) (X := Y.X) (toBase := Y.toBase)
      · have h : Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp
              (groupSchemeActionProductChangeGroup σ Y)
              (groupSchemeActionProductChangeGroup ρ Y))
            (actFst (G := V.X) Y.toBase) =
            actFst (G := V.X) Y.toBase := by
          rw [HodgeAtoms.Stack.strongTrans_vcomp_assoc,
            groupSchemeActionProductChangeGroup_fst]
          rw [← HodgeAtoms.Stack.strongTrans_vcomp_assoc,
            groupSchemeActionProductChangeGroup_fst,
            HodgeAtoms.Stack.strongTrans_vcomp_assoc,
            ← HodgeAtoms.Stack.schemeStackMap_comp_eq σ.left ρ.left,
            hσρ_left, HodgeAtoms.Stack.schemeStackMap_id_eq,
            strongTrans_vcomp_id]
        exact h.trans (strongTrans_id_vcomp
          (A := (groupSchemeActionProduct V.X Y).X) (B := schemeStack V.X.left)
          (actFst (G := V.X) Y.toBase)).symm
      · have h : Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp
              (groupSchemeActionProductChangeGroup σ Y)
              (groupSchemeActionProductChangeGroup ρ Y))
            (groupSchemeActionProjectionPseudofunctor V.X Y) =
            groupSchemeActionProjectionPseudofunctor V.X Y := by
          rw [HodgeAtoms.Stack.strongTrans_vcomp_assoc,
            groupSchemeActionProductChangeGroup_snd,
            groupSchemeActionProductChangeGroup_snd]
        exact h.trans
          (strongTrans_id_vcomp (A := (groupSchemeActionProduct V.X Y).X) (B := Y.X)
            (groupSchemeActionProjectionPseudofunctor V.X Y)).symm
  have dmEquiv_of_inverse : ∀ {A B : StackInGroupoids.{0}}
      (f : StackInGroupoids.Hom A B) (g : StackInGroupoids.Hom B A)
      (hA : IsDeligneMumford A) (hB : IsDeligneMumford B)
      (hfg : Pseudofunctor.StrongTrans.vcomp f g =
        Pseudofunctor.StrongTrans.id A.toSchPseudofunctor)
      (hgf : Pseudofunctor.StrongTrans.vcomp g f =
        Pseudofunctor.StrongTrans.id B.toSchPseudofunctor),
      (dmModulePullback f hB hA).IsEquivalence := by
    intro A B f g hA hB hfg hgf
    let F := dmModulePullback f hB hA
    let G := dmModulePullback g hA hB
    let unitIso : 𝟭 _ ≅ F ⋙ G :=
      (dmModulePullbackId hB).symm ≪≫
        dmModulePullbackCongr hB hB hgf.symm ≪≫
        (dmModulePullbackComp g f hB hA hB).symm
    let counitIso : G ⋙ F ≅ 𝟭 _ :=
      dmModulePullbackComp f g hA hB hA ≪≫
        dmModulePullbackCongr hA hA hfg ≪≫
        dmModulePullbackId hA
    exact (CategoryTheory.Equivalence.mk F G unitIso counitIso).isEquivalence_functor
  have h_ass_obj : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (tripDom (G := T.X) X.toBase).toSchPseudofunctor.obj V),
      ((a.assoc.app V).toFunctor.obj x).fst = x.fst.fst ∧
      ((a.assoc.app V).toFunctor.obj x).snd.fst = x.fst.snd ∧
      ((a.assoc.app V).toFunctor.obj x).snd.snd = x.snd := by
    intro V x
    refine ⟨?_, ?_, ?_⟩
    · exact Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) a.assoc_fst) x
    · exact Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) a.assoc_snd_fst) x
    · exact Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) a.assoc_snd_snd) x
  have h_ass_map : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {x y : (tripDom (G := T.X) X.toBase).toSchPseudofunctor.obj V} (k : x ⟶ y),
      HEq ((a.assoc.app V).toFunctor.map k).snd.snd k.snd := by
    intro V x y k
    exact Functor.hcongr_hom (congrArg (fun t => (t.app V).toFunctor) a.assoc_snd_snd) k
  let toOn (Z : StackInGroupoids.{0}) :
      StackInGroupoidsOn.{1, 0, 0, 1} Scheme.fppfTopology :=
    ⟨Z.toSchPseudofunctor, fun U => Z.isGroupoid U.unop, Z.isStack⟩
  let mkOn {A B : StackInGroupoids.{0}} (φ : StackInGroupoids.Hom A B) :
      toOn A ⟶ toOn B :=
    Bicategory.InducedBicategory.mkHom φ
  have strongTrans_id_hasTransportNaturality (Z : StackInGroupoids.{0}) :
      StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
        (K := toOn Z) (L := toOn Z)
        (mkOn (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor)) := by
    intro V W v x
    dsimp only [mkOn, toOn]
    exact ⟨rfl, by simp [Pseudofunctor.StrongTrans.id, eqToHom_refl]⟩
  have transport_vcomp : ∀ {A B C : StackInGroupoids.{0}}
      (φ : StackInGroupoids.Hom A B) (ψ : StackInGroupoids.Hom B C)
      (hφ : StackMorphismHasTransportNaturality (mkOn φ))
      (hψ : StackMorphismHasTransportNaturality (mkOn ψ)),
      StackMorphismHasTransportNaturality
        (mkOn (Pseudofunctor.StrongTrans.vcomp φ ψ)) := by
    intro A B C φ ψ hφ hψ
    exact hφ.comp hψ
  have fst_transport : ∀ {A B : StackInGroupoids.{0}}
      {f : StackInGroupoids.Hom A (schemeStack (Spec (CommRingCat.of ℂ)))}
      {g : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of ℂ)))},
      StackMorphismHasTransportNaturality
        (mkOn (A := twoFibreProductStack f g) (B := A)
          ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g :
            StackInGroupoids.Hom (twoFibreProductStack f g) A))) := by
    intro A B f g
    exact fun _ _ => ⟨rfl, rfl⟩
  have snd_transport : ∀ {A B : StackInGroupoids.{0}}
      {f : StackInGroupoids.Hom A (schemeStack (Spec (CommRingCat.of ℂ)))}
      {g : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of ℂ)))},
      StackMorphismHasTransportNaturality
        (mkOn (A := twoFibreProductStack f g) (B := B)
          ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g :
            StackInGroupoids.Hom (twoFibreProductStack f g) B))) := by
    intro A B f g
    exact fun _ _ => ⟨rfl, rfl⟩
  have transport_pair : ∀ {A B K : StackInGroupoids.{0}}
      {f : StackInGroupoids.Hom A (schemeStack (Spec (CommRingCat.of ℂ)))}
      {g : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of ℂ)))}
      (α : StackInGroupoids.Hom K (twoFibreProductStack f g))
      (h₁ : StackMorphismHasTransportNaturality
        (mkOn (A := K) (B := A)
          (Pseudofunctor.StrongTrans.vcomp α
            ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g :
              StackInGroupoids.Hom (twoFibreProductStack f g) A)))))
      (h₂ : StackMorphismHasTransportNaturality
        (mkOn (A := K) (B := B)
          (Pseudofunctor.StrongTrans.vcomp α
            ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g :
              StackInGroupoids.Hom (twoFibreProductStack f g) B))))),
      StackMorphismHasTransportNaturality (mkOn α) := by
    intro A B K f g α h₁ h₂ V W v x
    let Fst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g
    let Snd := TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g
    let P := twoFibreProductStack f g
    let lhs := (α.app W).toFunctor.obj ((K.toSchPseudofunctor.map v).toFunctor.obj x)
    let rhs := (P.toSchPseudofunctor.map v).toFunctor.obj ((α.app V).toFunctor.obj x)
    obtain ⟨e₁, he₁⟩ := h₁ v x
    obtain ⟨e₂, he₂⟩ := h₂ v x
    dsimp only [mkOn, toOn, twoFibreProductStack, StackInGroupoids.twoFiberProduct, TauCeti.Stack.twoFiberProduct] at he₁ he₂
    have hFst_nat : (Fst.naturality v).hom.toNatTrans.app ((α.app V).toFunctor.obj x) = 𝟙 _ := by
      have htr := (fst_transport (f := f) (g := g)) v ((α.app V).toFunctor.obj x)
      obtain ⟨d, hd⟩ := htr
      dsimp only [mkOn, toOn, twoFibreProductStack, StackInGroupoids.twoFiberProduct, Fst] at hd
      cases d
      simp only [eqToHom_refl] at hd
      simpa only [Fst] using hd
    have hSnd_nat : (Snd.naturality v).hom.toNatTrans.app ((α.app V).toFunctor.obj x) = 𝟙 _ := by
      have htr := (snd_transport (f := f) (g := g)) v ((α.app V).toFunctor.obj x)
      obtain ⟨d, hd⟩ := htr
      dsimp only [mkOn, toOn, twoFibreProductStack, StackInGroupoids.twoFiberProduct, Snd] at hd
      cases d
      simp only [eqToHom_refl] at hd
      simpa only [Snd] using hd
    have hfst_nat : ((α.naturality v).hom.toNatTrans.app x).fst = eqToHom e₁ := by
      have hm : (Fst.app W).toFunctor.map ((α.naturality v).hom.toNatTrans.app x) =
          ((α.naturality v).hom.toNatTrans.app x).fst := rfl
      have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app α Fst v x
      rw [hFst_nat, hm] at hc
      have hc' : ((Pseudofunctor.StrongTrans.vcomp α Fst).naturality v).hom.toNatTrans.app x =
          ((α.naturality v).hom.toNatTrans.app x).fst :=
        hc.trans (Category.comp_id _)
      exact hc'.symm.trans he₁
    have hsnd_nat : ((α.naturality v).hom.toNatTrans.app x).snd = eqToHom e₂ := by
      have hm : (Snd.app W).toFunctor.map ((α.naturality v).hom.toNatTrans.app x) =
          ((α.naturality v).hom.toNatTrans.app x).snd := rfl
      have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app α Snd v x
      rw [hSnd_nat, hm] at hc
      have hc' : ((Pseudofunctor.StrongTrans.vcomp α Snd).naturality v).hom.toNatTrans.app x =
          ((α.naturality v).hom.toNatTrans.app x).snd :=
        hc.trans (Category.comp_id _)
      exact hc'.symm.trans he₂
    have e : lhs = rhs := by
      have e₁' : lhs.fst = rhs.fst := e₁
      have e₂' : lhs.snd = rhs.snd := e₂
      generalize lhs = a at e₁' e₂' ⊢
      generalize rhs = b at e₁' e₂' ⊢
      cases a; cases b; cases e₁'; cases e₂'
      congr 1
      exact Iso.ext Discrete.hom_eq
    refine ⟨e, ?_⟩
    apply CategoryTheory.Limits.CategoricalPullback.hom_ext
    · let π₁ := CategoryTheory.Limits.CategoricalPullback.π₁ (f.app W).toFunctor (g.app W).toFunctor
      exact hfst_nat.trans (eqToHom_map π₁ e).symm
    · let π₂ := CategoryTheory.Limits.CategoricalPullback.π₂ (f.app W).toFunctor (g.app W).toFunctor
      exact hsnd_nat.trans (eqToHom_map π₂ e).symm
  have assoc_transport : StackMorphismHasTransportNaturality (mkOn a.assoc) := by
    apply transport_pair (f := (schemeOverStack T.X).toBase) (g := W.toBase) (α := a.assoc)
    · change StackMorphismHasTransportNaturality
        (mkOn (Pseudofunctor.StrongTrans.vcomp a.assoc
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0}
            (groupToBase (G := T.X)) W.toBase)))
      rw [a.assoc_fst]
      exact StackMorphismHasTransportNaturality.comp
        (fst_transport (f := gSqToS (G := T.X)) (g := X.toBase))
        (fst_transport (f := groupToBase (G := T.X)) (g := groupToBase (G := T.X)))
    · apply transport_pair (f := (schemeOverStack T.X).toBase) (g := X.toBase)
      · change StackMorphismHasTransportNaturality
          (mkOn (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp a.assoc
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                (groupToBase (G := T.X)) W.toBase))
            (TauCeti.Stack.twoFiberProduct.fst.{1, 0}
              (groupToBase (G := T.X)) X.toBase)))
        rw [a.assoc_snd_fst]
        exact StackMorphismHasTransportNaturality.comp
          (fst_transport (f := gSqToS (G := T.X)) (g := X.toBase))
          (snd_transport (f := groupToBase (G := T.X)) (g := groupToBase (G := T.X)))
      · change StackMorphismHasTransportNaturality
          (mkOn (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp a.assoc
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                (groupToBase (G := T.X)) W.toBase))
            (groupSchemeActionProjectionPseudofunctor T.X X)))
        rw [a.assoc_snd_snd]
        exact snd_transport (f := gSqToS (G := T.X)) (g := X.toBase)
  have twiceProd_obj_ext : ∀ {A₁ A₂ : StackInGroupoids.{0}}
      {f : StackInGroupoids.Hom A₁ (schemeStack (Spec (CommRingCat.of ℂ)))}
      {g : StackInGroupoids.Hom A₂ (schemeStack (Spec (CommRingCat.of ℂ)))}
      (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {x y : (twoFibreProductStack f g).toSchPseudofunctor.obj V}
      (hf : x.fst = y.fst) (hs : x.snd = y.snd), x = y := by
    intro A₁ A₂ f g V x y hf hs
    cases x; cases y; cases hf; cases hs
    congr 1
    exact Iso.ext Discrete.hom_eq
  have twiceProd_hom_heq : ∀ {A₁ A₂ : StackInGroupoids.{0}}
      {f : StackInGroupoids.Hom A₁ (schemeStack (Spec (CommRingCat.of ℂ)))}
      {g : StackInGroupoids.Hom A₂ (schemeStack (Spec (CommRingCat.of ℂ)))}
      (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {x x' y y' : (twoFibreProductStack f g).toSchPseudofunctor.obj V}
      {k : x ⟶ y} {l : x' ⟶ y'}
      (hx : x = x') (hy : y = y')
      (hf : HEq k.fst l.fst) (hs : HEq k.snd l.snd), HEq k l := by
    intro A₁ A₂ f g V x x' y y' k l hx hy hf hs
    subst hx; subst hy
    exact heq_of_eq (CategoryTheory.Limits.CategoricalPullback.hom_ext
      (eq_of_heq hf) (eq_of_heq hs))
  have hdisc_heq : ∀ {A : Type} {u u' v v' : ULift.{1} (Discrete A)}
      {p : u ⟶ v} {q : u' ⟶ v'}, u = u' → v = v' → HEq p q := by
    intro A u u' v v' p q hu hv
    subst hu; subst hv
    exact heq_of_eq Discrete.hom_eq
  have assoc_hasInverse : ∃ inv : StackInGroupoids.Hom
        (groupSchemeActionProduct T.X W).X (tripDom (G := T.X) X.toBase),
      Pseudofunctor.StrongTrans.vcomp a.assoc inv =
        Pseudofunctor.StrongTrans.id
          (tripDom (G := T.X) X.toBase).toSchPseudofunctor ∧
      Pseudofunctor.StrongTrans.vcomp inv a.assoc =
        Pseudofunctor.StrongTrans.id
          (groupSchemeActionProduct T.X W).X.toSchPseudofunctor := by
    let P_over : StackOver (Spec (CommRingCat.of ℂ)) := W
    let Q_over : StackOver (Spec (CommRingCat.of ℂ)) := groupSchemeActionProduct T.X W
    let groupBase : StackInGroupoids.Hom (schemeStack T.X.left)
        (schemeStack (Spec (CommRingCat.of ℂ))) :=
      groupToBase (G := T.X)
    let sqBase : StackInGroupoids.Hom (gSq (G := T.X))
        (schemeStack (Spec (CommRingCat.of ℂ))) :=
      gSqToS (G := T.X)
    let nested₁ : StackInGroupoids.Hom Q_over.X (schemeStack T.X.left) :=
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} groupBase P_over.toBase
    let nested₂ : StackInGroupoids.Hom Q_over.X P_over.X :=
      groupSchemeActionProjectionPseudofunctor T.X P_over
    let q : StackInGroupoids.Hom P_over.X X.X :=
      groupSchemeActionProjectionPseudofunctor T.X X
    have hPairG : Pseudofunctor.StrongTrans.vcomp nested₁ groupBase =
        Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp nested₂
            (actFst (G := T.X) X.toBase)) groupBase := by
      apply strongTrans_eq_of_pt (P := yoneda.obj (Spec (CommRingCat.of ℂ)))
      intro V x
      exact (Discrete.eq_of_hom x.iso.hom).trans (Discrete.eq_of_hom x.snd.iso.inv)
    let pairG : StackInGroupoids.Hom Q_over.X (gSq (G := T.X)) :=
      schemeStackPullbackPair (f := groupBase) (g := groupBase) nested₁
        (Pseudofunctor.StrongTrans.vcomp nested₂
          (actFst (G := T.X) X.toBase)) hPairG
    have hInv : Pseudofunctor.StrongTrans.vcomp pairG sqBase =
        Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp nested₂ q) X.toBase := by
      apply strongTrans_eq_of_pt (P := yoneda.obj (Spec (CommRingCat.of ℂ)))
      intro V x
      exact Discrete.eq_of_hom x.iso.hom
    let inv : StackInGroupoids.Hom Q_over.X
        (tripDom (G := T.X) X.toBase) :=
      schemeStackPullbackPair (f := sqBase) (g := X.toBase) pairG
        (Pseudofunctor.StrongTrans.vcomp nested₂ q) hInv
    have nested₂Transport : StackMorphismHasTransportNaturality (mkOn nested₂) :=
      fun _ _ => ⟨rfl, rfl⟩
    have qTransport : StackMorphismHasTransportNaturality (mkOn q) :=
      fun _ _ => ⟨rfl, rfl⟩
    have actFstTransport : StackMorphismHasTransportNaturality
        (mkOn (actFst (G := T.X) X.toBase)) :=
      fun _ _ => ⟨rfl, rfl⟩
    have pairGTransport : StackMorphismHasTransportNaturality (mkOn pairG) :=
      schemeStackPullbackPair_hasTransportNaturality (f := groupBase) (g := groupBase)
        nested₁ (Pseudofunctor.StrongTrans.vcomp nested₂
          (actFst (G := T.X) X.toBase)) hPairG
        (transport_vcomp nested₂ (actFst (G := T.X) X.toBase)
          nested₂Transport actFstTransport)
    have invTransport : StackMorphismHasTransportNaturality (mkOn inv) := by
      apply transport_pair (f := sqBase) (g := X.toBase) (α := inv)
      · dsimp only [inv]
        rw [schemeStackPullbackPair_fst]
        exact pairGTransport
      · dsimp only [inv]
        rw [schemeStackPullbackPair_snd]
        exact transport_vcomp nested₂ q nested₂Transport qTransport
    have idTripTransport : StackMorphismHasTransportNaturality
        (mkOn (Pseudofunctor.StrongTrans.id
          (tripDom (G := T.X) X.toBase).toSchPseudofunctor)) :=
      strongTrans_id_hasTransportNaturality (tripDom (G := T.X) X.toBase)
    have idQTransport : StackMorphismHasTransportNaturality
        (mkOn (Pseudofunctor.StrongTrans.id Q_over.X.toSchPseudofunctor)) :=
      strongTrans_id_hasTransportNaturality Q_over.X
    refine ⟨inv, ?_, ?_⟩
    · have happ : ∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ,
          (Pseudofunctor.StrongTrans.vcomp a.assoc inv).app V =
            (Pseudofunctor.StrongTrans.id
              (tripDom (G := T.X) X.toBase).toSchPseudofunctor).app V := by
        intro V
        apply Cat.Hom.ext
        apply CategoryTheory.Functor.hext
        · intro x
          obtain ⟨h1, h2, h3⟩ := h_ass_obj V x
          exact twiceProd_obj_ext (f := sqBase) (g := X.toBase) V
            (twiceProd_obj_ext (f := groupBase) (g := groupBase) V h1 h2) h3
        · intro x y k
          obtain ⟨hx1, hx2, hx3⟩ := h_ass_obj V x
          obtain ⟨hy1, hy2, hy3⟩ := h_ass_obj V y
          have heqx : ((Pseudofunctor.StrongTrans.vcomp a.assoc inv).app V).toFunctor.obj x =
              ((Pseudofunctor.StrongTrans.id
                (tripDom (G := T.X) X.toBase).toSchPseudofunctor).app V).toFunctor.obj x :=
            twiceProd_obj_ext (f := sqBase) (g := X.toBase) V
              (twiceProd_obj_ext (f := groupBase) (g := groupBase) V hx1 hx2) hx3
          have heqy : ((Pseudofunctor.StrongTrans.vcomp a.assoc inv).app V).toFunctor.obj y =
              ((Pseudofunctor.StrongTrans.id
                (tripDom (G := T.X) X.toBase).toSchPseudofunctor).app V).toFunctor.obj y :=
            twiceProd_obj_ext (f := sqBase) (g := X.toBase) V
              (twiceProd_obj_ext (f := groupBase) (g := groupBase) V hy1 hy2) hy3
          exact twiceProd_hom_heq (f := sqBase) (g := X.toBase) V heqx heqy
            (twiceProd_hom_heq (f := groupBase) (g := groupBase) V
              (twiceProd_obj_ext (f := groupBase) (g := groupBase) V hx1 hx2)
              (twiceProd_obj_ext (f := groupBase) (g := groupBase) V hy1 hy2)
              (hdisc_heq hx1 hy1) (hdisc_heq hx2 hy2))
            (h_ass_map V k)
      exact congrArg Bicategory.InducedBicategory.Hom.hom
        (cat_strongTrans_eq_of_transport
          (α := mkOn (Pseudofunctor.StrongTrans.vcomp a.assoc inv))
          (β := mkOn (Pseudofunctor.StrongTrans.id
            (tripDom (G := T.X) X.toBase).toSchPseudofunctor))
          happ (transport_vcomp a.assoc inv assoc_transport invTransport)
          idTripTransport)
    · have happ : ∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ,
          (Pseudofunctor.StrongTrans.vcomp inv a.assoc).app V =
            (Pseudofunctor.StrongTrans.id Q_over.X.toSchPseudofunctor).app V := by
        intro V
        apply Cat.Hom.ext
        apply CategoryTheory.Functor.hext
        · intro x
          obtain ⟨h1, h2, h3⟩ := h_ass_obj V ((inv.app V).toFunctor.obj x)
          exact twiceProd_obj_ext (f := groupBase) (g := P_over.toBase) V
            h1 (twiceProd_obj_ext (f := groupBase) (g := X.toBase) V h2 h3)
        · intro x y k
          obtain ⟨hx1, hx2, hx3⟩ := h_ass_obj V ((inv.app V).toFunctor.obj x)
          obtain ⟨hy1, hy2, hy3⟩ := h_ass_obj V ((inv.app V).toFunctor.obj y)
          have heqx : ((Pseudofunctor.StrongTrans.vcomp inv a.assoc).app V).toFunctor.obj x =
              ((Pseudofunctor.StrongTrans.id Q_over.X.toSchPseudofunctor).app V).toFunctor.obj x :=
            twiceProd_obj_ext (f := groupBase) (g := P_over.toBase) V
              hx1 (twiceProd_obj_ext (f := groupBase) (g := X.toBase) V hx2 hx3)
          have heqy : ((Pseudofunctor.StrongTrans.vcomp inv a.assoc).app V).toFunctor.obj y =
              ((Pseudofunctor.StrongTrans.id Q_over.X.toSchPseudofunctor).app V).toFunctor.obj y :=
            twiceProd_obj_ext (f := groupBase) (g := P_over.toBase) V
              hy1 (twiceProd_obj_ext (f := groupBase) (g := X.toBase) V hy2 hy3)
          exact twiceProd_hom_heq (f := groupBase) (g := P_over.toBase) V heqx heqy
            (hdisc_heq hx1 hy1)
            (twiceProd_hom_heq (f := groupBase) (g := X.toBase) V
              (twiceProd_obj_ext (f := groupBase) (g := X.toBase) V hx2 hx3)
              (twiceProd_obj_ext (f := groupBase) (g := X.toBase) V hy2 hy3)
              (hdisc_heq hx2 hy2) (h_ass_map V ((inv.app V).toFunctor.map k)))
      exact congrArg Bicategory.InducedBicategory.Hom.hom
        (cat_strongTrans_eq_of_transport
          (α := mkOn (Pseudofunctor.StrongTrans.vcomp inv a.assoc))
          (β := mkOn (Pseudofunctor.StrongTrans.id Q_over.X.toSchPseudofunctor))
          happ (transport_vcomp inv a.assoc invTransport assoc_transport)
          idQTransport)
  refine ⟨k, j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [k]
    exact groupSchemeActionProductChangeGroup_snd ρ X
  · dsimp only [j]
    rw [HodgeAtoms.Stack.strongTrans_vcomp_assoc, groupSchemeActionProductChangeGroup_snd]
    exact equivariantLinearization_hbq_action_product_hom_ext
      (a.assoc_snd_fst.trans a.faceDrop_fst.symm)
      (a.assoc_snd_snd.trans a.faceDrop_snd.symm)
  · exact dmEquiv_of_inverse k (groupSchemeActionProductChangeGroup σ X) hp
      (groupSchemeActionProduct_isDeligneMumford V X hX)
      (cg_inverse X).1 (cg_inverse X).2
  · obtain ⟨invAssoc, hinv1, hinv2⟩ := assoc_hasInverse
    let j_inv : StackInGroupoids.Hom (groupSchemeActionProduct V.X W).X
        (tripDom (G := T.X) X.toBase) :=
      Pseudofunctor.StrongTrans.vcomp
        (groupSchemeActionProductChangeGroup σ W) invAssoc
    refine dmEquiv_of_inverse j j_inv ht
      (groupSchemeActionProduct_isDeligneMumford V W hp) ?_ ?_
    · dsimp only [j, j_inv]
      rw [HodgeAtoms.Stack.strongTrans_vcomp_assoc]
      have h1 : Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp
            (groupSchemeActionProductChangeGroup ρ W)
            (groupSchemeActionProductChangeGroup σ W)) invAssoc = invAssoc := by
        rw [(cg_inverse W).1]
        exact strongTrans_id_vcomp (A := (groupSchemeActionProduct T.X W).X)
          (B := tripDom (G := T.X) X.toBase) invAssoc
      rw [← HodgeAtoms.Stack.strongTrans_vcomp_assoc
        (groupSchemeActionProductChangeGroup ρ W)
        (groupSchemeActionProductChangeGroup σ W) invAssoc, h1]
      exact hinv1
    · dsimp only [j, j_inv]
      rw [HodgeAtoms.Stack.strongTrans_vcomp_assoc]
      rw [← HodgeAtoms.Stack.strongTrans_vcomp_assoc invAssoc a.assoc
        (groupSchemeActionProductChangeGroup ρ W), hinv2]
      have h2 : Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.id
            (groupSchemeActionProduct T.X W).X.toSchPseudofunctor)
          (groupSchemeActionProductChangeGroup ρ W) =
          groupSchemeActionProductChangeGroup ρ W :=
        strongTrans_id_vcomp (A := (groupSchemeActionProduct T.X W).X)
          (B := (groupSchemeActionProduct V.X W).X)
          (groupSchemeActionProductChangeGroup ρ W)
      rw [h2]
      exact (cg_inverse W).2
  · dsimp only [k]
    exact groupSchemeActionProductChangeGroup_fst ρ X
  · dsimp only [j, D₀, k]
    have hL : Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp a.assoc
          (groupSchemeActionProductChangeGroup ρ W))
        (actFst (G := V.X) W.toBase) =
        Pseudofunctor.StrongTrans.vcomp a.assoc
          (Pseudofunctor.StrongTrans.vcomp (actFst (G := T.X) W.toBase)
            (schemeStackMap ρ.left)) := by
      rw [HodgeAtoms.Stack.strongTrans_vcomp_assoc, groupSchemeActionProductChangeGroup_fst]
    have hR : Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker)
        (Pseudofunctor.StrongTrans.vcomp
          (groupSchemeActionProductChangeGroup ρ X)
          (actFst (G := V.X) X.toBase)) =
        Pseudofunctor.StrongTrans.vcomp a.assoc
          (Pseudofunctor.StrongTrans.vcomp (actFst (G := T.X) W.toBase)
            (schemeStackMap ρ.left)) := by
      rw [groupSchemeActionProductChangeGroup_fst]
      have h1 := HodgeAtoms.Stack.strongTrans_vcomp_assoc
        a.assoc a.actWhisker
        (Pseudofunctor.StrongTrans.vcomp (actFst (G := T.X) X.toBase)
          (schemeStackMap ρ.left))
      rw [h1]
      have h2 : Pseudofunctor.StrongTrans.vcomp a.actWhisker
          (Pseudofunctor.StrongTrans.vcomp (actFst (G := T.X) X.toBase)
            (schemeStackMap ρ.left)) =
          Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp a.actWhisker
              (actFst (G := T.X) X.toBase))
            (schemeStackMap ρ.left) :=
        (HodgeAtoms.Stack.strongTrans_vcomp_assoc a.actWhisker
          (actFst (G := T.X) X.toBase) (schemeStackMap ρ.left)).symm
      rw [h2, a.actWhisker_fst]
    exact hL.trans hR.symm

end HodgeAtoms

