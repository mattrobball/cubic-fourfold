module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.mate.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.transport
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.extension.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.true_comp
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- The transposed faces agree if their untransposed maps agree after
the base-change comparison on the test chart. -/
theorem invariantFacesEqual_of_test {C D E J : Type*}
    [Category* C] [Category* D] [Category* E] [Category* J]
    {F : C ⥤ D} {G : D ⥤ C} {T : C ⥤ E} {H : E ⥤ C}
    (A : F ⊣ G) (B : T ⊣ H) {L U : D ⥤ E}
    (α : T ≅ F ⋙ L) (θ : F ⋙ L ≅ F ⋙ U) {M : D} (e : L.obj M ≅ U.obj M)
    (S : D ⥤ J) (V : C ⥤ J)
    (t : S.obj M ⟶ V.obj (G.obj M))
    {K : Type*} [Category* K] (I : E ⥤ K) (Q : J ⥤ K) (σ : T ⋙ I ≅ V ⋙ Q)
    (inj : Function.Injective (fun v : S.obj M ⟶ V.obj (H.obj (U.obj M)) =>
      Q.map v ≫ σ.inv.app (H.obj (U.obj M)) ≫ I.map (B.counit.app (U.obj M))))
    (h : Q.map t ≫ σ.inv.app (G.obj M) ≫ I.map (α.hom.app (G.obj M)) ≫
        I.map (L.map (A.counit.app M)) ≫ I.map e.hom =
      Q.map t ≫ σ.inv.app (G.obj M) ≫ I.map (α.hom.app (G.obj M)) ≫
        I.map (θ.hom.app (G.obj M)) ≫ I.map (U.map (A.counit.app M))) :
    InvariantFacesEqual A B α θ e S V t := by
  have step (g : T.obj (G.obj M) ⟶ U.obj M) :
      Q.map (t ≫ V.map (B.homEquiv _ _ g)) ≫ σ.inv.app (H.obj (U.obj M)) ≫
        I.map (B.counit.app (U.obj M)) =
      Q.map t ≫ σ.inv.app (G.obj M) ≫ I.map g := by
    have hn := σ.inv.naturality (B.homEquiv _ _ g)
    dsimp only [Functor.comp_map] at hn
    have hb := (B.homEquiv _ _).symm_apply_apply g
    rw [Adjunction.homEquiv_symm_apply] at hb
    rw [Q.map_comp, Category.assoc, ← Category.assoc _ (σ.inv.app _), hn,
      Category.assoc, ← I.map_comp, hb]
  unfold InvariantFacesEqual
  apply inj
  dsimp only [Functor.id_obj]
  rw [step, step]
  simpa only [Functor.map_comp] using h

/-- Test equality of the two invariant faces on the base change of the kernel pair. -/
theorem dmInvariantFacesEqual_of_test
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hc : IsRepresentableWith (fun _ _ _ => True) c)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp c))
    (M : DifferentialStackModules P) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let _F := dmModulePullback c hZ hP
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    let θ := dmModuleSquareOfCell c a c b (twoFibreProductComm c c) hZ hP hP hR
    ∀ e : L.obj M ≅ U.obj M,
    let w := schemeStack_isDeligneMumford W
    let u := l.vcomp c
    let G := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism c hZ hP)
    let S := dmModulePullback l hP w
    let V := dmModulePullback u hZ w
    ∀ t : S.obj M ⟶ V.obj (G.obj M),
    let A := dmModulePullbackAdj c hZ hP
    let B := dmModulePullbackAdj (a.vcomp c) hZ hR
    let α := (dmModulePullbackComp a c hR hP hZ).symm
    (∀ (D : StackInGroupoids.{0}) (hD : IsDeligneMumford D)
      (i : StackInGroupoids.Hom D R) (q : StackInGroupoids.Hom D (schemeStack W))
      (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor)
        (G := Z.toSchPseudofunctor)) (i.vcomp (a.vcomp c)) (q.vcomp u)),
      let I := dmModulePullback i hR hD
      let Q := dmModulePullback q w hD
      let σ := dmModuleSquareOfCell (a.vcomp c) i u q cell hZ hR w hD
      Q.map t ≫ σ.inv.app (G.obj M) ≫ I.map (α.hom.app (G.obj M)) ≫
        I.map (L.map (A.counit.app M)) ≫ I.map e.hom =
      Q.map t ≫ σ.inv.app (G.obj M) ≫ I.map (α.hom.app (G.obj M)) ≫
        I.map (θ.hom.app (G.obj M)) ≫ I.map (U.map (A.counit.app M))) →
    InvariantFacesEqual A B α θ e S V t := by
  intro R hR a b F L U θ e w u G S V t A B α h
  let r := a.vcomp c
  have hr : IsRepresentableWith (fun _ _ _ => True) r :=
    IsRepresentableWith.true_comp a c (twoFibreProductFst_isRepresentableWith c c hc) hc
  let D := twoFibreProductStack r u
  let hD : IsDeligneMumford D := dmStackFibreProduct_isDeligneMumford r u hR hZ w
  let i : StackInGroupoids.Hom D R := TauCeti.Stack.twoFiberProduct.fst.{1,0} r u
  let q : StackInGroupoids.Hom D (schemeStack W) := TauCeti.Stack.twoFiberProduct.snd.{1,0} r u
  exact invariantFacesEqual_of_test A B α θ e S V t (dmModulePullback i hR hD)
    (dmModulePullback q w hD) (dmModuleSquareOfCell r i u q (twoFibreProductComm r u) hZ hR w hD)
    (dmModuleMateEvaluation r u hR hZ w hr he (U.obj M) (S.obj M)).1
    (h D hD i q (twoFibreProductComm r u))

end HodgeAtoms
