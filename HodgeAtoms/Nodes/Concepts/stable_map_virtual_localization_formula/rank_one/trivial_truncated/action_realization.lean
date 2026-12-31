module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.extract_loops
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.group_point
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_virtual_pullback.precomp_ext
import Mathlib.Tactic.Choose

/-!
# The trivial action on a stack realizes the trivial coherent action
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A natural endomorphism over the identity lifts through the Grothendieck construction of a precomposition by acting as the identity after forgetting the labels. -/
theorem trivialActionLiftLabels {C D I : Type*} [Category* C] [Category* D] [Category* I]
    (K : D ⥤ C) (X : LocallyDiscrete C ⥤ᵖ Cat)
    (e : I ⥤ (K.toPseudofunctor.comp X).Grothendieck)
    (p : I ⥤ D) (h : e ⋙ Pseudofunctor.Grothendieck.forget _ = p)
    (b : p ⟶ p) (hb : ∀ i, K.map (b.app i) = 𝟙 _) :
    ∃ t : e ⟶ e, ∀ i, (t.app i).base ≫ eqToHom (Functor.congr_obj h i) =
      eqToHom (Functor.congr_obj h i) ≫ b.app i := by
  subst p
  let L := grothendieckPrecomp K X
  have lift {x : (K.toPseudofunctor.comp X).Grothendieck} (g : x.base ⟶ x.base)
      (u : L.obj x ⟶ L.obj x) (hu : u.base = K.map g) :
      ∃ v : x ⟶ x, v.base = g ∧ L.map v = u := by
    rcases u with ⟨ub,uf⟩
    change ub = _ at hu
    subst ub
    exact ⟨⟨g,uf⟩,rfl,rfl⟩
  choose t ht he using fun i => lift (x := e.obj i) (b.app i) (𝟙 _) (hb i).symm
  refine ⟨⟨t,?_⟩,?_⟩
  · intro i j f
    refine grothendieckPrecomp_hom_ext K X _ _ ?_ ?_
    · change (e.map f).base ≫ (t j).base = (t i).base ≫ (e.map f).base
      rw [ht,ht]
      exact b.naturality f
    · change L.map _ = L.map _
      rw [L.map_comp,L.map_comp,he,he,Category.comp_id,Category.id_comp]
  · intro i
    simpa only [eqToHom_refl,Category.comp_id,Category.id_comp] using ht i

set_option backward.isDefEq.respectTransparency false in
/-- The trivial action of a group scheme on the extension of a stack realizes the trivial coherent action of its functor of points. -/
theorem trivialDmStackGroupAction_realizes {S : Scheme.{u}} (T : Grp (Over S))
    (F : FppfSliceStack S) :
    DmActionRealizesCoherentAction (X := F) (trivialDmStackGroupAction T F)
      (trivialCoherentAction (yonedaGrp.obj T) F.val) := by
  let A := trivialCoherentAction (yonedaGrp.obj T) F.val
  refine (dmActionRealizesCoherentAction_iff (X := F) (trivialDmStackGroupAction T F) A).mpr ?_
  rw [trivialDmStackGroupAction_smul_eq_proj]
  intro P proj total point moved over test labels forgetA
  let E := coherentActionRecoveryFunctor A F.property.1 point
  have h : E ⋙ forgetA = test.op ⋙ labels :=
    coherentActionRecoveryForgetEq A F.property.1 point test rfl
  obtain ⟨i,hi⟩ := coherentActionRecovery_iso A F.property.1 point test rfl
  let g (x : P.CoGrothendieck) : (yonedaGrp.obj T).obj (op (test.obj x)) :=
    sliceExtensionActionGroupPoint F.property.1 F.property.2 x.base x.fiber
  let b : test.op ⋙ labels ⟶ test.op ⋙ labels :=
    { app := fun x => singleObjSectionLabel (P := yonedaGrp.obj T) _ (g x.unop)
      naturality := by
        intro x y f
        have hg : g y.unop = (yonedaGrp.obj T).map (test.op.map f) (g x.unop) :=
          sliceExtensionActionGroupPoint_total T F.property.1 F.property.2 f.unop
        dsimp only [Functor.comp_map]
        rw [hg]
        exact (singleObjSectionLabel_naturality (P := yonedaGrp.obj T)
          (test.op.map f) (g x.unop)).symm }
  obtain ⟨t,ht⟩ := trivialActionLiftLabels (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T)))
    F.val E (test.op ⋙ labels) h b (fun _ => rfl)
  exact ⟨E,E,h,h,i,i,t,hi,hi,fun x => ht (op x)⟩

end HodgeAtoms
