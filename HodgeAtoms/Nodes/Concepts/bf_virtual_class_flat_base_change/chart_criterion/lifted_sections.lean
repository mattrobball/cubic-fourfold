module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.comm_ring_sheaf_universe_lift
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.global_sections

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- Lifting the rings of functions and pulling them back along an equivalence
of categories still leaves the presheaf with only the identity automorphism. -/
theorem liftedGlobalSections_aut_eq_id {S : Scheme.{0}} {C : Type*} [Category* C]
    (p : C ⥤ Over S) [p.IsEquivalence] :
    let R := (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf S)).obj ⋙
      forget₂ CommRingCat.{1} RingCat.{1}
    ∀ e : p.op ⋙ R ≅ p.op ⋙ R, e.hom = 𝟙 _ := by
  intro R e
  let F := (p.op.asEquivalence.congrLeft (E := RingCat.{1})).inverse
  let a : R ≅ R := F.preimageIso (X := R) (Y := R) e
  let g : ∀ X : Over S, Γ(X.left, ⊤) ≅ Γ(X.left, ⊤) := fun X =>
    let u : ULift.{1} (Γ(X.left, ⊤)) ≃+* Γ(X.left, ⊤) := ULift.ringEquiv
    (u.symm.trans ((a.app (op X)).ringCatIsoToRingEquiv.trans u)).toCommRingCatIso
  have hn : ∀ {X Y : Over S} (f : X ⟶ Y),
      (g Y).hom ≫ f.left.appTop = f.left.appTop ≫ (g X).hom := by
    intro X Y f
    apply ConcreteCategory.ext
    apply RingHom.ext
    intro x
    exact congrArg (fun k : R.obj (op Y) ⟶ R.obj (op X) =>
      (k (ULift.up x)).down) (a.hom.naturality f.op).symm
  have ha : a.hom = 𝟙 R := by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.ext
    apply RingHom.ext
    intro x
    exact ULift.ext (globalSections_over_aut_apply g hn X.unop x.down)
  have he : F.map a.hom = e.hom := F.map_preimage e.hom
  exact he.symm.trans ((congrArg F.map ha).trans (F.map_id R))

end HodgeAtoms.Stack
