module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_restrictOfTrans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CartesianConstructor


lemma stackFiniteLocallyFree_restrictOfTrans_id {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (y : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ((obj y).obj, ⊤)) :
    stackFiniteLocallyFree_restrictOfTrans obj trans (𝟙 y) s = s := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 y.base)
  have hu := CategoryTheory.unit_conjugateEquiv
    (adj₁ := CategoryTheory.Adjunction.id) (adj₂ := adj)
    (α := (Scheme.Modules.pullbackId y.base).hom) (obj y).obj
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at hu
  have hunit' := congrArg
    (fun f => f ≫ (Scheme.Modules.pushforwardId y.base).hom.app (obj y).obj) hu
  have hnat := (Scheme.Modules.pushforwardId y.base).hom.naturality
    ((Scheme.Modules.pullbackId y.base).hom.app (obj y).obj)
  simp only [Functor.id_obj, Functor.id_map] at hnat
  conv_rhs at hunit' => rw [Category.assoc, hnat, ← Category.assoc]
  have hsections := congrArg (fun f => f.app ⊤ s) hunit'
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Hom.id_preimage, Scheme.Modules.pushforwardId_hom_app_app,
    Scheme.Modules.pushforwardId_inv_app_app, Adjunction.id_unit, NatTrans.id_app,
    Category.id_comp, Functor.id_obj, ConcreteCategory.id_apply] at hsections
  simp only [stackFiniteLocallyFree_restrictOfTrans, trans_id, Iso.app_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp]
  change (ConcreteCategory.hom
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId y.base).hom.app (obj y).obj) ⊤))
      (Scheme.Hom.pullbackSections (𝟙 y.base) (obj y).obj ⊤ s) = s
  rw [AlgebraicGeometry.Scheme.Hom.pullbackSections_apply]
  exact (ConcreteCategory.comp_apply _ _ s).symm.trans hsections.symm

end CartesianConstructor

section CartesianConstructor


lemma stackFiniteLocallyFree_restrictOfTrans_comp {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f)
    {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y)
    (s : Γ((obj y).obj, ⊤)) :
    stackFiniteLocallyFree_restrictOfTrans obj trans (f ≫ g) s =
      stackFiniteLocallyFree_restrictOfTrans obj trans f
        (stackFiniteLocallyFree_restrictOfTrans obj trans g s) := by
  let α : (Scheme.Modules.pullback g.base).obj (obj y).obj ⟶ (obj y').obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (obj y)).symm ≫ (trans g).hom.hom
  let β : (Scheme.Modules.pullback f.base).obj (obj y').obj ⟶ (obj y'').obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y')).symm ≫ (trans f).hom.hom
  have hmor :
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g).base (obj y)).symm ≫
        (trans (f ≫ g)).hom.hom =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (obj y).obj ≫
        (Scheme.Modules.pullback f.base).map α ≫ β := by
    rw [trans_comp f g]
    change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f.base ≫ g.base) (obj y)).symm ≫
        (((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (obj y)).hom ≫
          ((FiniteLocallyFreeSheaf.pullback f.base).map (trans g).hom).hom) ≫
          (trans f).hom.hom = _
    rw [FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom]
    simp only [α, β, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  change (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g).base (obj y)).symm ≫
      (trans (f ≫ g)).hom.hom).app ⊤ ((f ≫ g).base.pullbackSections (obj y).obj ⊤ s) =
    β.app ⊤ (f.base.pullbackSections (obj y').obj ⊤
      (α.app ⊤ (g.base.pullbackSections (obj y).obj ⊤ s)))
  rw [hmor]
  exact Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections f.base g.base α β ⊤ s

end CartesianConstructor

end HodgeAtoms.Stack
