module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundleSectionPasting
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PushforwardIndexIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraSheafification

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
  stackFiniteLocallyFree_toEtale

/-- Pulling back a compatible family of sections of a bundle along two maps of Deligne–Mumford
stacks one after the other is the pullback along the composite map, at the pasted pair of
étale charts. -/
theorem etalePullbackSection_pasting {X X' X'' : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom X'' X')
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (F : StackFiniteLocallyFreeModule X) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X''.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (p : ((sectionPairFunctor f hX hX').obj V).obj.obj (op U))
    (q : ((sectionPairFunctor g hX' hX'').obj U).obj.obj (op W)) :
    ∀ j, (stackFiniteLocallyFree_pullbackCompIso g f F).hom.val.app (op (etaleElemToCoGroth W j))
      ((stackFiniteLocallyFree_etalePullbackSection g hX' hX''
        (stackFiniteLocallyFree_pullback f F) U
        (stackFiniteLocallyFree_etalePullbackSection f hX hX' F V s U p) W q).1 j) =
      (stackFiniteLocallyFree_etalePullbackSection (g.vcomp f) hX hX'' F V s W
        (etaleCompositeSectionPair f g hX hX' hX'' V U W p q)).1 j := by
  intro j
  let k := (NatTrans.mapElements q.1.hom).obj j
  let l := (NatTrans.mapElements p.1.hom).obj k
  let q₁ : (Pseudofunctor.CoGrothendieck.map g).obj
      (etaleElemToCoGroth W j) ⟶ etaleElemToCoGroth U k :=
    { base := 𝟙 j.1.unop
      fiber := (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
        (X'.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }
  let q₂ : (Pseudofunctor.CoGrothendieck.map f).obj
      (etaleElemToCoGroth U k) ⟶ etaleElemToCoGroth V l :=
    { base := 𝟙 k.1.unop
      fiber := (p.2.inv.as.app ⟨k.1⟩).toNatTrans.app (ULift.up (Discrete.mk k.2)) ≫
        (X.toSchPseudofunctor.mapId ⟨k.1⟩).inv.toNatTrans.app _ }
  let r := etaleCompositeSectionPair f g hX
    hX' hX'' V U W p q
  let q₃ : (Pseudofunctor.CoGrothendieck.map
      (g.vcomp f)).obj
      (etaleElemToCoGroth W j) ⟶ etaleElemToCoGroth V l :=
    { base := 𝟙 j.1.unop
      fiber := (r.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
        (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }
  have hq : (Pseudofunctor.CoGrothendieck.map f).map q₁ ≫ q₂ = q₃ := by
    as_aux_lemma =>
      change (Pseudofunctor.CoGrothendieck.map f).map
        ((Pseudofunctor.CoGrothendieck.ι X'.toSchPseudofunctor j.1.unop).map _) ≫
        (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor j.1.unop).map _ =
        (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor j.1.unop).map _
      rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
      let α := (f.app ⟨j.1⟩).toFunctor.map
        ((q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)))
      let β := (p.2.inv.as.app ⟨k.1⟩).toNatTrans.app (ULift.up (Discrete.mk k.2))
      let γ := (r.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2))
      let I := Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor j.1.unop
      have hmaps : I.map α ≫ I.map β = I.map (α ≫ β) := (I.map_comp α β).symm
      change I.map α ≫ I.map β = I.map γ
      rw [hmaps]
      apply congrArg I.map
      let ep := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp p.2 ⟨k.1⟩)).app
        (ULift.up (Discrete.mk k.2))
      let eq := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp q.2 ⟨j.1⟩)).app
        (ULift.up (Discrete.mk j.2))
      let er := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r.2 ⟨j.1⟩)).app
        (ULift.up (Discrete.mk j.2))
      let H := (f.app ⟨j.1⟩).toFunctor
      have hp_hom : ep.hom = (p.2.hom.as.app ⟨k.1⟩).toNatTrans.app (ULift.up (Discrete.mk k.2)) := by
        exact (Iso.app_hom (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp p.2 ⟨k.1⟩)) _).trans
          ((congrArg (fun n => n.app (ULift.up (Discrete.mk k.2)))
            (Cat.Hom.toNatIso_hom (Pseudofunctor.StrongTrans.isoApp p.2 ⟨k.1⟩))).trans
            (congrArg (fun n => n.toNatTrans.app (ULift.up (Discrete.mk k.2)))
              (Pseudofunctor.StrongTrans.isoApp_hom p.2 ⟨k.1⟩)))
      have hq_hom : eq.hom = (q.2.hom.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) := by
        exact (Iso.app_hom (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp q.2 ⟨j.1⟩)) _).trans
          ((congrArg (fun n => n.app (ULift.up (Discrete.mk j.2)))
            (Cat.Hom.toNatIso_hom (Pseudofunctor.StrongTrans.isoApp q.2 ⟨j.1⟩))).trans
            (congrArg (fun n => n.toNatTrans.app (ULift.up (Discrete.mk j.2)))
              (Pseudofunctor.StrongTrans.isoApp_hom q.2 ⟨j.1⟩)))
      have hr_hom : er.hom = (r.2.hom.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) := by
        exact (Iso.app_hom (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r.2 ⟨j.1⟩)) _).trans
          ((congrArg (fun n => n.app (ULift.up (Discrete.mk j.2)))
            (Cat.Hom.toNatIso_hom (Pseudofunctor.StrongTrans.isoApp r.2 ⟨j.1⟩))).trans
            (congrArg (fun n => n.toNatTrans.app (ULift.up (Discrete.mk j.2)))
              (Pseudofunctor.StrongTrans.isoApp_hom r.2 ⟨j.1⟩)))
      have hhom : er.hom = ep.hom ≫ H.map eq.hom := by
        rw [hr_hom, hp_hom, hq_hom]
        exact etaleCompositeSectionPair_snd_app f g hX
          hX' hX''
          V U W p q ⟨j.1⟩ (ULift.up (Discrete.mk j.2))
      have hiso : er = ep ≪≫ H.mapIso eq := Iso.ext hhom
      have hp : ep.inv = β := by
        exact (Iso.app_inv (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp p.2 ⟨k.1⟩)) _).trans
          ((congrArg (fun n => n.app (ULift.up (Discrete.mk k.2)))
            (Cat.Hom.toNatIso_inv (Pseudofunctor.StrongTrans.isoApp p.2 ⟨k.1⟩))).trans
            (congrArg (fun n => n.toNatTrans.app (ULift.up (Discrete.mk k.2)))
              (Pseudofunctor.StrongTrans.isoApp_inv p.2 ⟨k.1⟩)))
      have hq' : eq.inv = (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) := by
        exact (Iso.app_inv (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp q.2 ⟨j.1⟩)) _).trans
          ((congrArg (fun n => n.app (ULift.up (Discrete.mk j.2)))
            (Cat.Hom.toNatIso_inv (Pseudofunctor.StrongTrans.isoApp q.2 ⟨j.1⟩))).trans
            (congrArg (fun n => n.toNatTrans.app (ULift.up (Discrete.mk j.2)))
              (Pseudofunctor.StrongTrans.isoApp_inv q.2 ⟨j.1⟩)))
      have hr : er.inv = γ := by
        exact (Iso.app_inv (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r.2 ⟨j.1⟩)) _).trans
          ((congrArg (fun n => n.app (ULift.up (Discrete.mk j.2)))
            (Cat.Hom.toNatIso_inv (Pseudofunctor.StrongTrans.isoApp r.2 ⟨j.1⟩))).trans
            (congrArg (fun n => n.toNatTrans.app (ULift.up (Discrete.mk j.2)))
              (Pseudofunctor.StrongTrans.isoApp_inv r.2 ⟨j.1⟩)))
      have hrev : (ep ≪≫ H.mapIso eq).inv = er.inv := (congrArg Iso.inv hiso).symm
      have hrev' : (H.mapIso eq).inv ≫ ep.inv = er.inv :=
        (Iso.trans_inv ep (H.mapIso eq)).symm.trans hrev
      rw [Functor.mapIso_inv, hp, hq', hr] at hrev'
      exact hrev'
  let P₁ := (stackFiniteLocallyFree_pullback f F).carrier.val
  let Q₁ := (PresheafOfModules.pushforward₀
    (Pseudofunctor.CoGrothendieck.map f) _).obj F.carrier.val
  have hpq : P₁ = Q₁ := stackFiniteLocallyFree_pullback_carrier_val f F
  let s₁ := stackFiniteLocallyFree_etalePullbackSection f hX
    hX' F V s U p
  have hinner := stackFiniteLocallyFree_etalePullbackSection_apply f hX
    hX' F V s U p k
  have houter := stackFiniteLocallyFree_etalePullbackSection_apply g
    hX' hX''
    (stackFiniteLocallyFree_pullback f F) U s₁ W q j
  have hcomposite := stackFiniteLocallyFree_etalePullbackSection_apply
    (g.vcomp f) hX
    hX'' F V s W r j
  have hmid : HEq (P₁.map q₁.op (s₁.1 k))
      (Q₁.map q₁.op (F.carrier.val.map q₂.op (s.1 l))) := by
    exact Stacks.heq_apply (fun K : PresheafOfModules _ => ↥(K.obj (op (etaleElemToCoGroth U k))))
      (fun K : PresheafOfModules _ => ↥(K.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth W j)))))
      (fun K z => K.map q₁.op z) hpq (by
        set_option backward.isDefEq.respectTransparency false in
          exact heq_of_eq hinner)
  have hcomp : Q₁.map q₁.op (F.carrier.val.map q₂.op (s.1 l)) =
      F.carrier.val.map q₃.op (s.1 l) :=
    (F.carrier.val.map_comp_apply q₂.op
      ((Pseudofunctor.CoGrothendieck.map f).map q₁).op (s.1 l)).symm.trans
        (congrArg (fun (t : (Pseudofunctor.CoGrothendieck.map f).obj
          ((Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j)) ⟶
            etaleElemToCoGroth V l) => F.carrier.val.map t.op (s.1 l)) hq)
  rw [stackFiniteLocallyFree_pullbackCompIso_hom_app]
  apply eq_of_heq
  set_option backward.isDefEq.respectTransparency false in
    exact (heq_of_eq houter).trans (hmid.trans ((heq_of_eq hcomp).trans (heq_of_eq hcomposite).symm))

end HodgeAtoms.Stack
