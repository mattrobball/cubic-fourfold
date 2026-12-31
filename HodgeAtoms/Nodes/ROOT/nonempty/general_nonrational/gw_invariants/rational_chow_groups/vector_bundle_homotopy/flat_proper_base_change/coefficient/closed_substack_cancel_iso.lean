module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Cancellation for the inclusion of a closed substack at the level of strong
transformations: if two morphisms into a closed substack `W` become isomorphic
as strong transformations after composing with the inclusion of `W`, then they
are isomorphic as strong transformations. The fibre inclusion is fully faithful
(`ClosedSubstack.objects`), so fibrewise isomorphisms descend, and naturality
descends by faithfulness. Step of `atlas_zpart_jf_length_one`. -/
noncomputable def iso_of_vcomp_inclusion_iso {B : Scheme.{u}} {G : StackInGroupoids.{u}}
    {Y : StackOver B} (W : ClosedSubstack Y.X) {φ ψ : StackInGroupoids.Hom G W.toStack}
    (e : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (φ.vcomp (W.inclusionOver Y).left) (ψ.vcomp (W.inclusionOver Y).left)) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory φ ψ := by
  refine Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (NatIso.ofComponents (fun x =>
      (W.objects.prop a).fullyFaithfulι.preimageIso
        (@asIso _ _ _ _ ((e.hom.as.app a).toNatTrans.app x)
          ((Y.X.isGroupoid (Opposite.unop a.as)).all_isIso _)))
      (fun {x y} f => by
        apply (W.objects.prop a).fullyFaithfulι.map_injective
        exact (e.hom.as.app a).toNatTrans.naturality f))) (fun f => ?_)
  rename_i aa bb
  ext x
  apply (W.objects.prop bb).fullyFaithfulι.map_injective
  have hnat := congrFun (congrArg (fun α => α.toNatTrans.app) (e.hom.as.naturality f)) x
  have hψ : ((ψ.vcomp (W.inclusionOver Y).left).naturality f).hom.toNatTrans.app x =
      ((W.inclusionOver Y).left.app bb).toFunctor.map
          ((ψ.naturality f).hom.toNatTrans.app x) ≫
        (((W.inclusionOver Y).left).naturality f).hom.toNatTrans.app
          ((ψ.app aa).toFunctor.obj x) := by
    change (𝟙 _ ≫ ((W.inclusionOver Y).left.app bb).toFunctor.map
        ((ψ.naturality f).hom.toNatTrans.app x) ≫ 𝟙 _ ≫
      (((W.inclusionOver Y).left).naturality f).hom.toNatTrans.app
        ((ψ.app aa).toFunctor.obj x) ≫ 𝟙 _) = _
    simp only [Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)
  have hφ : ((φ.vcomp (W.inclusionOver Y).left).naturality f).hom.toNatTrans.app x =
      ((W.inclusionOver Y).left.app bb).toFunctor.map
          ((φ.naturality f).hom.toNatTrans.app x) ≫
        (((W.inclusionOver Y).left).naturality f).hom.toNatTrans.app
          ((φ.app aa).toFunctor.obj x) := by
    change (𝟙 _ ≫ ((W.inclusionOver Y).left.app bb).toFunctor.map
        ((φ.naturality f).hom.toNatTrans.app x) ≫ 𝟙 _ ≫
      (((W.inclusionOver Y).left).naturality f).hom.toNatTrans.app
        ((φ.app aa).toFunctor.obj x) ≫ 𝟙 _) = _
    simp only [Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)
  have hnat2 : (e.hom.as.app bb).toNatTrans.app
        ((G.toSchPseudofunctor.map f).toFunctor.obj x) ≫
        ((ψ.vcomp (W.inclusionOver Y).left).naturality f).hom.toNatTrans.app x =
      ((φ.vcomp (W.inclusionOver Y).left).naturality f).hom.toNatTrans.app x ≫
        (Y.toOver.left.toSchPseudofunctor.map f).toFunctor.map
          ((e.hom.as.app aa).toNatTrans.app x) := hnat
  rw [hψ, hφ] at hnat2
  have hincl := ((W.inclusionOver Y).left.naturality f).hom.toNatTrans.naturality
    ((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
      (W.objects.prop aa).fullyFaithfulι.preimageIso
        (@asIso _ _ _ _ ((e.hom.as.app aa).toNatTrans.app y)
          ((Y.X.isGroupoid (Opposite.unop aa.as)).all_isIso _)))
      (fun {y' z} g => by
        apply (W.objects.prop aa).fullyFaithfulι.map_injective
        exact (e.hom.as.app aa).toNatTrans.naturality g))).hom.toNatTrans.app x)
  have hincl2 : (W.objects.prop bb).ι.map
        ((W.toStack.toSchPseudofunctor.map f).toFunctor.map
          ((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
            (W.objects.prop aa).fullyFaithfulι.preimageIso
              (@asIso _ _ _ _ ((e.hom.as.app aa).toNatTrans.app y)
                ((Y.X.isGroupoid (Opposite.unop aa.as)).all_isIso _)))
            (fun {y' z} g => by
              apply (W.objects.prop aa).fullyFaithfulι.map_injective
              exact (e.hom.as.app aa).toNatTrans.naturality g))).hom.toNatTrans.app x)) ≫
        (((W.inclusionOver Y).left).naturality f).hom.toNatTrans.app
          ((ψ.app aa).toFunctor.obj x) =
      (((W.inclusionOver Y).left).naturality f).hom.toNatTrans.app
          ((φ.app aa).toFunctor.obj x) ≫
        (Y.toOver.left.toSchPseudofunctor.map f).toFunctor.map
          ((W.objects.prop aa).ι.map
            ((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
              (W.objects.prop aa).fullyFaithfulι.preimageIso
                (@asIso _ _ _ _ ((e.hom.as.app aa).toNatTrans.app y)
                  ((Y.X.isGroupoid (Opposite.unop aa.as)).all_isIso _)))
              (fun {y' z} g => by
                apply (W.objects.prop aa).fullyFaithfulι.map_injective
                exact (e.hom.as.app aa).toNatTrans.naturality g))).hom.toNatTrans.app x)) :=
    hincl
  apply (cancel_mono (((W.inclusionOver Y).left.naturality f).hom.toNatTrans.app
    ((ψ.app aa).toFunctor.obj x))).mp
  change (W.objects.prop bb).ι.map
      (((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
          (W.objects.prop bb).fullyFaithfulι.preimageIso
            (@asIso _ _ _ _ ((e.hom.as.app bb).toNatTrans.app y)
              ((Y.X.isGroupoid (Opposite.unop bb.as)).all_isIso _)))
          (fun {y' z} g => by
            apply (W.objects.prop bb).fullyFaithfulι.map_injective
            exact (e.hom.as.app bb).toNatTrans.naturality g))).hom.toNatTrans.app
        ((G.toSchPseudofunctor.map f).toFunctor.obj x)) ≫
        (ψ.naturality f).hom.toNatTrans.app x) ≫
      (((W.inclusionOver Y).left).naturality f).hom.toNatTrans.app
        ((ψ.app aa).toFunctor.obj x) =
    (W.objects.prop bb).ι.map
      ((φ.naturality f).hom.toNatTrans.app x ≫
        (W.toStack.toSchPseudofunctor.map f).toFunctor.map
          ((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
            (W.objects.prop aa).fullyFaithfulι.preimageIso
              (@asIso _ _ _ _ ((e.hom.as.app aa).toNatTrans.app y)
                ((Y.X.isGroupoid (Opposite.unop aa.as)).all_isIso _)))
            (fun {y' z} g => by
              apply (W.objects.prop aa).fullyFaithfulι.map_injective
              exact (e.hom.as.app aa).toNatTrans.naturality g))).hom.toNatTrans.app x)) ≫
      (((W.inclusionOver Y).left).naturality f).hom.toNatTrans.app
        ((ψ.app aa).toFunctor.obj x)
  have hL : (W.objects.prop bb).ι.map
      (((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
          (W.objects.prop bb).fullyFaithfulι.preimageIso
            (@asIso _ _ _ _ ((e.hom.as.app bb).toNatTrans.app y)
              ((Y.X.isGroupoid (Opposite.unop bb.as)).all_isIso _)))
          (fun {y' z} g => by
            apply (W.objects.prop bb).fullyFaithfulι.map_injective
            exact (e.hom.as.app bb).toNatTrans.naturality g))).hom.toNatTrans.app
        ((G.toSchPseudofunctor.map f).toFunctor.obj x)) ≫
        (ψ.naturality f).hom.toNatTrans.app x) =
      (W.objects.prop bb).ι.map
        ((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
            (W.objects.prop bb).fullyFaithfulι.preimageIso
              (@asIso _ _ _ _ ((e.hom.as.app bb).toNatTrans.app y)
                ((Y.X.isGroupoid (Opposite.unop bb.as)).all_isIso _)))
            (fun {y' z} g => by
              apply (W.objects.prop bb).fullyFaithfulι.map_injective
              exact (e.hom.as.app bb).toNatTrans.naturality g))).hom.toNatTrans.app
          ((G.toSchPseudofunctor.map f).toFunctor.obj x)) ≫
        (W.objects.prop bb).ι.map ((ψ.naturality f).hom.toNatTrans.app x) :=
    Functor.map_comp _ _ _
  have hR : (W.objects.prop bb).ι.map
      ((φ.naturality f).hom.toNatTrans.app x ≫
        (W.toStack.toSchPseudofunctor.map f).toFunctor.map
          ((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
            (W.objects.prop aa).fullyFaithfulι.preimageIso
              (@asIso _ _ _ _ ((e.hom.as.app aa).toNatTrans.app y)
                ((Y.X.isGroupoid (Opposite.unop aa.as)).all_isIso _)))
            (fun {y' z} g => by
              apply (W.objects.prop aa).fullyFaithfulι.map_injective
              exact (e.hom.as.app aa).toNatTrans.naturality g))).hom.toNatTrans.app x)) =
      (W.objects.prop bb).ι.map ((φ.naturality f).hom.toNatTrans.app x) ≫
        (W.objects.prop bb).ι.map
          ((W.toStack.toSchPseudofunctor.map f).toFunctor.map
            ((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
              (W.objects.prop aa).fullyFaithfulι.preimageIso
                (@asIso _ _ _ _ ((e.hom.as.app aa).toNatTrans.app y)
                  ((Y.X.isGroupoid (Opposite.unop aa.as)).all_isIso _)))
              (fun {y' z} g => by
                apply (W.objects.prop aa).fullyFaithfulι.map_injective
                exact (e.hom.as.app aa).toNatTrans.naturality g))).hom.toNatTrans.app x)) :=
    Functor.map_comp _ _ _
  rw [hL, hR]
  have hγb : (W.objects.prop bb).ι.map
      ((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
          (W.objects.prop bb).fullyFaithfulι.preimageIso
            (@asIso _ _ _ _ ((e.hom.as.app bb).toNatTrans.app y)
              ((Y.X.isGroupoid (Opposite.unop bb.as)).all_isIso _)))
          (fun {y' z} g => by
            apply (W.objects.prop bb).fullyFaithfulι.map_injective
            exact (e.hom.as.app bb).toNatTrans.naturality g))).hom.toNatTrans.app
        ((G.toSchPseudofunctor.map f).toFunctor.obj x)) =
      (e.hom.as.app bb).toNatTrans.app ((G.toSchPseudofunctor.map f).toFunctor.obj x) := by
    exact (W.objects.prop bb).fullyFaithfulι.map_preimage _
  rw [hγb]
  have hγa : (W.objects.prop aa).ι.map
      ((Cat.Hom.isoMk (NatIso.ofComponents (fun y =>
          (W.objects.prop aa).fullyFaithfulι.preimageIso
            (@asIso _ _ _ _ ((e.hom.as.app aa).toNatTrans.app y)
              ((Y.X.isGroupoid (Opposite.unop aa.as)).all_isIso _)))
          (fun {y' z} g => by
            apply (W.objects.prop aa).fullyFaithfulι.map_injective
            exact (e.hom.as.app aa).toNatTrans.naturality g))).hom.toNatTrans.app x) =
      (e.hom.as.app aa).toNatTrans.app x := by
    exact (W.objects.prop aa).fullyFaithfulι.map_preimage _
  refine (Category.assoc _ _ _).trans (hnat2.trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  rw [← hγa]
  exact (congrArg (fun t => (W.objects.prop bb).ι.map
    ((φ.naturality f).hom.toNatTrans.app x) ≫ t) hincl2.symm).trans
    (Category.assoc _ _ _).symm

/-- Nonempty form of `iso_of_vcomp_inclusion_iso`. -/
theorem nonempty_iso_of_vcomp_inclusion_iso {B : Scheme.{u}} {G : StackInGroupoids.{u}}
    {Y : StackOver B} (W : ClosedSubstack Y.X) {φ ψ : StackInGroupoids.Hom G W.toStack}
    (h : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (φ.vcomp (W.inclusionOver Y).left) (ψ.vcomp (W.inclusionOver Y).left))) :
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory φ ψ) :=
  ⟨iso_of_vcomp_inclusion_iso W h.some⟩

/-- The fibre components of `iso_of_vcomp_inclusion_iso` map under the
inclusion to the components of the given isomorphism. -/
theorem iso_of_vcomp_inclusion_iso_map_app {B : Scheme.{u}} {G : StackInGroupoids.{u}}
    {Y : StackOver B} (W : ClosedSubstack Y.X) {φ ψ : StackInGroupoids.Hom G W.toStack}
    (e : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (φ.vcomp (W.inclusionOver Y).left) (ψ.vcomp (W.inclusionOver Y).left))
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (G.toSchPseudofunctor.obj b)) :
    (W.objects.prop b).ι.map
        (((iso_of_vcomp_inclusion_iso W e).hom.as.app b).toNatTrans.app k) =
      ((e.hom.as.app b).toNatTrans.app k) :=
  (W.objects.prop b).fullyFaithfulι.map_preimage _

end HodgeAtoms.Stack
