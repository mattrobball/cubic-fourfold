module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.stack_points_equivalence_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Transport of an integral closed substack along a quasi-inverse pair of
morphisms of stacks in groupoids between stacks over possibly different
bases: the transported substack has the same dimension and its predicate is
the original predicate precomposed with the inverse morphism. -/
@[blueprint "stack_div_anchor_model_retarget_pull_integral"]
theorem stackDivAnchorModelRetargetPullIntegral {B₁ B₂ : Scheme.{u}}
    {S₁ : StackOver B₁} {S₂ : StackOver B₂}
    (hS₂_sep : dmFiniteTypeProperStacks.IsSeparatedStack S₂)
    (hS₂_ft : dmFiniteTypeProperStacks.IsFiniteTypeStack S₂)
    (hS₂_dm : IsDeligneMumford S₂.X)
    (Φ : StackInGroupoids.Hom S₁.X S₂.X) (Ψ : StackInGroupoids.Hom S₂.X S₁.X)
    (ηΦΨ : Pseudofunctor.StrongTrans.Modification
      (Φ.vcomp Ψ) (Pseudofunctor.StrongTrans.id _))
    (ηΨΦ : Pseudofunctor.StrongTrans.Modification
      (Ψ.vcomp Φ) (Pseudofunctor.StrongTrans.id _))
    (D₁ : IntegralClosedSubstack S₁) :
    ∃ D₂ : IntegralClosedSubstack S₂,
      D₂.dimension = D₁.dimension ∧
      ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : S₂.X.toSchPseudofunctor.obj T),
        D₂.W.objects.prop T s ↔ D₁.W.objects.prop T ((Ψ.app T).toFunctor.obj s) := by
  classical
  let W₂ : ClosedSubstack S₂.X := D₁.W.inverseImage Ψ
  haveI : W₂.objects.IsClosedUnderMapObj := W₂.isClosedUnderMapObj
  haveI : D₁.W.objects.IsClosedUnderMapObj := D₁.W.isClosedUnderMapObj
  have hW₂ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (s : S₂.X.toSchPseudofunctor.obj T),
      W₂.objects.prop T s ↔ D₁.W.objects.prop T ((Ψ.app T).toFunctor.obj s) :=
    fun T s => D₁.W.mem_inverseImage_iff Ψ T s
  have hEquivOfMod : ∀ {X Y : StackInGroupoids.{u}} (F : StackInGroupoids.Hom X Y)
      (G : StackInGroupoids.Hom Y X)
      (ηFG : Pseudofunctor.StrongTrans.Modification (F.vcomp G)
        (Pseudofunctor.StrongTrans.id _))
      (ηGF : Pseudofunctor.StrongTrans.Modification (G.vcomp F)
        (Pseudofunctor.StrongTrans.id _)) (T : Scheme.{u}),
      (F.app (.mk (op T))).toFunctor.IsEquivalence := by
    intro X Y F G ηFG ηGF T
    let natIsoFG : (F.app (.mk (op T))).toFunctor ⋙ (G.app (.mk (op T))).toFunctor ≅
        𝟭 (X.toSchPseudofunctor.obj (.mk (op T))) :=
      NatIso.ofComponents
        (fun x => @asIso _ _ _ _ ((ηFG.app (.mk (op T))).toNatTrans.app x)
          (IsGroupoid.all_isIso _))
        (fun {x y} f => (ηFG.app (.mk (op T))).toNatTrans.naturality f)
    let natIsoGF : (G.app (.mk (op T))).toFunctor ⋙ (F.app (.mk (op T))).toFunctor ≅
        𝟭 (Y.toSchPseudofunctor.obj (.mk (op T))) :=
      NatIso.ofComponents
        (fun y => @asIso _ _ _ _ ((ηGF.app (.mk (op T))).toNatTrans.app y)
          (IsGroupoid.all_isIso _))
        (fun {x y} f => (ηGF.app (.mk (op T))).toNatTrans.naturality f)
    exact Functor.IsEquivalence.mk' (G.app (.mk (op T))).toFunctor natIsoFG.symm natIsoGF
  have hΦfw : Φ.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ).mpr
      (fun T => hEquivOfMod Φ Ψ ηΦΨ ηΨΦ T)
  have hΨfw : Ψ.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff Ψ).mpr
      (fun T => hEquivOfMod Ψ Φ ηΨΦ ηΦΨ T)
  have hΦmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : D₁.W.toStack.toSchPseudofunctor.obj T),
      W₂.objects.prop T
        (((Pseudofunctor.StrongTrans.vcomp D₁.W.objects.ι Φ).app T).toFunctor.obj w) := by
    intro T w
    rw [hW₂]
    haveI : IsIso ((ηΦΨ.app T).toNatTrans.app w.1) := IsGroupoid.all_isIso _
    exact @ObjectProperty.prop_of_iso _ _ (D₁.W.objects.prop T)
      (D₁.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T) _ _
      (asIso ((ηΦΨ.app T).toNatTrans.app w.1)).symm w.2
  have hΨmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : W₂.toStack.toSchPseudofunctor.obj T),
      D₁.W.objects.prop T
        (((Pseudofunctor.StrongTrans.vcomp W₂.objects.ι Ψ).app T).toFunctor.obj w) := by
    intro T w
    exact (hW₂ T w.1).mp w.2
  let ΦW : StackInGroupoids.Hom D₁.W.toStack W₂.toStack :=
    W₂.lift (Pseudofunctor.StrongTrans.vcomp D₁.W.objects.ι Φ) hΦmem
  let ΨW : StackInGroupoids.Hom W₂.toStack D₁.W.toStack :=
    D₁.W.lift (Pseudofunctor.StrongTrans.vcomp W₂.objects.ι Ψ) hΨmem
  have hΨWfw : ΨW.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    haveI hΨeq : (Ψ.app (.mk (op T))).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff Ψ).mp hΨfw T
    have hcompΨ : Pseudofunctor.StrongTrans.vcomp ΨW D₁.W.objects.ι =
        Pseudofunctor.StrongTrans.vcomp W₂.objects.ι Ψ :=
      D₁.W.lift_comp_inclusion _ _
    have hfunΨ : (ΨW.app (.mk (op T))).toFunctor ⋙
        (D₁.W.objects.prop (.mk (op T))).ι =
        ((Pseudofunctor.StrongTrans.vcomp W₂.objects.ι Ψ).app (.mk (op T))).toFunctor :=
      congrArg (fun θ => (θ.app (.mk (op T))).toFunctor) hcompΨ
    haveI : ((Pseudofunctor.StrongTrans.vcomp W₂.objects.ι Ψ).app
        (.mk (op T))).toFunctor.Full := by
      haveI := (ObjectProperty.fullyFaithfulι (W₂.objects.prop (.mk (op T)))).full
      show ((W₂.objects.prop (.mk (op T))).ι ⋙
        (Ψ.app (.mk (op T))).toFunctor).Full
      infer_instance
    haveI : ((Pseudofunctor.StrongTrans.vcomp W₂.objects.ι Ψ).app
        (.mk (op T))).toFunctor.Faithful := by
      haveI := (ObjectProperty.fullyFaithfulι (W₂.objects.prop (.mk (op T)))).faithful
      show ((W₂.objects.prop (.mk (op T))).ι ⋙
        (Ψ.app (.mk (op T))).toFunctor).Faithful
      infer_instance
    haveI : (D₁.W.objects.prop (.mk (op T))).ι.Faithful :=
      (ObjectProperty.fullyFaithfulι (D₁.W.objects.prop (.mk (op T)))).faithful
    haveI hFFvcomp : ((Pseudofunctor.StrongTrans.vcomp W₂.objects.ι Ψ).app
        (.mk (op T))).toFunctor.FullyFaithful :=
      Functor.FullyFaithful.ofFullyFaithful _
    haveI hFFΨ : (ΨW.app (.mk (op T))).toFunctor.FullyFaithful := by
      apply Functor.FullyFaithful.ofCompFaithful
        (G := (D₁.W.objects.prop (.mk (op T))).ι)
      exact hfunΨ.symm ▸ hFFvcomp
    haveI : (ΨW.app (.mk (op T))).toFunctor.EssSurj := by
      refine ⟨fun z => ?_⟩
      let w : W₂.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
        ⟨(Φ.app (.mk (op T))).toFunctor.obj z.obj, hΦmem _ ⟨z.obj, z.property⟩⟩
      refine ⟨w, ⟨?_⟩⟩
      have eamb : (D₁.W.objects.prop (.mk (op T))).ι.obj
          ((ΨW.app (.mk (op T))).toFunctor.obj w) ≅
          (D₁.W.objects.prop (.mk (op T))).ι.obj z := by
        have hobj : (D₁.W.objects.prop (.mk (op T))).ι.obj
            ((ΨW.app (.mk (op T))).toFunctor.obj w) =
            (Ψ.app (.mk (op T))).toFunctor.obj
              ((Φ.app (.mk (op T))).toFunctor.obj z.obj) :=
          congrFun (congrArg Functor.obj hfunΨ) w
        rw [hobj]
        exact @asIso _ _ _ _ ((ηΦΨ.app (.mk (op T))).toNatTrans.app z.obj)
          (IsGroupoid.all_isIso _)
      exact (ObjectProperty.fullyFaithfulι _).preimageIso eamb
    haveI := hFFΨ.full
    haveI := hFFΨ.faithful
    exact {}
  have hΦWfw : ΦW.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    haveI hΦeq : (Φ.app (.mk (op T))).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ).mp hΦfw T
    have hcompΦ : Pseudofunctor.StrongTrans.vcomp ΦW W₂.objects.ι =
        Pseudofunctor.StrongTrans.vcomp D₁.W.objects.ι Φ :=
      W₂.lift_comp_inclusion _ _
    have hfunΦ : (ΦW.app (.mk (op T))).toFunctor ⋙
        (W₂.objects.prop (.mk (op T))).ι =
        ((Pseudofunctor.StrongTrans.vcomp D₁.W.objects.ι Φ).app (.mk (op T))).toFunctor :=
      congrArg (fun θ => (θ.app (.mk (op T))).toFunctor) hcompΦ
    haveI : ((Pseudofunctor.StrongTrans.vcomp D₁.W.objects.ι Φ).app
        (.mk (op T))).toFunctor.Full := by
      haveI := (ObjectProperty.fullyFaithfulι (D₁.W.objects.prop (.mk (op T)))).full
      show ((D₁.W.objects.prop (.mk (op T))).ι ⋙
        (Φ.app (.mk (op T))).toFunctor).Full
      infer_instance
    haveI : ((Pseudofunctor.StrongTrans.vcomp D₁.W.objects.ι Φ).app
        (.mk (op T))).toFunctor.Faithful := by
      haveI := (ObjectProperty.fullyFaithfulι (D₁.W.objects.prop (.mk (op T)))).faithful
      show ((D₁.W.objects.prop (.mk (op T))).ι ⋙
        (Φ.app (.mk (op T))).toFunctor).Faithful
      infer_instance
    haveI : (W₂.objects.prop (.mk (op T))).ι.Faithful :=
      (ObjectProperty.fullyFaithfulι (W₂.objects.prop (.mk (op T)))).faithful
    haveI hFFΦ : ((Pseudofunctor.StrongTrans.vcomp D₁.W.objects.ι Φ).app
        (.mk (op T))).toFunctor.FullyFaithful :=
      Functor.FullyFaithful.ofFullyFaithful _
    haveI hFFΦW : (ΦW.app (.mk (op T))).toFunctor.FullyFaithful := by
      apply Functor.FullyFaithful.ofCompFaithful
        (G := (W₂.objects.prop (.mk (op T))).ι)
      exact hfunΦ.symm ▸ hFFΦ
    haveI : (ΦW.app (.mk (op T))).toFunctor.EssSurj := by
      refine ⟨fun z => ?_⟩
      let w : D₁.W.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
        ⟨(Ψ.app (.mk (op T))).toFunctor.obj z.obj, hΨmem _ ⟨z.obj, z.property⟩⟩
      refine ⟨w, ⟨?_⟩⟩
      have eamb : (W₂.objects.prop (.mk (op T))).ι.obj
          ((ΦW.app (.mk (op T))).toFunctor.obj w) ≅
          (W₂.objects.prop (.mk (op T))).ι.obj z := by
        have hobj : (W₂.objects.prop (.mk (op T))).ι.obj
            ((ΦW.app (.mk (op T))).toFunctor.obj w) =
            (Φ.app (.mk (op T))).toFunctor.obj
              ((Ψ.app (.mk (op T))).toFunctor.obj z.obj) :=
          congrFun (congrArg Functor.obj hfunΦ) w
        rw [hobj]
        exact @asIso _ _ _ _ ((ηΨΦ.app (.mk (op T))).toNatTrans.app z.obj)
          (IsGroupoid.all_isIso _)
      exact (ObjectProperty.fullyFaithfulι _).preimageIso eamb
    haveI := hFFΦW.full
    haveI := hFFΦW.faithful
    exact {}
  have hIdEt : ∀ S : Scheme.{u}, HoldsViaSome @Etale (𝟙 (yoneda.obj S)) := fun S =>
    ⟨⟨S, 𝟙 _, Spaces.EtaleAtlas.of_isIso _⟩, by simpa using (inferInstance : Etale (𝟙 S))⟩
  have hIdSurj : ∀ S : Scheme.{u}, HoldsViaSome @Surjective (𝟙 (yoneda.obj S)) := fun S =>
    ⟨⟨S, 𝟙 _, Spaces.EtaleAtlas.of_isIso _⟩, by simpa using (inferInstance : Surjective (𝟙 S))⟩
  have hΦWEt : IsRepresentableWith (HoldsViaSome @Etale) ΦW :=
    IsRepresentableWith.of_fiberwiseEquiv ΦW hΦWfw _ hIdEt
  have hΦWSurj : IsRepresentableWith (HoldsViaSome @Surjective) ΦW :=
    IsRepresentableWith.of_fiberwiseEquiv ΦW hΦWfw _ hIdSurj
  have hΨWEt : IsRepresentableWith (HoldsViaSome @Etale) ΨW :=
    IsRepresentableWith.of_fiberwiseEquiv ΨW hΨWfw _ hIdEt
  have hΨWSurj : IsRepresentableWith (HoldsViaSome @Surjective) ΨW :=
    IsRepresentableWith.of_fiberwiseEquiv ΨW hΨWfw _ hIdSurj
  have hfunΨW : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (ΨW.app T).toFunctor ⋙
      (D₁.W.objects.prop T).ι =
      ((Pseudofunctor.StrongTrans.vcomp W₂.objects.ι Ψ).app T).toFunctor :=
by
    intro T
    have hcomp : Pseudofunctor.StrongTrans.vcomp ΨW D₁.W.objects.ι =
        Pseudofunctor.StrongTrans.vcomp W₂.objects.ι Ψ :=
      D₁.W.lift_comp_inclusion _ _
    exact congrArg (fun θ => (θ.app T).toFunctor) hcomp
  have hfunΦW : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (ΦW.app T).toFunctor ⋙
      (W₂.objects.prop T).ι =
      ((Pseudofunctor.StrongTrans.vcomp D₁.W.objects.ι Φ).app T).toFunctor :=
by
    intro T
    have hcomp : Pseudofunctor.StrongTrans.vcomp ΦW W₂.objects.ι =
        Pseudofunctor.StrongTrans.vcomp D₁.W.objects.ι Φ :=
      W₂.lift_comp_inclusion _ _
    exact congrArg (fun θ => (θ.app T).toFunctor) hcomp
  have pointIsoW₂ : ∀ (S : Scheme.{u})
      (x : W₂.toStack.toSchPseudofunctor.obj (.mk (op S))),
      (W₂.toStack.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj
          ((ΦW.app (.mk (op S))).toFunctor.obj
            ((ΨW.app (.mk (op S))).toFunctor.obj x)) ≅
        (W₂.toStack.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj x := by
    intro S x
    have eamb : (W₂.objects.prop (.mk (op S))).ι.obj
        ((ΦW.app (.mk (op S))).toFunctor.obj
          ((ΨW.app (.mk (op S))).toFunctor.obj x)) ≅
        (W₂.objects.prop (.mk (op S))).ι.obj x := by
      have hobj : (W₂.objects.prop (.mk (op S))).ι.obj
          ((ΦW.app (.mk (op S))).toFunctor.obj
            ((ΨW.app (.mk (op S))).toFunctor.obj x)) =
          (Φ.app (.mk (op S))).toFunctor.obj
            ((Ψ.app (.mk (op S))).toFunctor.obj x.obj) :=
        calc (W₂.objects.prop (.mk (op S))).ι.obj
              ((ΦW.app (.mk (op S))).toFunctor.obj
                ((ΨW.app (.mk (op S))).toFunctor.obj x))
            = (Φ.app (.mk (op S))).toFunctor.obj
                ((D₁.W.objects.prop (.mk (op S))).ι.obj
                  ((ΨW.app (.mk (op S))).toFunctor.obj x)) :=
              congrFun (congrArg Functor.obj (hfunΦW _)) _
          _ = (Φ.app (.mk (op S))).toFunctor.obj
                ((Ψ.app (.mk (op S))).toFunctor.obj x.obj) :=
              congrArg _ (congrFun (congrArg Functor.obj (hfunΨW _)) x)
      rw [hobj]
      exact @asIso _ _ _ _ ((ηΨΦ.app (.mk (op S))).toNatTrans.app x.obj)
        (IsGroupoid.all_isIso _)
    let e0 := (ObjectProperty.fullyFaithfulι _).preimageIso eamb
    exact ((Cat.Hom.toNatIso
        (W₂.toStack.toSchPseudofunctor.mapId (.mk (op S)))).app _ ≪≫ e0) ≪≫
      ((Cat.Hom.toNatIso
        (W₂.toStack.toSchPseudofunctor.mapId (.mk (op S)))).app _).symm
  have pointIsoW₁ : ∀ (S : Scheme.{u})
      (x : D₁.W.toStack.toSchPseudofunctor.obj (.mk (op S))),
      (D₁.W.toStack.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj
          ((ΨW.app (.mk (op S))).toFunctor.obj
            ((ΦW.app (.mk (op S))).toFunctor.obj x)) ≅
        (D₁.W.toStack.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj x := by
    intro S x
    have eamb : (D₁.W.objects.prop (.mk (op S))).ι.obj
        ((ΨW.app (.mk (op S))).toFunctor.obj
          ((ΦW.app (.mk (op S))).toFunctor.obj x)) ≅
        (D₁.W.objects.prop (.mk (op S))).ι.obj x := by
      have hobj : (D₁.W.objects.prop (.mk (op S))).ι.obj
          ((ΨW.app (.mk (op S))).toFunctor.obj
            ((ΦW.app (.mk (op S))).toFunctor.obj x)) =
          (Ψ.app (.mk (op S))).toFunctor.obj
            ((Φ.app (.mk (op S))).toFunctor.obj x.obj) :=
        calc (D₁.W.objects.prop (.mk (op S))).ι.obj
              ((ΨW.app (.mk (op S))).toFunctor.obj
                ((ΦW.app (.mk (op S))).toFunctor.obj x))
            = (Ψ.app (.mk (op S))).toFunctor.obj
                ((W₂.objects.prop (.mk (op S))).ι.obj
                  ((ΦW.app (.mk (op S))).toFunctor.obj x)) :=
              congrFun (congrArg Functor.obj (hfunΨW _)) _
          _ = (Ψ.app (.mk (op S))).toFunctor.obj
                ((Φ.app (.mk (op S))).toFunctor.obj x.obj) :=
              congrArg _ (congrFun (congrArg Functor.obj (hfunΦW _)) x)
      rw [hobj]
      exact @asIso _ _ _ _ ((ηΦΨ.app (.mk (op S))).toNatTrans.app x.obj)
        (IsGroupoid.all_isIso _)
    let e0 := (ObjectProperty.fullyFaithfulι _).preimageIso eamb
    exact ((Cat.Hom.toNatIso
        (D₁.W.toStack.toSchPseudofunctor.mapId (.mk (op S)))).app _ ≪≫ e0) ≪≫
      ((Cat.Hom.toNatIso
        (D₁.W.toStack.toSchPseudofunctor.mapId (.mk (op S)))).app _).symm
  have hcont : ∀ {Z W : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Z W),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z)
        (dmFiniteTypeProperStacks.pointsTopology W) (stackPointsMap f) := by
    intro Z W f
    obtain ⟨f', hf', hfield⟩ := stackPoints_map_continuous f
    have hEq : f' = stackPointsMap f := by
      funext y
      refine Quot.ind (β := fun y' => f' y' = stackPointsMap f y') ?_ y
      intro a
      exact (hfield a).trans (stackPointsMap_mk f a.S a.isSpecOfField a.x).symm
    rw [← hEq]
    exact hf'
  have left_inv : Function.LeftInverse (stackPointsMap ΦW) (stackPointsMap ΨW) := by
    intro y
    refine Quot.ind (β := fun y' =>
      stackPointsMap ΦW (stackPointsMap ΨW y') = y') ?_ y
    intro a
    rw [stackPointsMap_mk ΨW a.S a.isSpecOfField a.x]
    rw [stackPointsMap_mk ΦW a.S a.isSpecOfField
      ((ΨW.app (.mk (op a.S))).toFunctor.obj a.x)]
    exact Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨pointIsoW₂ a.S a.x⟩⟩
  have right_inv : Function.RightInverse (stackPointsMap ΦW) (stackPointsMap ΨW) := by
    intro y
    refine Quot.ind (β := fun y' =>
      stackPointsMap ΨW (stackPointsMap ΦW y') = y') ?_ y
    intro a
    rw [stackPointsMap_mk ΦW a.S a.isSpecOfField a.x]
    rw [stackPointsMap_mk ΨW a.S a.isSpecOfField
      ((ΦW.app (.mk (op a.S))).toFunctor.obj a.x)]
    exact Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨pointIsoW₁ a.S a.x⟩⟩
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W₂.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W₂.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points D₁.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D₁.W.toStack
  let eHomeo : dmFiniteTypeProperStacks.points W₂.toStack ≃ₜ
      dmFiniteTypeProperStacks.points D₁.W.toStack :=
    { toEquiv := ⟨stackPointsMap ΨW, stackPointsMap ΦW, left_inv, right_inv⟩
      continuous_toFun := hcont ΨW
      continuous_invFun := hcont ΦW }
  have hIrr : (letI : TopologicalSpace (dmFiniteTypeProperStacks.points W₂.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W₂.toStack;
      IrreducibleSpace (dmFiniteTypeProperStacks.points W₂.toStack)) :=
    eHomeo.irreducibleSpace_iff.mpr D₁.irreducible
  refine ⟨{ isSeparated := hS₂_sep
            isFiniteType := hS₂_ft
            isDeligneMumford := hS₂_dm
            W := W₂
            irreducible := hIrr
            etaleAtlas_exists := ?_
            etaleAtlases_reduced := ?_
            dimension := D₁.dimension
            dimension_eq_atlas := ?_ }, rfl, ?_⟩
  · obtain ⟨U, p, hpE, hpS⟩ := D₁.etaleAtlas_exists
    exact ⟨U, p.vcomp ΦW, compositionRepresentableEtale p ΦW hpE hΦWEt,
      compositionRepresentableSurjective p ΦW hpE hpS hΦWSurj⟩
  · intro U q hqE hqS
    exact D₁.etaleAtlases_reduced U (q.vcomp ΨW)
      (compositionRepresentableEtale q ΨW hqE hΨWEt)
      (compositionRepresentableSurjective q ΨW hqE hqS hΨWSurj)
  · intro U q hqE hqS
    exact D₁.dimension_eq_atlas U (q.vcomp ΨW)
      (compositionRepresentableEtale q ΨW hqE hΨWEt)
      (compositionRepresentableSurjective q ΨW hqE hqS hΨWSurj)
  · intro T s
    exact hW₂ T s

end HodgeAtoms.Stack
