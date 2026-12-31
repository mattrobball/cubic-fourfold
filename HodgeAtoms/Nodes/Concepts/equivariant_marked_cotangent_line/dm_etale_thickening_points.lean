module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.Topologies.EtaleDescentIntegral
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- Two sections of an algebraic space étale over a scheme `T` which agree after a surjective
morphism to `T` from another scheme are equal. -/
private theorem etaleSpace_sections_eq_of_surjective {R : SchemePresheaf.{u}}
    (hR : IsAlgebraicSpace R) {T T0 : Scheme.{u}} (q : R ⟶ yoneda.obj T)
    (π : EtalePresentation R) (hπ : Etale (yoneda.preimage (π.a ≫ q)))
    (j : T0 ⟶ T) [Surjective j] (s₁ s₂ : yoneda.obj T ⟶ R)
    (h₁ : s₁ ≫ q = 𝟙 _) (h₂ : s₂ ≫ q = 𝟙 _)
    (h : yoneda.map j ≫ s₁ = yoneda.map j ≫ s₂) : s₁ = s₂ := by
  have ha := π.isEtaleAtlas
  have rep := ha.relativelyRepresentable
  -- lift the first section, then the second, along the étale presentation
  let p₁ : rep.pullback s₁ ⟶ T := rep.snd s₁
  let r₁ : rep.pullback s₁ ⟶ π.U := yoneda.preimage (rep.fst s₁)
  have hr₁ : yoneda.map r₁ ≫ π.a = yoneda.map p₁ ≫ s₁ := by
    simp only [r₁, p₁, Functor.map_preimage]
    exact (rep.isPullback s₁).w
  have hp₁e : Etale p₁ := ha.etale.property_snd s₁
  have hp₁s : Surjective p₁ := ha.surjective.property_snd s₁
  let g₂ : yoneda.obj (rep.pullback s₁) ⟶ R := yoneda.map p₁ ≫ s₂
  let p₂ : rep.pullback g₂ ⟶ rep.pullback s₁ := rep.snd g₂
  let r₂ : rep.pullback g₂ ⟶ π.U := yoneda.preimage (rep.fst g₂)
  have hr₂ : yoneda.map r₂ ≫ π.a = yoneda.map p₂ ≫ g₂ := by
    simp only [r₂, p₂, Functor.map_preimage]
    exact (rep.isPullback g₂).w
  have hp₂e : Etale p₂ := ha.etale.property_snd g₂
  have hp₂s : Surjective p₂ := ha.surjective.property_snd g₂
  let p : rep.pullback g₂ ⟶ T := p₂ ≫ p₁
  have hpe : Etale p := inferInstanceAs (Etale (p₂ ≫ p₁))
  have hps : Surjective p := inferInstanceAs (Surjective (p₂ ≫ p₁))
  let r₁' : rep.pullback g₂ ⟶ π.U := p₂ ≫ r₁
  have hr₁' : yoneda.map r₁' ≫ π.a = yoneda.map p ≫ s₁ := by
    simp only [r₁', p, Functor.map_comp, Category.assoc, hr₁]
  have hr₂' : yoneda.map r₂ ≫ π.a = yoneda.map p ≫ s₂ := by
    simp only [hr₂, g₂, p, Functor.map_comp, Category.assoc]
  let t : π.U ⟶ T := yoneda.preimage (π.a ≫ q)
  have ht : yoneda.map t = π.a ≫ q := yoneda.map_preimage _
  have htr : ∀ (r : rep.pullback g₂ ⟶ π.U) (s : yoneda.obj T ⟶ R), s ≫ q = 𝟙 _ →
      yoneda.map r ≫ π.a = yoneda.map p ≫ s → r ≫ t = p := by
    intro r s hs hr
    apply yoneda.map_injective
    rw [Functor.map_comp, ht, ← Category.assoc, hr, Category.assoc, hs, Category.comp_id]
  -- the relation `π.U ×_R π.U` is open in `π.U ×_T π.U`
  let fP : rep.pullback π.a ⟶ π.U := yoneda.preimage (rep.fst π.a)
  let sP : rep.pullback π.a ⟶ π.U := rep.snd π.a
  have hP : yoneda.map fP ≫ π.a = yoneda.map sP ≫ π.a := by
    simp only [fP, sP, Functor.map_preimage]
    exact (rep.isPullback π.a).w
  have hft : fP ≫ t = sP ≫ t := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, ht, ← Category.assoc, ← Category.assoc, hP]
  let k : rep.pullback π.a ⟶ pullback t t := pullback.lift fP sP hft
  have hsPe : Etale sP := ha.etale.property_snd π.a
  have htt : Etale (pullback.snd t t) := by
    have : Etale t := hπ
    infer_instance
  have hke : Etale k := by
    have : Etale (k ≫ pullback.snd t t) := by
      simpa only [k, pullback.lift_snd] using hsPe
    exact MorphismProperty.of_postcomp @Etale k (pullback.snd t t) htt this
  have hkm : Mono k := by
    refine ⟨fun {Z} x y hxy => ?_⟩
    have hf : x ≫ fP = y ≫ fP := by
      simpa only [k, Category.assoc, pullback.lift_fst] using
        congrArg (fun m => m ≫ pullback.fst t t) hxy
    have hs : x ≫ sP = y ≫ sP := by
      simpa only [k, Category.assoc, pullback.lift_snd] using
        congrArg (fun m => m ≫ pullback.snd t t) hxy
    apply yoneda.map_injective
    apply (rep.isPullback π.a).hom_ext
    · have e : yoneda.map fP = rep.fst π.a := yoneda.map_preimage _
      rw [← e, ← Functor.map_comp, ← Functor.map_comp, hf]
    · rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg yoneda.map hs
  have hkopen : IsOpenImmersion k := IsOpenImmersion.of_flat_of_mono k
  have hr₁t : r₁' ≫ t = p := htr r₁' s₁ h₁ hr₁'
  have hr₂t : r₂ ≫ t = p := htr r₂ s₂ h₂ hr₂'
  let m : rep.pullback g₂ ⟶ pullback t t := pullback.lift r₁' r₂ (hr₁t.trans hr₂t.symm)
  -- over `T0` the two lifts are related
  let j' : pullback j p ⟶ rep.pullback g₂ := pullback.snd j p
  have hj' : Surjective j' := by
    dsimp only [j']
    infer_instance
  have hrel : yoneda.map (j' ≫ r₁') ≫ π.a = yoneda.map (j' ≫ r₂) ≫ π.a := by
    have hsq : yoneda.map j' ≫ yoneda.map p = yoneda.map (pullback.fst j p) ≫ yoneda.map j := by
      rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]
    rw [Functor.map_comp yoneda j' r₁', Functor.map_comp yoneda j' r₂, Category.assoc,
      Category.assoc, hr₁', hr₂', ← Category.assoc, ← Category.assoc, hsq, Category.assoc, Category.assoc, h]
  let l : pullback j p ⟶ rep.pullback π.a :=
    yoneda.preimage ((rep.isPullback π.a).lift (yoneda.map (j' ≫ r₁')) (yoneda.map (j' ≫ r₂)) hrel)
  have hl₁ : l ≫ fP = j' ≫ r₁' := by
    apply yoneda.map_injective
    have e : yoneda.map fP = rep.fst π.a := yoneda.map_preimage _
    rw [Functor.map_comp, e, yoneda.map_preimage, IsPullback.lift_fst]
  have hl₂ : l ≫ sP = j' ≫ r₂ := by
    apply yoneda.map_injective
    rw [Functor.map_comp, yoneda.map_preimage]
    exact (rep.isPullback π.a).lift_snd _ _ _
  have hlm : l ≫ k = j' ≫ m := by
    apply pullback.hom_ext
    · simp only [k, m, Category.assoc, pullback.lift_fst, hl₁]
    · simp only [k, m, Category.assoc, pullback.lift_snd, hl₂]
  have hrange : Set.range m ⊆ Set.range k := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := j'.surjective x
    refine ⟨l y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hlm]
  let n : rep.pullback g₂ ⟶ rep.pullback π.a := IsOpenImmersion.lift k m hrange
  have hn : n ≫ k = m := IsOpenImmersion.lift_fac k m hrange
  have hn₁ : n ≫ fP = r₁' := by
    simpa only [k, m, Category.assoc, pullback.lift_fst] using
      congrArg (fun a => a ≫ pullback.fst t t) hn
  have hn₂ : n ≫ sP = r₂ := by
    simpa only [k, m, Category.assoc, pullback.lift_snd] using
      congrArg (fun a => a ≫ pullback.snd t t) hn
  have hfinal : yoneda.map p ≫ s₁ = yoneda.map p ≫ s₂ := by
    rw [← hr₁', ← hr₂', ← hn₁, ← hn₂, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, hP]
  -- an algebraic space is separated for the étale surjective cover `p`
  have hcover : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T := by
    have hmem : Presieve.singleton p ∈ Scheme.fppfPrecoverage T := by
      refine ⟨?_, ?_⟩
      · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
        intro x
        obtain ⟨y, hy⟩ := p.surjective x
        exact ⟨_, p, Presieve.singleton_self p, y, hy⟩
      · intro Z g hg
        cases hg
        exact ⟨inferInstance, inferInstance⟩
    exact Precoverage.generate_mem_toGrothendieck hmem
  apply yonedaEquiv.injective
  refine (((isSheaf_iff_isSheaf_of_type _ _).1 hR.isSheaf _ hcover).isSeparatedFor).ext ?_
  rintro Z f ⟨W, a, b, ⟨⟩, rfl⟩
  have key : R.map p.op (yonedaEquiv s₁) = R.map p.op (yonedaEquiv s₂) := by
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality, hfinal]
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, key]

/-- A representable étale chart of a stack by a scheme has unique lifts along surjective
morphisms: two `T`-points of the chart which are isomorphic in the stack, agree after a
surjective morphism `T0 ⟶ T`, and whose isomorphism restricts to the identification given by
that agreement, are equal, and the isomorphism is the identity. -/
@[blueprint "dm_etale_thickening_points"]
theorem etaleStackPoints_eq_of_surjective {A : Scheme.{u}} {Z : StackInGroupoids.{u}}
    (w : StackInGroupoids.Hom (schemeStack A) Z)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w) {T T0 : Scheme.{u}}
    (j : T0 ⟶ T) [Surjective j] (u₁ u₂ : T ⟶ A) (hu : j ≫ u₁ = j ≫ u₂)
    (η : (w.app (.mk (op T))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).symm u₁) ≅
      (w.app (.mk (op T))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).symm u₂))
    (hF : ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).symm u₁) =
      ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).symm u₂))
    (hη : (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η.hom =
      (w.naturality j.op.toLoc).inv.toNatTrans.app _ ≫
        eqToHom (congrArg (w.app (.mk (op T0))).toFunctor.obj hF) ≫
          (w.naturality j.op.toLoc).hom.toNatTrans.app _) :
    ∃ h : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).symm u₁ =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).symm u₂,
      η.hom = eqToHom (congrArg (w.app (.mk (op T))).toFunctor.obj h) := by
  let o : (T ⟶ A) → (schemeStack A).toSchPseudofunctor.obj (.mk (op T)) := fun u =>
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).symm u
  let i : (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).symm (𝟙 T)
  let t : (schemeStack T).toSchPseudofunctor.StrongTrans Z.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.schemeStackMap u₁) w
  have hi : ((HodgeAtoms.schemeStackMap u₁).app (.mk (op T))).toFunctor.obj i = o u₁ := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).injective
    rw [HodgeAtoms.schemeStackMap_def]
    refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map u₁) i).trans ?_
    simp only [i, o, Equiv.apply_symm_apply]
    exact Category.id_comp u₁
  have e₁ : (w.app (.mk (op T))).toFunctor.obj (o u₁) =
      (t.app (.mk (op T))).toFunctor.obj i :=
    (congrArg (w.app (.mk (op T))).toFunctor.obj hi).symm
  obtain ⟨R, hR⟩ := ((isRepresentableWith_iff w).1 hw).2.2 T t
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
  let P₁ : CategoricalPullback (w.app (.mk (op T))).toFunctor (t.app (.mk (op T))).toFunctor :=
    ⟨o u₁, i, eqToIso e₁⟩
  let P₂ : CategoricalPullback (w.app (.mk (op T))).toFunctor (t.app (.mk (op T))).toFunctor :=
    ⟨o u₂, i, η.symm ≪≫ eqToIso e₁⟩
  have := R.isEquivalence (op T)
  have hpt : ∀ P : CategoricalPullback (w.app (.mk (op T))).toFunctor
      (t.app (.mk (op T))).toFunctor, P.snd = i →
      ∃ x : R.space.obj (op T), Nonempty (R.objOf x ≅ P) ∧ R.toBase.app (op T) x = 𝟙 T := by
    intro P hP
    let y := (R.equiv (op T)).objPreimage P
    have m : R.objOf y.down.as ≅ P := (R.equiv (op T)).objObjPreimageIso P
    refine ⟨y.down.as, ⟨m⟩, ?_⟩
    have hsnd : (R.objOf y.down.as).snd = i :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) (m.hom.snd ≫ eqToHom hP))
    rw [SpaceRep.toBase_app, hsnd]
    simp only [i, Equiv.apply_symm_apply]
  obtain ⟨x₁, ⟨m₁⟩, hx₁⟩ := hpt P₁ rfl
  obtain ⟨x₂, ⟨m₂⟩, hx₂⟩ := hpt P₂ rfl
  have hsec : ∀ x : R.space.obj (op T), R.toBase.app (op T) x = 𝟙 T →
      yonedaEquiv.symm x ≫ R.toBase = 𝟙 _ := by
    intro x hx
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
    rfl
  -- the two points agree after restriction to `T0`
  have hres : R.space.map j.op x₁ = R.space.map j.op x₂ := by
    let M := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} w t j.op
    have key : M.obj P₁ ≅ M.obj P₂ := by
      refine CategoricalPullback.mkIso (eqToIso hF) (Iso.refl _) ?_
      change (w.app (.mk (op T0))).toFunctor.map (eqToHom hF) ≫
          ((w.naturality j.op.toLoc).hom.toNatTrans.app (o u₂) ≫
            (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (η.inv ≫ eqToHom e₁) ≫
              (t.naturality j.op.toLoc).inv.toNatTrans.app i) =
        ((w.naturality j.op.toLoc).hom.toNatTrans.app (o u₁) ≫
            (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (eqToHom e₁) ≫
              (t.naturality j.op.toLoc).inv.toNatTrans.app i) ≫
          (t.app (.mk (op T0))).toFunctor.map (𝟙 _)
      let N₁ := (Cat.Hom.toNatIso (w.naturality j.op.toLoc)).app (o u₁)
      let N₂ := (Cat.Hom.toNatIso (w.naturality j.op.toLoc)).app (o u₂)
      have hinv : (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η.inv =
          (w.naturality j.op.toLoc).inv.toNatTrans.app (o u₂) ≫
            eqToHom (congrArg (w.app (.mk (op T0))).toFunctor.obj hF).symm ≫
              (w.naturality j.op.toLoc).hom.toNatTrans.app (o u₁) := by
        have hiso : (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.mapIso η =
            N₁.symm ≪≫ eqToIso (congrArg (w.app (.mk (op T0))).toFunctor.obj hF) ≪≫ N₂ :=
          Iso.ext hη
        refine (congrArg Iso.inv hiso).trans ?_
        simp only [Iso.trans_inv, Iso.symm_inv, eqToIso.inv, Category.assoc]
        rfl
      have h₂₂ : (w.naturality j.op.toLoc).hom.toNatTrans.app (o u₂) ≫
          (w.naturality j.op.toLoc).inv.toNatTrans.app (o u₂) = 𝟙 _ := N₂.hom_inv_id
      rw [CategoryTheory.Functor.map_comp, hinv, eqToHom_map, CategoryTheory.Functor.map_id]
      refine Eq.trans ?_ (Category.comp_id _).symm
      simp only [Category.assoc, reassoc_of% h₂₂, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    have n₁ : R.objOf (R.space.map j.op x₁) ≅ M.obj (R.objOf x₁) :=
      (R.naturality j.op).app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨x₁⟩⟩)
    have n₂ : R.objOf (R.space.map j.op x₂) ≅ M.obj (R.objOf x₂) :=
      (R.naturality j.op).app (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨x₂⟩⟩)
    have := R.isEquivalence (op T0)
    have m := (R.equiv (op T0)).preimageIso
      (n₁ ≪≫ M.mapIso m₁ ≪≫ key ≪≫ (M.mapIso m₂).symm ≪≫ n₂.symm :
        (R.equiv (op T0)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T0))) from
          ⟨⟨R.space.map j.op x₁⟩⟩) ≅
        (R.equiv (op T0)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T0))) from
          ⟨⟨R.space.map j.op x₂⟩⟩))
    exact Discrete.eq_of_hom m.hom
  have hx : x₁ = x₂ := by
    apply yonedaEquiv.symm.injective
    refine etaleSpace_sections_eq_of_surjective R.isAlgebraicSpace R.toBase π hπ j _ _
      (hsec x₁ hx₁) (hsec x₂ hx₂) ?_
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hres]
  subst hx
  have m : P₁ ≅ P₂ := m₁.symm ≪≫ m₂
  have h : o u₁ = o u₂ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A) m.hom.fst)
  refine ⟨h, ?_⟩
  have hu' : u₁ = u₂ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).symm.injective h
  subst hu'
  have hfst : m.hom.fst = 𝟙 (o u₁) :=
    @Subsingleton.elim ((o u₁).down ⟶ (o u₁).down) inferInstance _ _
  have hsnd : m.hom.snd = 𝟙 i := @Subsingleton.elim (i.down ⟶ i.down) inferInstance _ _
  have hw' := m.hom.w
  change (w.app (.mk (op T))).toFunctor.map m.hom.fst ≫ (η.inv ≫ eqToHom e₁) =
    eqToHom e₁ ≫ (t.app (.mk (op T))).toFunctor.map m.hom.snd at hw'
  rw [hfst, hsnd] at hw'
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hw'
  have hinv : η.inv = 𝟙 _ := hw'.trans ((Category.comp_id _).trans (eqToHom_refl _ e₁))
  have h2 := η.inv_hom_id
  rw [hinv] at h2
  rw [eqToHom_refl]
  exact (Category.id_comp _).symm.trans h2

end HodgeAtoms.Stack
