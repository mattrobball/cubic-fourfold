module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] CategoryTheory.uliftCategory

open scoped Bicategory Pseudofunctor.StrongTrans

/-- Base change of a Zariski open, computed as a section-pair presheaf on the small étale site. -/
@[blueprint "scheme_etale_zariski_open_pullback"]
theorem schemeEtaleZariskiOpenPullback {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let P := sectionPairFunctor (schemeStackMap f) hS hX
    let chartX := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let Gₓ := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X
      chartX.v chartX.isEtale
    let O := Opens.map f.base ⋙ Gₓ
    let chartS := ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object
    let Gₛ := zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
      chartS.v chartS.isEtale
    ∃ a : Gₛ ⋙ P ⋙
        sheafToPresheaf (etaleTopology (schemeStack X).toSchPseudofunctor) (Type (u + 1)) ≅
        O ⋙ yoneda,
      ∀ (U : S.Opens) (V : (AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor)ᵒᵖ)
        (v : V.unop ⟶ O.obj U),
        (((a.inv.app U).app V) v).1 =
          v.φ ≫ AlgSpace.ofScheme.map (morphismRestrict f U) := by
  intro hX hS P chartX Gₓ O chartS Gₛ
  -- the fibres of a scheme stack are discrete
  have hsub : ∀ (Y : Scheme.{u}) (T : Scheme.{u}ᵒᵖ)
      (M N : (schemeStack Y).toSchPseudofunctor.obj ⟨T⟩), Subsingleton (M ⟶ N) :=
    fun _ _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have isoSub : ∀ (A : AlgSpace.{u}) (Y : Scheme.{u})
      (α β : (ofAlgSpace A).toSchPseudofunctor.StrongTrans (schemeStack Y).toSchPseudofunctor),
      Subsingleton (@Iso _ (Pseudofunctor.StrongTrans.homCategory) α β) := by
    intro A Y α β
    constructor
    intro e₁ e₂
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    exact (hsub Y T.as _ _).elim _ _
  have isoOfPt : ∀ (A : AlgSpace.{u}) (Y : Scheme.{u})
      (α β : (ofAlgSpace A).toSchPseudofunctor.StrongTrans (schemeStack Y).toSchPseudofunctor),
      (∀ (T : Scheme.{u}ᵒᵖ) (x : A.obj.obj T),
        pt (yoneda.obj Y) (T := T.unop) ((α.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
        pt (yoneda.obj Y) (T := T.unop) ((β.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) →
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory) α β) := by
    intro A Y α β h
    refine ⟨Pseudofunctor.StrongTrans.isoMk (fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => ⟨homOfEq (yoneda.obj Y) (T := T.as.unop) (h T.as x.down.as),
        homOfEq (yoneda.obj Y) (T := T.as.unop) (h T.as x.down.as).symm,
        (hsub Y T.as _ _).elim _ _, (hsub Y T.as _ _).elim _ _⟩)
      (fun _ => (hsub Y T.as _ _).elim _ _)))
      (fun {T T'} _ => by
        apply Cat.Hom₂.ext
        ext x
        exact (hsub Y T'.as _ _).elim _ _)⟩
  have ptEq : ∀ (U : S.Opens) (V : (AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor)ᵒᵖ)
      (v : V.unop ⟶ O.obj U) (T : Scheme.{u}ᵒᵖ) (x : V.unop.V.obj.obj T),
      pt (yoneda.obj S) (T := T.unop) (((Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom
          (v.φ ≫ AlgSpace.ofScheme.map (morphismRestrict f U)).hom) (Gₛ.obj U).v).app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk x))) =
      pt (yoneda.obj S) (T := T.unop) (((Pseudofunctor.StrongTrans.vcomp V.unop.v
        (schemeStackMap f)).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
    intro U V v T x
    have h := hom_eq (yoneda.obj X) (T := T.unop) (v.α T x).hom
    change pt (yoneda.obj X) (T := T.unop)
        ((V.unop.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
      (v.φ.hom.app T x ≫ (f ⁻¹ᵁ U).ι) ≫ 𝟙 X at h
    change ((v.φ.hom.app T x ≫ morphismRestrict f U) ≫ U.ι) ≫ 𝟙 S =
      pt (yoneda.obj X) (T := T.unop)
        ((V.unop.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≫ f
    rw [h]
    simp only [Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg _ (morphismRestrict_ι f U)).trans
      (Category.assoc _ _ _).symm)
  let toSec : ∀ (U : S.Opens) (V : (AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor)ᵒᵖ),
      (V.unop ⟶ O.obj U) → ((Gₛ ⋙ P ⋙ sheafToPresheaf (etaleTopology (schemeStack X).toSchPseudofunctor)
        (Type (u + 1))).obj U).obj V :=
    fun U V v => ⟨v.φ ≫ AlgSpace.ofScheme.map (morphismRestrict f U),
      (isoOfPt _ S _ _ (ptEq U V v)).some⟩
  have secExt : ∀ (U : S.Opens)
      (V : (AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor)ᵒᵖ)
      (s t : ((Gₛ ⋙ P ⋙ sheafToPresheaf (etaleTopology (schemeStack X).toSchPseudofunctor)
        (Type (u + 1))).obj U).obj V), s.1 = t.1 → s = t := by
    intro U V s t h
    obtain ⟨φ, η⟩ := s
    obtain ⟨ψ, θ⟩ := t
    dsimp at h
    subst h
    congr 1
    exact (isoSub _ _ _ _).elim _ _
  have siteExt : ∀ (U : S.Opens)
      (V : (AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor)ᵒᵖ)
      (v w : V.unop ⟶ O.obj U), v.φ = w.φ → v = w := by
    intro U V v w h
    exact EtaleSiteHom.ext_α h (fun T x => by
      cases v; cases w
      dsimp at h
      subst h
      exact heq_of_eq ((hsub _ _ _ _).elim _ _))
  let inv : O ⋙ yoneda ⟶ Gₛ ⋙ P ⋙
      sheafToPresheaf (etaleTopology (schemeStack X).toSchPseudofunctor) (Type (u + 1)) :=
    { app := fun U =>
        { app := fun V => TypeCat.ofHom (toSec U V)
          naturality := by
            intro V W k
            ext v
            apply secExt
            exact (Category.assoc _ _ _) }
      naturality := by
        intro U U' i
        ext V v
        apply secExt
        have key : (X.restrictFunctor ⋙ Over.forget X).map ((Opens.map f.base).map i) ≫
            morphismRestrict f U' =
              morphismRestrict f U ≫ (S.restrictFunctor ⋙ Over.forget S).map i := by
          refine (cancel_mono (Scheme.Opens.ι (X := S) U')).1 ?_
          refine (Category.assoc _ _ _).trans ?_
          refine Eq.trans (congrArg (fun m => _ ≫ m) (morphismRestrict_ι f U')) ?_
          refine Eq.trans (Category.assoc _ _ _).symm ?_
          refine Eq.trans (congrArg (fun m => m ≫ f)
            (Over.w (X.restrictFunctor.map ((Opens.map f.base).map i)))) ?_
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine Eq.trans ?_
            (congrArg (fun m => morphismRestrict f U ≫ m) (Over.w (S.restrictFunctor.map i))).symm
          exact (morphismRestrict_ι f U).symm
        change (v.φ ≫ AlgSpace.ofScheme.map
            ((X.restrictFunctor ⋙ Over.forget X).map ((Opens.map f.base).map i))) ≫
            AlgSpace.ofScheme.map (morphismRestrict f U') =
          (v.φ ≫ AlgSpace.ofScheme.map (morphismRestrict f U)) ≫
            AlgSpace.ofScheme.map ((S.restrictFunctor ⋙ Over.forget S).map i)
        have key2 : AlgSpace.ofScheme.map
            ((X.restrictFunctor ⋙ Over.forget X).map ((Opens.map f.base).map i)) ≫
            AlgSpace.ofScheme.map (morphismRestrict f U') =
              AlgSpace.ofScheme.map (morphismRestrict f U) ≫
                AlgSpace.ofScheme.map ((S.restrictFunctor ⋙ Over.forget S).map i) := by
          exact (AlgSpace.ofScheme.map_comp _ _).symm.trans
            ((congrArg AlgSpace.ofScheme.map key).trans (AlgSpace.ofScheme.map_comp _ _))
        exact (Category.assoc _ _ _).trans ((congrArg (fun m => v.φ ≫ m) key2).trans
          (Category.assoc _ _ _).symm) }
  -- the point of a site arrow into `f⁻¹U`, composed with the inclusion, is the point of `V`
  have phiPt : ∀ (U : S.Opens)
      (V : (AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor)ᵒᵖ)
      (v : V.unop ⟶ O.obj U) (T : Scheme.{u}ᵒᵖ) (x : V.unop.V.obj.obj T),
      (v.φ.hom.app T x : T.unop ⟶ (f ⁻¹ᵁ U : X.Opens)) ≫ (f ⁻¹ᵁ U).ι =
        pt (yoneda.obj X) (T := T.unop)
          ((V.unop.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
    intro U V v T x
    have h := hom_eq (yoneda.obj X) (T := T.unop) (v.α T x).hom
    change pt (yoneda.obj X) (T := T.unop)
        ((V.unop.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
      (v.φ.hom.app T x ≫ (f ⁻¹ᵁ U).ι) ≫ 𝟙 X at h
    rw [h, Category.comp_id]
  have hbij : ∀ U V, Function.Bijective (toSec U V) := by
    intro U V
    constructor
    · intro v w h
      apply siteExt
      apply ObjectProperty.hom_ext
      ext T x
      apply (cancel_mono (f ⁻¹ᵁ U).ι).1
      exact (phiPt U V v T x).trans (phiPt U V w T x).symm
    · intro s
      obtain ⟨φ, η⟩ := s
      have hη : ∀ (T : Scheme.{u}ᵒᵖ) (x : V.unop.V.obj.obj T),
          (φ.hom.app T x : T.unop ⟶ (U : Scheme.{u})) ≫ U.ι =
            pt (yoneda.obj X) (T := T.unop)
              ((V.unop.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≫ f := by
        intro T x
        have h := hom_eq (yoneda.obj S) (T := T.unop)
          ((η.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
        change (φ.hom.app T x ≫ U.ι) ≫ 𝟙 S = _ at h
        exact (Category.comp_id _).symm.trans h
      have hVnat : ∀ {T T' : Scheme.{u}ᵒᵖ} (k : T ⟶ T') (x : V.unop.V.obj.obj T),
          pt (yoneda.obj X) (T := T'.unop) ((V.unop.v.app ⟨T'⟩).toFunctor.obj
            (ULift.up (Discrete.mk (V.unop.V.obj.map k x)))) =
            k.unop ≫ pt (yoneda.obj X) (T := T.unop)
              ((V.unop.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
        intro T T' k x
        exact hom_eq (yoneda.obj X) (T := T'.unop)
          ((V.unop.v.naturality k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
      let hpb := isPullback_morphismRestrict f U
      let ψ : V.unop.V ⟶ (O.obj U).V := ObjectProperty.homMk
        { app := fun T => TypeCat.ofHom (fun x => hpb.lift (φ.hom.app T x)
            (pt (yoneda.obj X) (T := T.unop)
              ((V.unop.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) (hη T x))
          naturality := by
            intro T T' k
            ext x
            apply hpb.hom_ext
            · refine (IsPullback.lift_fst _ _ _ _).trans ?_
              refine Eq.trans ?_ (Category.assoc _ _ _).symm
              refine Eq.trans ?_
                (congrArg (fun m => k.unop ≫ m) (IsPullback.lift_fst _ _ _ _)).symm
              exact NatTrans.naturality_apply φ.hom k x
            · refine (IsPullback.lift_snd _ _ _ _).trans ?_
              refine Eq.trans ?_ (Category.assoc _ _ _).symm
              refine Eq.trans ?_
                (congrArg (fun m => k.unop ≫ m) (IsPullback.lift_snd _ _ _ _)).symm
              exact hVnat k x }
      have hψpt : ∀ (T : Scheme.{u}ᵒᵖ) (x : V.unop.V.obj.obj T),
          pt (yoneda.obj X) (T := T.unop)
              ((V.unop.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
            pt (yoneda.obj X) (T := T.unop)
              (((Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom ψ.hom)
                (O.obj U).v).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
        intro T x
        change _ = (hpb.lift _ _ (hη T x) ≫ (f ⁻¹ᵁ U).ι) ≫ 𝟙 X
        exact (IsPullback.lift_snd _ _ _ _).symm.trans (Category.comp_id _).symm
      let w : V.unop ⟶ O.obj U := ⟨ψ, (isoOfPt _ X _ _ hψpt).some⟩
      refine ⟨w, secExt U V _ _ ?_⟩
      apply ObjectProperty.hom_ext
      ext T x
      exact IsPullback.lift_fst _ _ _ _
  have : ∀ U V, IsIso ((inv.app U).app V) := fun U V => (isIso_iff_bijective _).mpr (hbij U V)
  have : ∀ U, IsIso (inv.app U) := fun U => NatIso.isIso_of_isIso_app _
  have : IsIso inv := NatIso.isIso_of_isIso_app _
  exact ⟨(asIso inv).symm, fun U V v => rfl⟩

end HodgeAtoms.SchemeEtaleZariski
