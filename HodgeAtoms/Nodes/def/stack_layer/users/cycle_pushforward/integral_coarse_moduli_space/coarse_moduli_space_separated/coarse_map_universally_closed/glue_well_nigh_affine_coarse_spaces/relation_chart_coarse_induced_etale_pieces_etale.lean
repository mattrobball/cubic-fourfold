module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale_projections
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On each saturated affine piece of one double chart, the composites of the
comparison map to the coarse scheme `M` with the induced maps to `U'` and to `U''`
are étale: the composite `Uk ⟶ U'` (resp. `Uk ⟶ U''`) is, by the modification
hypotheses, initiality of `w k` and compatibility of `e k` with `c`, the map induced
by the first (resp. second) projection from the piece `O k` to `W'` (resp. `W''`),
which is representable étale and stabilizer-preserving (the piece inclusion is a
representable open immersion and the projections are so by
`glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_projections`), hence
étale by the affine case `wellNighAffine_coarseInduced_etale` (Tag 0DUQ). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_etale"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesEtale
    (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (W' W'' : StackInGroupoids.{u})
    (hW' : IsAlgebraicStack W') (hW'' : IsAlgebraicStack W'')
    (V' V'' : Scheme.{u})
    (hV' : IsAffine V') (hV'' : IsAffine V'')
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v'' : StackInGroupoids.Hom (schemeStack V'') W'')
    (hv' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep v' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hv'' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W''),
      ∃ (R : SpaceRep v'' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (hf'_et : IsRepresentableWith (HoldsViaSome @Etale) f')
    (hf'_sep : IsRepresentableWith IsSeparatedHom f')
    (hf'_stab : IsStabilizerPreserving f')
    (hf''_et : IsRepresentableWith (HoldsViaSome @Etale) f'')
    (hf''_sep : IsRepresentableWith IsSeparatedHom f'')
    (hf''_stab : IsStabilizerPreserving f'')
    (U' U'' : Scheme.{u})
    (hU' : IsAffine U') (hU'' : IsAffine U'')
    (w' : StackInGroupoids.Hom W' (schemeStack U'))
    (w'' : StackInGroupoids.Hom W'' (schemeStack U''))
    (hw'_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U' ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hw''_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W'' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U'' ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w'').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : Scheme.{u})
    (c : StackInGroupoids.Hom (twoFibreProductStack f' f'') (schemeStack M))
    (hc_init : ∀ (A : AlgSpace.{u})
      (h : StackInGroupoids.Hom (twoFibreProductStack f' f'') (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (mi : M ⟶ U') (mj : M ⟶ U'')
    (hmi : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mi).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'').vcomp w')))
    (hmj : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mj).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'').vcomp w'')))
    (K : Type u) (Uk : K → Scheme.{u}) (e : ∀ k, Uk k ⟶ M)
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (Uk k)))
    (Ak : K → Scheme.{u}) (hAk : ∀ k, IsAffine (Ak k))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (Ak k)) (O k))
    (hUk : ∀ k, IsAffine (Uk k))
    (hopen : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ R.space)
        (p : Z ⟶ T),
        ei.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ R.space)
        (p : Z ⟶ T),
        ei.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hwinit : ∀ k (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (Uk k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hcompat : ∀ k, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((o k).vcomp c)
      ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e k)))))) :
    (∀ k, Etale (e k ≫ mi)) ∧ (∀ k, Etale (e k ≫ mj)) := by
  classical
  obtain ⟨hpet', -, hpstab', hpet'', -, hpstab''⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_projections
      X W' W'' f' f'' hf'_et hf'_sep hf'_stab hf''_et hf''_sep hf''_stab
  have hopenR : ∀ k, IsRepresentableWith (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ IsOpenImmersion p) (o k) := by
    intro k
    refine ⟨(O k).isGroupoid, (twoFibreProductStack f' f'').isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, ei, p, hpe, hp⟩ := hopen k T t
    exact ⟨R, Z, ei, p, hpe, hp⟩
  have ho_et : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) (o k) := by
    intro k
    refine ⟨(O k).isGroupoid, (twoFibreProductStack f' f'').isGroupoid, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := (hopenR k).2.2 T t
    obtain ⟨Z, eZ, p, hpe, hpOpen⟩ := hR
    haveI : IsOpenImmersion p := hpOpen
    refine ⟨R, ⟨Z, eZ.hom, EtaleAtlas.of_isIso eZ.hom⟩, ?_⟩
    have hpre : yoneda.preimage (eZ.hom ≫ R.toBase) = p :=
      yoneda.map_injective (by rw [yoneda.map_preimage, hpe])
    show Etale (yoneda.preimage (eZ.hom ≫ R.toBase))
    rw [hpre]
    infer_instance
  have ho_stab : ∀ k, IsStabilizerPreserving (o k) := by
    intro k
    rw [isStabilizerPreserving_iff]
    intro T x
    let tι : (schemeStack T).toSchPseudofunctor.StrongTrans (twoFibreProductStack f' f'').toSchPseudofunctor :=
      pointTrans (twoFibreProductStack f' f'').toSchPseudofunctor T (((o k).app ⟨op T⟩).toFunctor.obj x)
    obtain ⟨R, hR⟩ := (hopenR k).2.2 T tι
    obtain ⟨Z, εZ, p, hεp, hpOpen⟩ := hR
    haveI : AlgebraicGeometry.IsOpenImmersion p := hpOpen
    have htobj : (tι.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) =
        ((twoFibreProductStack f' f'').toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj
          (((o k).app ⟨op T⟩).toFunctor.obj x) := rfl
    let isoT : (tι.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
        ((o k).app ⟨op T⟩).toFunctor.obj x :=
      (eqToIso htobj).trans
        ((Cat.Hom.toNatIso ((twoFibreProductStack f' f'').toSchPseudofunctor.mapId' ((𝟙 T).op.toLoc) (by simp))).app
          (((o k).app ⟨op T⟩).toFunctor.obj x))
    set pairObj : (((o k).app ⟨op T⟩).toFunctor.obj x ≅
          ((o k).app ⟨op T⟩).toFunctor.obj x) →
        Limits.CategoricalPullback ((o k).app ⟨op T⟩).toFunctor
          (tι.app ⟨op T⟩).toFunctor :=
      fun e => ⟨x, ULift.up (Discrete.mk (𝟙 T)), e.trans isoT.symm⟩ with hpairObjdef
    have htoBase : ∀ β : (((o k).app ⟨op T⟩).toFunctor.obj x ≅
          ((o k).app ⟨op T⟩).toFunctor.obj x),
        R.toBase.app (op T) (R.pointOf (pairObj β)) = 𝟙 T := by
      intro β
      rw [SpaceRep.toBase_app]
      obtain ⟨e⟩ := (R.pointOf_eq_iff).mp (R.pointOf_objOf (R.pointOf (pairObj β)))
      have hsnd : (R.objOf (R.pointOf (pairObj β))).snd =
          ULift.up (Discrete.mk (𝟙 T)) := by
        apply ULift.ext
        apply Discrete.ext
        exact Discrete.eq_of_hom ((Limits.CategoricalPullback.π₂ _ _).mapIso e).hom
      rw [hsnd]
      rfl
    have hσ : ∀ β : (((o k).app ⟨op T⟩).toFunctor.obj x ≅
          ((o k).app ⟨op T⟩).toFunctor.obj x),
        ∃ σ : T ⟶ Z, σ ≫ p = 𝟙 T ∧
          yoneda.map σ = yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv := by
      intro β
      refine ⟨yoneda.preimage (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv), ?_,
        yoneda.map_preimage _⟩
      apply yoneda.map_injective
      calc yoneda.map (yoneda.preimage
              (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv) ≫ p)
          = (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv) ≫ yoneda.map p := by
            rw [yoneda.map_comp, yoneda.map_preimage]
        _ = yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ R.toBase := by
            rw [← hεp]
            have hassoc :
                (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv) ≫
                    (εZ.hom ≫ R.toBase) =
                  yonedaEquiv.symm (R.pointOf (pairObj β)) ≫
                    (εZ.inv ≫ εZ.hom) ≫ R.toBase := by
              simp only [Category.assoc]
            rw [hassoc, εZ.inv_hom_id, Category.id_comp]
        _ = yoneda.map (𝟙 T) := by
            apply (CategoryTheory.yonedaEquiv).injective
            have h1 : CategoryTheory.yonedaEquiv
                (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ R.toBase) =
                R.toBase.app (op T) (R.pointOf (pairObj β)) := by
              rw [CategoryTheory.yonedaEquiv_comp]
              simp
            rw [h1, htoBase β, CategoryTheory.yonedaEquiv_yoneda_map]
    have hpairIso : ∀ β₁ β₂ : (((o k).app ⟨op T⟩).toFunctor.obj x ≅
          ((o k).app ⟨op T⟩).toFunctor.obj x),
        Nonempty (pairObj β₁ ≅ pairObj β₂) := by
      intro β₁ β₂
      obtain ⟨σ₁, hσ₁p, hσ₁eq⟩ := hσ β₁
      obtain ⟨σ₂, hσ₂p, hσ₂eq⟩ := hσ β₂
      have hσσ : σ₁ = σ₂ := (CategoryTheory.cancel_mono p).mp (hσ₁p.trans hσ₂p.symm)
      have hyy : R.pointOf (pairObj β₁) = R.pointOf (pairObj β₂) := by
        have e1 : yonedaEquiv.symm (R.pointOf (pairObj β₁)) =
            yoneda.map σ₁ ≫ εZ.hom := by
          rw [hσ₁eq, Category.assoc, εZ.inv_hom_id, Category.comp_id]
        have e2 : yonedaEquiv.symm (R.pointOf (pairObj β₂)) =
            yoneda.map σ₂ ≫ εZ.hom := by
          rw [hσ₂eq, Category.assoc, εZ.inv_hom_id, Category.comp_id]
        have hsymm : yonedaEquiv.symm (R.pointOf (pairObj β₁)) =
            yonedaEquiv.symm (R.pointOf (pairObj β₂)) := by
          rw [e1, e2, hσσ]
        have h3 := congrArg CategoryTheory.yonedaEquiv hsymm
        simpa using h3
      exact (R.pointOf_eq_iff).mp hyy
    constructor
    · intro α α' hα
      haveI : IsIso α := by
        have := (twoFibreProductStack f' f'').isGroupoid T
        infer_instance
      haveI : IsIso α' := by
        have := (twoFibreProductStack f' f'').isGroupoid T
        infer_instance
      set γ : x ⟶ x := α ≫ (asIso α').inv with hγdef
      have hγ : ((o k).app ⟨op T⟩).toFunctor.map γ = 𝟙 _ := by
        simp [hγdef, hα]
      let morph : pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α')) ⟶
          pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α')) :=
        ⟨γ, 𝟙 _, by
          show ((o k).app ⟨op T⟩).toFunctor.map γ ≫
              (pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α'))).iso.hom =
            (pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α'))).iso.hom ≫
              (tι.app ⟨op T⟩).toFunctor.map (𝟙 _)
          simp [hpairObjdef, hγ, Category.assoc]⟩
      haveI : Subsingleton (pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α')) ⟶
          pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α'))) :=
        R.subsingleton_hom (op T) _ _
      have heq : morph = 𝟙 _ := Subsingleton.elim _ _
      have hγid : γ = 𝟙 x := by
        have h4 := congrArg Limits.CategoricalPullback.Hom.fst heq
        simpa [morph] using h4
      calc α = γ ≫ α' := by
            simp [hγdef, Category.assoc]
        _ = α' := by rw [hγid, Category.id_comp]
    · intro α
      haveI : IsIso α := by
        have := (twoFibreProductStack f' f'').isGroupoid T
        infer_instance
      obtain ⟨e⟩ := hpairIso (asIso α) (Iso.refl _)
      refine ⟨e.hom.fst, ?_⟩
      have hsndid : e.hom.snd = 𝟙 _ := Discrete.hom_eq
      have h1 : (pairObj (Iso.refl _)).iso.hom = isoT.inv := by
        show ((Iso.refl _).trans isoT.symm).hom = isoT.inv
        simp
      have h2 : (pairObj (asIso α)).iso.hom = α ≫ isoT.inv := by
        show ((asIso α).trans isoT.symm).hom = α ≫ isoT.inv
        simp
      have hw' : ((o k).app ⟨op T⟩).toFunctor.map e.hom.fst ≫ isoT.inv = α ≫ isoT.inv := by
        have h := e.hom.w
        rw [hsndid, CategoryTheory.Functor.map_id, Category.comp_id, h1, h2] at h
        exact h
      exact (CategoryTheory.cancel_mono isoT.inv).mp hw'
  have hstab_comp : ∀ {Y Z W : StackInGroupoids.{u}} {g : StackInGroupoids.Hom Y Z}
      {h : StackInGroupoids.Hom Z W}, IsStabilizerPreserving g →
      IsStabilizerPreserving h → IsStabilizerPreserving (g.vcomp h) := by
    intro Y Z W g h hg hh
    rw [isStabilizerPreserving_iff] at hg hh ⊢
    intro T x
    exact (hh T _).comp (hg T x)
  have eq_of_mod : ∀ {Y : StackInGroupoids.{u}} {A : AlgSpace.{u}}
      {η θ : StackInGroupoids.Hom Y (ofAlgSpace A)},
      Nonempty (Pseudofunctor.StrongTrans.Modification η θ) → η = θ := by
    intro Y A η θ h
    obtain ⟨m⟩ := h
    apply strongTrans_eq_of_pt
    intro T x
    exact hom_eq A.obj ((m.app ⟨op T⟩).toNatTrans.app x)
  have key : ∀ k (Zt : StackInGroupoids.{u}) (Vz : Scheme.{u}) (hVz : IsAffine Vz)
        (vZ : StackInGroupoids.Hom (schemeStack Vz) Zt)
        (hvZ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Zt),
          ∃ (R : SpaceRep vZ t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
            e.hom ≫ R.toBase = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
        (G : Scheme.{u}) (hGaff : IsAffine G)
        (wG : StackInGroupoids.Hom Zt (schemeStack G))
        (hGinit : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom Zt (ofAlgSpace A)),
          ∃! d : AlgSpace.ofScheme.obj G ⟶ A,
            Nonempty (Pseudofunctor.StrongTrans.Modification
              ((wG).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
        (g : StackInGroupoids.Hom (twoFibreProductStack f' f'') Zt)
        (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
        (hg_stab : IsStabilizerPreserving g)
        (mG : M ⟶ G) (hGm : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mG).hom))
          ((g).vcomp wG))),
        Etale (e k ≫ mG) := by
    intro k Zt Vz hVz vZ hvZ G hGaff wG hGinit g hg_et hg_stab mG hGm
    have hcomp_et : IsRepresentableWith (HoldsViaSome @Etale) ((o k).vcomp g) :=
      compositionRepresentableEtale (o k) g (ho_et k) hg_et
    have hcomp_stab : IsStabilizerPreserving ((o k).vcomp g) :=
      hstab_comp (ho_stab k) hg_stab
    obtain ⟨m, hm_et, hm_mod⟩ := wellNighAffine_coarseInduced_etale (O k) Zt (Ak k) Vz
      (hAk k) hVz (a k) vZ (hfin k) hvZ (Uk k) G (hUk k) hGaff (w k) wG (hwinit k) hGinit
      ((o k).vcomp g) hcomp_et hcomp_stab
    have e1 : (o k).vcomp c =
        (w k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e k))) :=
      @eq_of_mod _ (AlgSpace.ofScheme.obj M) _ _ (hcompat k)
    have e2 : c.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mG).hom) =
        g.vcomp wG :=
      @eq_of_mod _ (AlgSpace.ofScheme.obj G) _ _ hGm
    have hαβ : yoneda.map (e k) ≫ (AlgSpace.ofScheme.map mG).hom =
        (AlgSpace.ofScheme.map (e k ≫ mG)).hom := rfl
    have hchain : (w k).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e k ≫ mG)).hom) =
        ((o k).vcomp g).vcomp wG := by
      calc ((w k).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e k ≫ mG)).hom) :
            StackInGroupoids.Hom (O k) (ofAlgSpace (AlgSpace.ofScheme.obj G)))
          = ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (e k) ≫ (AlgSpace.ofScheme.map mG).hom)) :
              StackInGroupoids.Hom (O k) (ofAlgSpace (AlgSpace.ofScheme.obj G))) := by
            rw [hαβ]
        _ = ((w k).vcomp ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e k))).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mG).hom)) :
              StackInGroupoids.Hom (O k) (ofAlgSpace (AlgSpace.ofScheme.obj G))) :=
            congrArg ((w k).vcomp) (@eq_of_mod (schemeStack (Uk k)) (AlgSpace.ofScheme.obj G) _ _
              ⟨(Pseudofunctor.ofPresheafMapComp
              (yoneda.map (e k)) (AlgSpace.ofScheme.map mG).hom).hom.as⟩)
        _ = (((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e k)))).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mG).hom) :
              StackInGroupoids.Hom (O k) (ofAlgSpace (AlgSpace.ofScheme.obj G))) :=
            @eq_of_mod (O k) (AlgSpace.ofScheme.obj G) _ _
              ⟨(Pseudofunctor.StrongTrans.associator (w k)
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e k)))
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mG).hom)).inv.as⟩
        _ = (((o k).vcomp c).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mG).hom) :
              StackInGroupoids.Hom (O k) (ofAlgSpace (AlgSpace.ofScheme.obj G))) :=
            congrArg (·.vcomp (HodgeAtoms.Stack.ofPresheafHom
              (AlgSpace.ofScheme.map mG).hom)) e1.symm
        _ = (((o k).vcomp g).vcomp wG :
              StackInGroupoids.Hom (O k) (ofAlgSpace (AlgSpace.ofScheme.obj G))) :=
            ((@eq_of_mod (O k) (AlgSpace.ofScheme.obj G) _ _
              ⟨(Pseudofunctor.StrongTrans.associator (o k) c
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mG).hom)).hom.as⟩).trans
            (congrArg ((o k).vcomp) e2)).trans
            (@eq_of_mod (O k) (AlgSpace.ofScheme.obj G) _ _
              ⟨(Pseudofunctor.StrongTrans.associator (o k) g wG).inv.as⟩)
    have hmod2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((w k).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (e k ≫ mG)).hom))
        (((o k).vcomp g).vcomp wG)) := by
      rw [hchain]
      exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
    obtain ⟨d0, -, huniq⟩ := hwinit k (AlgSpace.ofScheme.obj G) (((o k).vcomp g).vcomp wG)
    have hmap_m : AlgSpace.ofScheme.map m = AlgSpace.ofScheme.map (e k ≫ mG) :=
      (huniq _ hm_mod).trans (huniq _ hmod2).symm
    have hm_eq : m = e k ≫ mG :=
      (Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme).map_injective hmap_m
    rw [← hm_eq]
    exact hm_et
  exact ⟨fun k => key k W' V' hV' v' hv' U' hU' w' hw'_init _ hpet' hpstab' mi hmi,
    fun k => key k W'' V'' hV'' v'' hv'' U'' hU'' w'' hw''_init _ hpet'' hpstab'' mj hmj⟩

end HodgeAtoms.Stack
