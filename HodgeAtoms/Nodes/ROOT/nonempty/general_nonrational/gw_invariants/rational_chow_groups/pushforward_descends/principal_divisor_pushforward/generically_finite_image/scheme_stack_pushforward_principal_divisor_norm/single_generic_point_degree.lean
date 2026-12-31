module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.representedCommonOpen_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.dense_open_of_presheaf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.LinearAlgebra.Basis.Semilinear

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private structure SchemeClosedSubstackRep {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    (W : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))) where
  Z : Scheme.{u}
  i : Z ⟶ S
  hi_cl : AlgebraicGeometry.IsClosedImmersion i
  hZ_int : AlgebraicGeometry.IsIntegral Z
  pZ : StackInGroupoids.Hom (schemeStack Z) W.W.toStack
  pZInv : StackInGroupoids.Hom W.W.toStack (schemeStack Z)
  hpZ_et : IsRepresentableWith (HoldsViaSome @Etale) pZ
  hpZ_surj : IsRepresentableWith (HoldsViaSome @Surjective) pZ
  hpZ_incl : ∀ (T : Scheme.{u}) (φ : T ⟶ Z),
    ((pZ.app ⟨op T⟩).toFunctor.obj ⟨⟨φ⟩⟩).obj = ⟨⟨φ ≫ i⟩⟩
  hpZInv_eq : ∀ (T : Scheme.{u}) (w : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
    ((pZInv.app ⟨op T⟩).toFunctor.obj w).down.as ≫ i = w.obj.down.as

private lemma exists_schemeClosedSubstackRep {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    (W : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))) :
    Nonempty (SchemeClosedSubstackRep S W) := by
  classical
  let X := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))
  let incl : W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (W.W.inclusionOver X).left
  let idS : StackInGroupoids.Hom (schemeStack S) X.X :=
    Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
  obtain ⟨R, hR⟩ : ∃ R : SpaceRep incl idS,
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase :=
    W.W.isClosedImmersion.2.2 S idS
  let g_id : yoneda.obj S ⟶ yoneda.obj S := 𝟙 _
  let Z : Scheme.{u} := hR.1.pullback g_id
  let i : Z ⟶ S := hR.1.snd g_id
  have hi_cl : AlgebraicGeometry.IsClosedImmersion i := hR.property_snd g_id
  let fst : yoneda.obj Z ⟶ R.space := hR.1.fst g_id
  have hpb : IsPullback fst (yoneda.map i) R.toBase g_id := hR.1.isPullback g_id
  have hfst : IsIso fst := hpb.isIso_fst_of_isIso
  have hfst_base : ∀ (T : Scheme.{u}) (ψ : T ⟶ Z),
      R.toBase.app (op T) (fst.app (op T) ψ) = ψ ≫ i := by
    intro T ψ
    have hw := congrArg (fun τ => τ.app (op T) ψ) hpb.w
    simpa [g_id] using hw
  have hmem_iff : ∀ (T : Scheme.{u}) (φ : T ⟶ S),
      W.W.objects.prop ⟨op T⟩ ⟨⟨φ⟩⟩ ↔ ∃ ψ : T ⟶ Z, ψ ≫ i = φ := by
    intro T φ
    constructor
    · intro hφ
      let c : Limits.CategoricalPullback (incl.app ⟨op T⟩).toFunctor (idS.app ⟨op T⟩).toFunctor :=
        { fst := ⟨⟨⟨φ⟩⟩, hφ⟩
          snd := ⟨⟨φ⟩⟩
          iso := Iso.refl _ }
      have := R.isEquivalence (op T)
      let x := (R.equiv (op T)).objPreimage c
      let α : (R.equiv (op T)).obj x ≅ c := (R.equiv (op T)).objObjPreimageIso c
      let ψ : T ⟶ Z := (inv fst).app (op T) x.down.as
      refine ⟨ψ, ?_⟩
      have hfst_inv : fst.app (op T) ψ = x.down.as := by
        change (inv fst ≫ fst).app (op T) x.down.as = x.down.as
        rw [IsIso.inv_hom_id]
        rfl
      have hsnd := hom_eq (yoneda.obj S) α.hom.snd
      change R.toBase.app (op T) x.down.as = φ at hsnd
      rw [← hfst_base T ψ, hfst_inv]
      exact hsnd
    · rintro ⟨ψ, rfl⟩
      let c := (R.equiv (op T)).obj ⟨⟨fst.app (op T) ψ⟩⟩
      have h1 : c.fst.obj.down.as = c.snd.down.as := hom_eq (yoneda.obj S) c.iso.hom
      have h2 : c.fst.obj = ⟨⟨ψ ≫ i⟩⟩ :=
        ULift.ext (Discrete.ext (h1.trans (hfst_base T ψ)))
      exact h2 ▸ c.fst.property
  have thinZ : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩) (k₁ l₁ : x ⟶ y), k₁ = l₁ := by
    intro b x y k₁ l₁
    exact Subsingleton.elim (α := x.down ⟶ y.down) k₁ l₁
  have hW_thin : ∀ (b : Scheme.{u}ᵒᵖ)
      (w₁ w₂ : W.W.toStack.toSchPseudofunctor.obj ⟨b⟩) (α β : w₁ ⟶ w₂), α = β := by
    intro b w₁ w₂ α β
    cases α; cases β
    congr 1
    exact Subsingleton.elim (α := w₁.obj.down ⟶ w₂.obj.down) _ _
  have hW_eq : ∀ (b : Scheme.{u}ᵒᵖ)
      (w₁ w₂ : W.W.toStack.toSchPseudofunctor.obj ⟨b⟩), (w₁ ⟶ w₂) → w₁ = w₂ := by
    intro b w₁ w₂ α
    have hobj : w₁.obj = w₂.obj := ULift.ext (Discrete.ext (hom_eq (yoneda.obj S) α.hom))
    cases w₁; cases w₂; cases hobj; rfl
  let pZ : StackInGroupoids.Hom (schemeStack Z) W.W.toStack :=
    { app := fun ⟨b⟩ =>
        Cat.Hom.ofFunctor
          { obj := fun φ => ⟨⟨⟨φ.down.as ≫ i⟩⟩, (hmem_iff b.unop (φ.down.as ≫ i)).2 ⟨φ.down.as, rfl⟩⟩
            map := fun {φ₁ φ₂} α => by
              have hφ : φ₁ = φ₂ := ULift.ext (Discrete.ext (Discrete.eq_of_hom α))
              subst hφ
              exact 𝟙 _
            map_id := fun _ => hW_thin b _ _ _ _
            map_comp := fun _ _ => hW_thin b _ _ _ _ }
      naturality := fun {b b'} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun φ => eqToIso (CategoryTheory.ObjectProperty.FullSubcategory.ext
            (ULift.ext (Discrete.ext (Category.assoc u.as.unop φ.down.as i)))))
          (fun _ => hW_thin b'.as _ _ _ _))
      naturality_naturality := fun _ => by ext x; exact hW_thin _ _ _ _ _
      naturality_id := fun _ => by ext x; exact hW_thin _ _ _ _ _
      naturality_comp := fun _ _ => by ext x; exact hW_thin _ _ _ _ _ }
  let liftZ (T : Scheme.{u}) (w : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) : T ⟶ Z :=
    Classical.choose ((hmem_iff T w.obj.down.as).1 w.property)
  have hliftZ (T : Scheme.{u}) (w : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) :
      liftZ T w ≫ i = w.obj.down.as :=
    Classical.choose_spec ((hmem_iff T w.obj.down.as).1 w.property)
  let pZInv : StackInGroupoids.Hom W.W.toStack (schemeStack Z) :=
    { app := fun ⟨b⟩ =>
        Cat.Hom.ofFunctor
          { obj := fun w => ⟨⟨liftZ b.unop w⟩⟩
            map := fun {w₁ w₂} α => by
              have hw := hW_eq b w₁ w₂ α
              subst hw
              exact 𝟙 _
            map_id := fun _ => thinZ b _ _ _ _
            map_comp := fun _ _ => thinZ b _ _ _ _ }
      naturality := fun {b b'} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun w => eqToIso (ULift.ext (Discrete.ext (by
            apply (cancel_mono i).mp
            calc liftZ b'.as.unop ((W.W.toStack.toSchPseudofunctor.map u).toFunctor.obj w) ≫ i
                = u.as.unop ≫ w.obj.down.as := hliftZ b'.as.unop _
              _ = u.as.unop ≫ (liftZ b.as.unop w ≫ i) := by rw [hliftZ]
              _ = (u.as.unop ≫ liftZ b.as.unop w) ≫ i := (Category.assoc _ _ _).symm))))
          (fun _ => thinZ b'.as _ _ _ _))
      naturality_naturality := fun _ => by ext x; exact thinZ _ _ _ _ _
      naturality_id := fun _ => by ext x; exact thinZ _ _ _ _ _
      naturality_comp := fun _ _ => by ext x; exact thinZ _ _ _ _ _ }
  have hpZ_rep : ∀ (P : ∀ {U V : Scheme.{u}}, (U ⟶ V) → Prop),
      (∀ (T : Scheme.{u}), P (𝟙 T)) →
      IsRepresentableWith (HoldsViaSome @P) pZ := by
    intro P hP
    refine ⟨(schemeStack Z).isGroupoid, W.W.toStack.isGroupoid, ?_⟩
    intro T t
    have thinT : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) (k l : x ⟶ y), k = l := by
      intro b x y k l
      exact Subsingleton.elim (α := x.down ⟶ y.down) k l
    have thinPB : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : Limits.CategoricalPullback (pZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
        (k l : x ⟶ y), k = l := by
      intro b x y k l
      apply Limits.CategoricalPullback.hom_ext
      · exact thinZ b _ _ k.fst l.fst
      · exact thinT b _ _ k.snd l.snd
    let F (b : Scheme.{u}ᵒᵖ) :
        (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (pZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun φ =>
          { fst := (pZInv.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj φ)
            snd := φ
            iso := eqToIso (CategoryTheory.ObjectProperty.FullSubcategory.ext
              (ULift.ext (Discrete.ext (hliftZ b.unop _)))) }
        map := fun {φ₁ φ₂} α => by
          have hφ : φ₁ = φ₂ := ULift.ext (Discrete.ext (Discrete.eq_of_hom α))
          subst hφ
          exact 𝟙 _
        map_id := fun _ => thinPB b _ _ _ _
        map_comp := fun _ _ => thinPB b _ _ _ _ }
    let G (b : Scheme.{u}ᵒᵖ) :
        Limits.CategoricalPullback (pZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
      { obj := fun x => x.snd
        map := fun α => α.snd
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    have hFeq : ∀ b : Scheme.{u}ᵒᵖ, (F b).IsEquivalence := fun b =>
      (CategoryTheory.Equivalence.mk (F b) (G b)
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => thinT b _ _ _ _))
        (NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso
          (eqToIso (ULift.ext (Discrete.ext (by
            apply (cancel_mono i).mp
            have h1 := hW_eq b _ _ x.iso.hom
            have h2 : x.fst.down.as ≫ i = ((t.app ⟨b⟩).toFunctor.obj x.snd).obj.down.as :=
              congrArg (fun w => w.obj.down.as) h1
            exact (hliftZ b.unop _).trans h2.symm))))
          (Iso.refl _) (hW_thin b _ _ _ _))
          (fun _ => thinPB b _ _ _ _))).isEquivalence_functor
    let RT : SpaceRep pZ t :=
      { space := yoneda.obj T
        isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj T
        equiv := F
        isEquivalence := hFeq
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun φ => Limits.CategoricalPullback.mkIso
              (eqToIso (ULift.ext (Discrete.ext (by
                apply (cancel_mono i).mp
                have ht_nat := hW_eq b' _ _ ((Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.app φ)
                have h1 : liftZ b'.unop ((t.app ⟨b'⟩).toFunctor.obj
                    (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj φ)) ≫ i =
                    (((t.app ⟨b'⟩).toFunctor.obj
                      (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj φ))).obj.down.as :=
                  hliftZ b'.unop _
                have h2 : (u.unop ≫ liftZ b.unop ((t.app ⟨b⟩).toFunctor.obj φ)) ≫ i =
                    u.unop ≫ ((t.app ⟨b⟩).toFunctor.obj φ).obj.down.as := by
                  rw [Category.assoc, hliftZ]
                exact h1.trans ((congrArg (fun w => w.obj.down.as) ht_nat).trans h2.symm)))))
              (Iso.refl _) (hW_thin b' _ _ _ _))
            (fun _ => thinPB b' _ _ _ _) }
    let π : EtalePresentation RT.space :=
      { U := T
        a := 𝟙 (yoneda.obj T)
        isEtaleAtlas := EtaleAtlas.of_isIso (𝟙 (yoneda.obj T)) }
    refine ⟨RT, π, ?_⟩
    have hpre : yoneda.preimage (π.a ≫ RT.toBase) = 𝟙 T := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage]
      ext b φ
      rfl
    rw [hpre]
    exact hP T
  have hpZ_et : IsRepresentableWith (HoldsViaSome @Etale) pZ := hpZ_rep _ (fun _ => inferInstance)
  have hpZ_surj : IsRepresentableWith (HoldsViaSome @Surjective) pZ :=
    hpZ_rep _ (fun _ => inferInstance)
  have hZ_red : AlgebraicGeometry.IsReduced Z := W.etaleAtlases_reduced Z pZ hpZ_et hpZ_surj
  let AZ : SmoothAtlas W.W.toStack.toSchPseudofunctor :=
    { U := Z
      map := pZ
      isSmooth := ⟨hpZ_et.1, hpZ_et.2.1, fun T q => by
        obtain ⟨R₀, π₀, hπ₀⟩ := hpZ_et.2.2 T q
        have : Etale (yoneda.preimage (π₀.a ≫ R₀.toBase)) := hπ₀
        exact ⟨R₀, π₀, inferInstance⟩⟩
      isSurjective := hpZ_surj }
  have hpZ_open : @IsOpenMap Z (StackPoints W.W.toStack) inferInstance
      (StackPoints.instTopologicalSpace W.W.toStack) (StackPoints.ofScheme pZ) :=
    (points_atlas_and_space_agreement.2 AZ).2.1
  have hpZ_surj_pts : Function.Surjective (StackPoints.ofScheme pZ) :=
    (points_atlas_and_space_agreement.2 AZ).2.2
  have hpZ_inj : Function.Injective (StackPoints.ofScheme pZ) := by
    intro z₁ z₂ hz
    let φS := StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
    have hcomp_pt : ∀ z : Z,
        StackPoints.ofScheme (pZ.vcomp incl) z = φS (i z) := by
      intro z
      refine Quot.sound ⟨Spec (Z.residueField z),
        ⟨Z.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (i.residueFieldMap z), ⟨eqToIso (ULift.ext (Discrete.ext (by
          change 𝟙 _ ≫ (Z.fromSpecResidueField z ≫ (𝟙 Z ≫ i)) =
            Spec.map (i.residueFieldMap z) ≫ (S.fromSpecResidueField (i z) ≫ 𝟙 S)
          simp)))⟩⟩
    have h1 : StackPoints.ofScheme (pZ.vcomp incl) z₁ =
        StackPoints.ofScheme (pZ.vcomp incl) z₂ := by
      change W.W.pointsMap (StackPoints.ofScheme pZ z₁) = W.W.pointsMap (StackPoints.ofScheme pZ z₂)
      exact congrArg W.W.pointsMap hz
    rw [hcomp_pt z₁, hcomp_pt z₂] at h1
    exact hi_cl.isClosedEmbedding.injective ((isHomeomorph_stackPointsOfScheme_id S).injective h1)
  have hZ_irr : IrreducibleSpace Z := by
    let : TopologicalSpace (StackPoints W.W.toStack) := StackPoints.instTopologicalSpace W.W.toStack
    have : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
    have hpre : PreirreducibleSpace Z := ⟨fun U V hU hV ⟨u, _, hu⟩ ⟨v, _, hv⟩ => by
      have hmeet := PreirreducibleSpace.isPreirreducible_univ
        (StackPoints.ofScheme pZ '' U) (StackPoints.ofScheme pZ '' V)
        (hpZ_open U hU) (hpZ_open V hV)
        ⟨StackPoints.ofScheme pZ u, trivial, u, hu, rfl⟩
        ⟨StackPoints.ofScheme pZ v, trivial, v, hv, rfl⟩
      obtain ⟨_, -, ⟨z₁, hz₁U, rfl⟩, ⟨z₂, hz₂V, hz12⟩⟩ := hmeet
      have : z₂ = z₁ := hpZ_inj hz12
      subst this
      exact ⟨z₂, trivial, hz₁U, hz₂V⟩⟩
    have hne : Nonempty Z := by
      obtain ⟨q⟩ := (inferInstance : Nonempty (StackPoints W.W.toStack))
      obtain ⟨z, _⟩ := hpZ_surj_pts q
      exact ⟨z⟩
    exact { toPreirreducibleSpace := hpre, toNonempty := hne }
  have hZ_int : AlgebraicGeometry.IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  exact ⟨{
    Z := Z
    i := i
    hi_cl := hi_cl
    hZ_int := hZ_int
    pZ := pZ
    pZInv := pZInv
    hpZ_et := hpZ_et
    hpZ_surj := hpZ_surj
    hpZ_incl := fun T φ => rfl
    hpZInv_eq := fun T w => hliftZ T w }⟩

private lemma coarseSpace_iso_scheme {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    (W : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (rep : SchemeClosedSubstackRep S W) :
    let X := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))
    let mW := selectedCoarseDenseAffineOpen X W
    ∃ (u : mW.1.left ⟶ AlgSpace.ofScheme.obj rep.Z),
      IsIso u ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (mW.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom u.hom)) rep.pZInv) := by
  intro X mW
  have : AlgebraicGeometry.IsClosedImmersion rep.i := rep.hi_cl
  have hCoarse := mW.2.2.2.2.2.2.2.1.1
  obtain ⟨u, hu_mod, hu_uniq⟩ := hCoarse (AlgSpace.ofScheme.obj rep.Z) rep.pZInv
  let v_hom : yoneda.obj rep.Z ⟶ mW.1.left.obj :=
    yonedaEquiv.symm (((mW.2.1.left.app ⟨op rep.Z⟩).toFunctor.obj
      ((rep.pZ.app ⟨op rep.Z⟩).toFunctor.obj ⟨⟨𝟙 rep.Z⟩⟩)).down.as)
  let v : AlgSpace.ofScheme.obj rep.Z ⟶ mW.1.left := ⟨v_hom⟩
  have hv_app : ∀ (T : Scheme.{u}) (φ : T ⟶ rep.Z),
      v.hom.app (op T) φ =
        ((mW.2.1.left.app ⟨op T⟩).toFunctor.obj
          ((rep.pZ.app ⟨op T⟩).toFunctor.obj ⟨⟨φ⟩⟩)).down.as := by
    intro T φ
    have h1 : v.hom.app (op T) φ =
        mW.1.left.obj.map φ.op (((mW.2.1.left.app ⟨op rep.Z⟩).toFunctor.obj
          ((rep.pZ.app ⟨op rep.Z⟩).toFunctor.obj ⟨⟨𝟙 rep.Z⟩⟩)).down.as) := by
      change (yonedaEquiv.symm _).app (op T) φ = _
      simp [yonedaEquiv_symm_app]
    have h2 : ((mW.2.1.left.app ⟨op T⟩).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
          ((rep.pZ.app ⟨op rep.Z⟩).toFunctor.obj ⟨⟨𝟙 rep.Z⟩⟩))).down.as =
        mW.1.left.obj.map φ.op (((mW.2.1.left.app ⟨op rep.Z⟩).toFunctor.obj
          ((rep.pZ.app ⟨op rep.Z⟩).toFunctor.obj ⟨⟨𝟙 rep.Z⟩⟩)).down.as) :=
      hom_eq mW.1.left.obj ((Cat.Hom.toNatIso (mW.2.1.left.naturality φ.op.toLoc)).hom.app _)
    have h3 : (W.W.toStack.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
          ((rep.pZ.app ⟨op rep.Z⟩).toFunctor.obj ⟨⟨𝟙 rep.Z⟩⟩) =
        (rep.pZ.app ⟨op T⟩).toFunctor.obj ⟨⟨φ⟩⟩ := by
      apply CategoryTheory.ObjectProperty.FullSubcategory.ext
      have hleft : ((W.W.toStack.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
          ((rep.pZ.app ⟨op rep.Z⟩).toFunctor.obj ⟨⟨𝟙 rep.Z⟩⟩)).obj = ⟨⟨φ ≫ (𝟙 rep.Z ≫ rep.i)⟩⟩ := by
        change ((X.X.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
          ((rep.pZ.app ⟨op rep.Z⟩).toFunctor.obj ⟨⟨𝟙 rep.Z⟩⟩).obj) = _
        rw [rep.hpZ_incl]
        rfl
      rw [hleft, rep.hpZ_incl, Category.id_comp]
    rw [h1, ← h2, h3]
  have hvu : v ≫ u = 𝟙 (AlgSpace.ofScheme.obj rep.Z) := by
    obtain ⟨modu⟩ := hu_mod
    apply CategoryTheory.ObjectProperty.hom_ext
    ext T φ
    let T' : Scheme.{u} := T.unop
    let φ' : T' ⟶ rep.Z := φ
    change u.hom.app (op T') (v.hom.app (op T') φ') = φ'
    rw [hv_app T' φ']
    have hmod_pt := hom_eq (yoneda.obj rep.Z)
      ((modu.app ⟨op T'⟩).toNatTrans.app ((rep.pZ.app ⟨op T'⟩).toFunctor.obj ⟨⟨φ'⟩⟩))
    have hpinv : ((rep.pZInv.app ⟨op T'⟩).toFunctor.obj
        ((rep.pZ.app ⟨op T'⟩).toFunctor.obj ⟨⟨φ'⟩⟩)).down.as = φ' := by
      apply (cancel_mono rep.i).mp
      rw [rep.hpZInv_eq T', rep.hpZ_incl T' φ']
    exact hmod_pt.trans hpinv
  have huv : u ≫ v = 𝟙 mW.1.left := by
    obtain ⟨modu⟩ := hu_mod
    have equalHom : ∀ (T : Scheme.{u})
        (p q₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} mW.1.left.obj).obj ⟨op T⟩)
        (α β : p ⟶ q₂), α = β := fun _ _ _ α β => Subsingleton.elim α β
    have hmod_uv : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mW.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom (u ≫ v).hom)) mW.2.1.left) := by
      refine ⟨{ app := fun ⟨⟨T⟩⟩ => Cat.Hom₂.ofNatTrans
                  { app := fun w => homOfEq mW.1.left.obj ?_
                    naturality := fun _ _ _ => equalHom T _ _ _ _ }
                naturality := fun {a b} f => by
                  rcases b with ⟨⟨T⟩⟩; ext x; exact equalHom T _ _ _ _ }⟩
      change v.hom.app (op T) (u.hom.app (op T)
        (((mW.2.1.left.app ⟨op T⟩).toFunctor.obj w).down.as)) =
        (((mW.2.1.left.app ⟨op T⟩).toFunctor.obj w).down.as)
      have hmod_pt := hom_eq (yoneda.obj rep.Z) ((modu.app ⟨op T⟩).toNatTrans.app w)
      change u.hom.app (op T) (((mW.2.1.left.app ⟨op T⟩).toFunctor.obj w).down.as) =
        ((rep.pZInv.app ⟨op T⟩).toFunctor.obj w).down.as at hmod_pt
      rw [hmod_pt, hv_app T]
      have hw : (rep.pZ.app ⟨op T⟩).toFunctor.obj
          ⟨⟨((rep.pZInv.app ⟨op T⟩).toFunctor.obj w).down.as⟩⟩ = w := by
        apply CategoryTheory.ObjectProperty.FullSubcategory.ext
        rw [rep.hpZ_incl]
        exact ULift.ext (Discrete.ext (rep.hpZInv_eq T w))
      rw [hw]
    have hmod_id : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mW.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom (𝟙 mW.1.left : mW.1.left ⟶ mW.1.left).hom))
        mW.2.1.left) := by
      refine ⟨{ app := fun ⟨⟨T⟩⟩ => Cat.Hom₂.ofNatTrans
                  { app := fun w => homOfEq mW.1.left.obj rfl
                    naturality := fun _ _ _ => equalHom T _ _ _ _ }
                naturality := fun {a b} f => by
                  rcases b with ⟨⟨T⟩⟩; ext x; exact equalHom T _ _ _ _ }⟩
    obtain ⟨f0, -, huniq⟩ := hCoarse mW.1.left mW.2.1.left
    exact (huniq (u ≫ v) hmod_uv).trans (huniq (𝟙 mW.1.left) hmod_id).symm
  exact ⟨u, ⟨⟨v, huv, hvu⟩⟩, hu_mod⟩

private lemma finrank_eq_of_square {P₁ Q₁ P₂ Q₂ : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral P₁] [AlgebraicGeometry.IsIntegral Q₁] [AlgebraicGeometry.IsIntegral P₂] [AlgebraicGeometry.IsIntegral Q₂]
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (eP : P₂ ⟶ P₁) (eQ : Q₂ ⟶ Q₁)
    [IsDominant f₁] [IsDominant f₂] [IsOpenImmersion eP] [IsDominant eP]
    [IsOpenImmersion eQ] [IsDominant eQ]
    (hsq : f₂ ≫ eQ = eP ≫ f₁) :
    (letI : Algebra Q₁.functionField P₁.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁).hom.toAlgebra;
      Module.finrank Q₁.functionField P₁.functionField) =
    (letI : Algebra Q₂.functionField P₂.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂).hom.toAlgebra;
      Module.finrank Q₂.functionField P₂.functionField) := by
  let : Algebra Q₁.functionField P₁.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁).hom.toAlgebra
  let : Algebra Q₂.functionField P₂.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂).hom.toAlgebra
  let σQ : Q₁.functionField ≃+* Q₂.functionField :=
    (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap eQ)).commRingCatIsoToRingEquiv
  let σP : P₁.functionField ≃+* P₂.functionField :=
    (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap eP)).commRingCatIsoToRingEquiv
  have hcomm_ff : ∀ x : Q₁.functionField,
      AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂ (σQ x) =
        σP (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁ x) := by
    intro x
    have hff : AlgebraicGeometry.Scheme.Hom.functionFieldMap (f₂ ≫ eQ) =
        AlgebraicGeometry.Scheme.Hom.functionFieldMap (eP ≫ f₁) := by simp only [hsq]
    rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at hff
    exact congrArg (fun φ : Q₁.functionField ⟶ P₂.functionField => φ x) hff
  have : RingHomInvPair σQ.toRingHom σQ.symm.toRingHom :=
    ⟨RingHom.ext fun x => σQ.symm_apply_apply x, RingHom.ext fun x => σQ.apply_symm_apply x⟩
  have : RingHomInvPair σQ.symm.toRingHom σQ.toRingHom :=
    ⟨RingHom.ext fun x => σQ.apply_symm_apply x, RingHom.ext fun x => σQ.symm_apply_apply x⟩
  let eLin : P₁.functionField ≃ₛₗ[σQ.toRingHom] P₂.functionField :=
    { toFun := σP
      invFun := σP.symm
      left_inv := σP.left_inv
      right_inv := σP.right_inv
      map_add' := σP.map_add
      map_smul' := fun r x => by
        change σP (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁ r * x) =
          AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂ (σQ r) * σP x
        rw [map_mul, hcomm_ff] }
  exact eLin.finrank_eqₛₗ

/-- For the map between scheme stacks induced by a scheme morphism, a morphism of stacks over the
base with dense image sends a generic point to the generic image point, and its coarse degree is
the scheme residue degree there. -/
@[blueprint "scheme_stack_single_generic_point_degree"]
theorem schemeStack_single_genericPoint_degree {K : Type u} [Field K]
    (S₁ S₂ : Scheme.{u}) [S₁.Over (Spec (.of K))] [S₂.Over (Spec (.of K))]
    (g : S₁ ⟶ S₂) [g.IsOver (Spec (.of K))] :
    let X := StackOver.ofAlgSpace
      (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))));
    let Y := StackOver.ofAlgSpace
      (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))));
    ∀ (gStack : StackOver.Hom X Y)
      (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map g))
      (W₁ : IntegralClosedSubstack X) (W₂ : IntegralClosedSubstack Y)
      (r : StackOver.Hom (W₁.W.toStackOver X) (W₂.W.toStackOver Y))
      (hfactor : Nonempty (((show W₁.W.toStack.toSchPseudofunctor ⟶
          W₂.W.toStack.toSchPseudofunctor from r.left) ≫
          (show W₂.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (W₂.W.inclusionOver Y).left)) ≅
        (show W₁.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W₁.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from gStack.left)))
      (hdense : @Dense (dmFiniteTypeProperStacks.points W₂.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology W₂.W.toStack)
        {y | ∃ a : StackFieldPoint W₁.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points W₂.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
      (d : ℕ) (hd : HasCoarseDegree W₁ W₂ r d)
      (U₁ : Scheme.{u}) (t₁ : StackInGroupoids.Hom (schemeStack U₁) W₁.W.toStack)
      (ht₁_etale : IsRepresentableWith (HoldsViaSome @Etale) t₁)
      (ht₁_surj : IsRepresentableWith (HoldsViaSome @Surjective) t₁)
      (ξ₁ : StackPoints X.X)
      (hξ₁ : closure {ξ₁} = Set.range (StackPoints.ofScheme
        (t₁.vcomp (W₁.W.inclusionOver X).left)))
      (U₂ : Scheme.{u}) (t₂ : StackInGroupoids.Hom (schemeStack U₂) W₂.W.toStack)
      (ht₂_etale : IsRepresentableWith (HoldsViaSome @Etale) t₂)
      (ht₂_surj : IsRepresentableWith (HoldsViaSome @Surjective) t₂),
      ∃ x : S₁,
      StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x = ξ₁ ∧
        closure (Set.singleton (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor) (g x))) =
          Set.range (StackPoints.ofScheme
            (t₂.vcomp (W₂.W.inclusionOver Y).left)) ∧
        g.residueDegree x = d ∧
        (W₂.dimension ≠ W₁.dimension → d = 0) := by
  classical
  intro X Y gStack hg_eq W₁ W₂ r hfactor hdense d hd U₁ t₁ ht₁_etale ht₁_surj ξ₁ hξ₁ U₂ t₂
    ht₂_etale ht₂_surj
  obtain ⟨rep₁⟩ := exists_schemeClosedSubstackRep S₁ W₁
  obtain ⟨rep₂⟩ := exists_schemeClosedSubstackRep S₂ W₂
  have : AlgebraicGeometry.IsClosedImmersion rep₁.i := rep₁.hi_cl
  have : AlgebraicGeometry.IsClosedImmersion rep₂.i := rep₂.hi_cl
  have : AlgebraicGeometry.IsIntegral rep₁.Z := rep₁.hZ_int
  have : AlgebraicGeometry.IsIntegral rep₂.Z := rep₂.hZ_int
  let φ₁ := StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor)
  let φ₂ := StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor)
  have hφ₁_homeo : IsHomeomorph φ₁ := isHomeomorph_stackPointsOfScheme_id S₁
  have hφ₂_homeo : IsHomeomorph φ₂ := isHomeomorph_stackPointsOfScheme_id S₂
  have hrange_eq : ∀ {S : Scheme.{u}} [S.Over (Spec (.of K))]
      (W : IntegralClosedSubstack (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
      (rep : SchemeClosedSubstackRep S W)
      (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
      (ht_et : IsRepresentableWith (HoldsViaSome @Etale) t)
      (ht_surj : IsRepresentableWith (HoldsViaSome @Surjective) t),
      letI : AlgebraicGeometry.IsIntegral rep.Z := rep.hZ_int
      Set.range (StackPoints.ofScheme (t.vcomp (W.W.inclusionOver _).left)) =
        closure (Set.singleton (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
          (rep.i (genericPoint rep.Z)))) := by
    intro S _ W rep U t ht_et ht_surj
    have : AlgebraicGeometry.IsIntegral rep.Z := rep.hZ_int
    have : AlgebraicGeometry.IsClosedImmersion rep.i := rep.hi_cl
    let AU : SmoothAtlas W.W.toStack.toSchPseudofunctor :=
      { U := U, map := t
        isSmooth := ⟨ht_et.1, ht_et.2.1, fun T q => by
          obtain ⟨R₀, π₀, hπ₀⟩ := ht_et.2.2 T q
          have : Etale (yoneda.preimage (π₀.a ≫ R₀.toBase)) := hπ₀
          exact ⟨R₀, π₀, inferInstance⟩⟩
        isSurjective := ht_surj }
    let AZ : SmoothAtlas W.W.toStack.toSchPseudofunctor :=
      { U := rep.Z, map := rep.pZ
        isSmooth := ⟨rep.hpZ_et.1, rep.hpZ_et.2.1, fun T q => by
          obtain ⟨R₀, π₀, hπ₀⟩ := rep.hpZ_et.2.2 T q
          have : Etale (yoneda.preimage (π₀.a ≫ R₀.toBase)) := hπ₀
          exact ⟨R₀, π₀, inferInstance⟩⟩
        isSurjective := rep.hpZ_surj }
    have ht_surj_pts : Function.Surjective (StackPoints.ofScheme t) :=
      (points_atlas_and_space_agreement.2 AU).2.2
    have hpZ_surj_pts : Function.Surjective (StackPoints.ofScheme rep.pZ) :=
      (points_atlas_and_space_agreement.2 AZ).2.2
    have hcomp_pt : ∀ z : rep.Z,
        StackPoints.ofScheme (rep.pZ.vcomp (W.W.inclusionOver _).left) z =
          StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
            (rep.i z) := by
      intro z
      refine Quot.sound ⟨Spec (rep.Z.residueField z),
        ⟨rep.Z.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (rep.i.residueFieldMap z), ⟨eqToIso (ULift.ext (Discrete.ext (by
          change 𝟙 _ ≫ (rep.Z.fromSpecResidueField z ≫
            ((rep.pZ.app ⟨op rep.Z⟩).toFunctor.obj ⟨⟨𝟙 rep.Z⟩⟩).obj.down.as) =
            Spec.map (rep.i.residueFieldMap z) ≫ (S.fromSpecResidueField (rep.i z) ≫ 𝟙 S)
          rw [rep.hpZ_incl]
          simp)))⟩⟩
    have h1 : Set.range (StackPoints.ofScheme (t.vcomp (W.W.inclusionOver _).left)) =
        Set.range (StackPoints.ofScheme (rep.pZ.vcomp (W.W.inclusionOver _).left)) := by
      ext q
      constructor
      · rintro ⟨u, rfl⟩
        obtain ⟨z, hz⟩ := hpZ_surj_pts (StackPoints.ofScheme t u)
        exact ⟨z, congrArg W.W.pointsMap hz⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨u, hu⟩ := ht_surj_pts (StackPoints.ofScheme rep.pZ z)
        exact ⟨u, congrArg W.W.pointsMap hu⟩
    have h2 : Set.range (StackPoints.ofScheme (rep.pZ.vcomp (W.W.inclusionOver _).left)) =
        (StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)) ''
          Set.range rep.i := by
      rw [← Set.range_comp]
      congr 1
      ext z
      exact hcomp_pt z
    have h3 : Set.range rep.i = closure {rep.i (genericPoint rep.Z)} := by
      have hcl := rep.hi_cl.isClosedEmbedding.closure_image_eq ({genericPoint rep.Z} : Set rep.Z)
      rw [Set.image_singleton, genericPoint_spec rep.Z, Set.image_univ] at hcl
      exact hcl.symm
    rw [h1, h2, h3, (isHomeomorph_stackPointsOfScheme_id S).image_closure, Set.image_singleton]
    rfl
  let gZ : rep₁.Z ⟶ rep₂.Z :=
    ((rep₂.pZInv.app ⟨op rep₁.Z⟩).toFunctor.obj
      ((r.left.app ⟨op rep₁.Z⟩).toFunctor.obj
        ((rep₁.pZ.app ⟨op rep₁.Z⟩).toFunctor.obj ⟨⟨𝟙 rep₁.Z⟩⟩))).down.as
  have hgZ_comm : gZ ≫ rep₂.i = rep₁.i ≫ g := by
    obtain ⟨efac⟩ := hfactor
    have h1 : gZ ≫ rep₂.i =
        (((r.left.app ⟨op rep₁.Z⟩).toFunctor.obj
          ((rep₁.pZ.app ⟨op rep₁.Z⟩).toFunctor.obj ⟨⟨𝟙 rep₁.Z⟩⟩))).obj.down.as :=
      rep₂.hpZInv_eq rep₁.Z _
    have h2 := hom_eq (yoneda.obj S₂)
      ((efac.hom.as.app ⟨op rep₁.Z⟩).toNatTrans.app
        ((rep₁.pZ.app ⟨op rep₁.Z⟩).toFunctor.obj ⟨⟨𝟙 rep₁.Z⟩⟩))
    have h3 : (((gStack.left.app ⟨op rep₁.Z⟩).toFunctor.obj
        (((W₁.W.inclusionOver X).left.app ⟨op rep₁.Z⟩).toFunctor.obj
          ((rep₁.pZ.app ⟨op rep₁.Z⟩).toFunctor.obj ⟨⟨𝟙 rep₁.Z⟩⟩)))).down.as = rep₁.i ≫ g := by
      rw [hg_eq]
      change ((rep₁.pZ.app ⟨op rep₁.Z⟩).toFunctor.obj ⟨⟨𝟙 rep₁.Z⟩⟩).obj.down.as ≫ g = rep₁.i ≫ g
      rw [rep₁.hpZ_incl]
      simp
    exact h1.trans (h2.trans h3)
  have hgZ_pt : ∀ (T : Scheme.{u}) (w : W₁.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
      ((rep₂.pZInv.app ⟨op T⟩).toFunctor.obj ((r.left.app ⟨op T⟩).toFunctor.obj w)).down.as =
        ((rep₁.pZInv.app ⟨op T⟩).toFunctor.obj w).down.as ≫ gZ := by
    intro T w
    obtain ⟨efac⟩ := hfactor
    apply (cancel_mono rep₂.i).mp
    erw [rep₂.hpZInv_eq, Category.assoc, hgZ_comm, ← Category.assoc, rep₁.hpZInv_eq]
    have h2 := hom_eq (yoneda.obj S₂) ((efac.hom.as.app ⟨op T⟩).toNatTrans.app w)
    have h3 : (((gStack.left.app ⟨op T⟩).toFunctor.obj
        (((W₁.W.inclusionOver X).left.app ⟨op T⟩).toFunctor.obj w))).down.as =
        w.obj.down.as ≫ g := by
      rw [hg_eq]; rfl
    exact h2.trans h3
  have hgZ_dom : IsDominant gZ := by
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro V hV hVne
    let AZ₂ : SmoothAtlas W₂.W.toStack.toSchPseudofunctor :=
      { U := rep₂.Z, map := rep₂.pZ
        isSmooth := ⟨rep₂.hpZ_et.1, rep₂.hpZ_et.2.1, fun T q => by
          obtain ⟨R₀, π₀, hπ₀⟩ := rep₂.hpZ_et.2.2 T q
          have : Etale (yoneda.preimage (π₀.a ≫ R₀.toBase)) := hπ₀
          exact ⟨R₀, π₀, inferInstance⟩⟩
        isSurjective := rep₂.hpZ_surj }
    have hpZ₂_open : @IsOpenMap rep₂.Z (StackPoints W₂.W.toStack) inferInstance
        (StackPoints.instTopologicalSpace W₂.W.toStack) (StackPoints.ofScheme rep₂.pZ) :=
      (points_atlas_and_space_agreement.2 AZ₂).2.1
    have hVimg_open : @IsOpen (StackPoints W₂.W.toStack)
        (StackPoints.instTopologicalSpace W₂.W.toStack) (StackPoints.ofScheme rep₂.pZ '' V) :=
      hpZ₂_open V hV
    have hVimg_ne : (StackPoints.ofScheme rep₂.pZ '' V).Nonempty := hVne.image _
    obtain ⟨q, hqImg, hqV⟩ :=
      @Dense.exists_mem_open _ (StackPoints.instTopologicalSpace W₂.W.toStack) _ hdense _
        hVimg_open hVimg_ne
    obtain ⟨z₂, hz₂V, hqz₂⟩ := hqV
    obtain ⟨a, ha_eq⟩ := hqImg
    obtain ⟨L, hL, ⟨eL⟩⟩ := a.isSpecOfField
    let _ := hL.toField
    let s₀ : a.S := eL.inv (Classical.arbitrary (PrimeSpectrum L))
    let ψ₁ : a.S ⟶ rep₁.Z := ((rep₁.pZInv.app ⟨op a.S⟩).toFunctor.obj a.x).down.as
    let ψ₂ : a.S ⟶ rep₂.Z := ((rep₂.pZInv.app ⟨op a.S⟩).toFunctor.obj
      ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x)).down.as
    have hψ_eq : ψ₂ = ψ₁ ≫ gZ := hgZ_pt a.S a.x
    have hpt_z₂ : StackPoints.ofScheme (rep₂.pZ.vcomp (W₂.W.inclusionOver Y).left) z₂ =
        φ₂ (rep₂.i z₂) := by
      refine Quot.sound ⟨Spec (rep₂.Z.residueField z₂),
        ⟨rep₂.Z.residueField z₂, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (rep₂.i.residueFieldMap z₂), ⟨eqToIso (ULift.ext (Discrete.ext (by
          change 𝟙 _ ≫ (rep₂.Z.fromSpecResidueField z₂ ≫
            ((rep₂.pZ.app ⟨op rep₂.Z⟩).toFunctor.obj ⟨⟨𝟙 rep₂.Z⟩⟩).obj.down.as) =
            Spec.map (rep₂.i.residueFieldMap z₂) ≫ (S₂.fromSpecResidueField (rep₂.i z₂) ≫ 𝟙 S₂)
          rw [rep₂.hpZ_incl]
          simp)))⟩⟩
    have hpt_a : W₂.W.pointsMap (Quot.mk _ ⟨a.S, a.isSpecOfField,
        (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) = φ₂ (rep₂.i (ψ₂ s₀)) := by
      have hcomp_s : a.S.fromSpecResidueField s₀ ≫ (ψ₂ ≫ rep₂.i) =
          Spec.map ((ψ₂ ≫ rep₂.i).residueFieldMap s₀) ≫ S₂.fromSpecResidueField (rep₂.i (ψ₂ s₀)) := by
        simp
      refine Quot.sound ⟨Spec (a.S.residueField s₀),
        ⟨a.S.residueField s₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        a.S.fromSpecResidueField s₀, Spec.map ((ψ₂ ≫ rep₂.i).residueFieldMap s₀), ⟨eqToIso (ULift.ext (Discrete.ext (by
          change a.S.fromSpecResidueField s₀ ≫ (((r.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj.down.as) =
            Spec.map ((ψ₂ ≫ rep₂.i).residueFieldMap s₀) ≫ (S₂.fromSpecResidueField (rep₂.i (ψ₂ s₀)) ≫ 𝟙 S₂)
          erw [← rep₂.hpZInv_eq a.S, Category.comp_id]
          exact hcomp_s)))⟩⟩
    have heq_S₂ : φ₂ (rep₂.i z₂) = φ₂ (rep₂.i (ψ₂ s₀)) := by
      rw [← hpt_z₂, ← hpt_a]
      exact congrArg W₂.W.pointsMap (hqz₂.trans ha_eq)
    have hz₂_eq : z₂ = gZ (ψ₁ s₀) := by
      have h1 := rep₂.hi_cl.isClosedEmbedding.injective (hφ₂_homeo.injective heq_S₂)
      rw [hψ_eq, Scheme.Hom.comp_apply] at h1
      exact h1
    exact ⟨z₂, hz₂V, ψ₁ s₀, hz₂_eq.symm⟩
  -- Compute `gZ.residueDegree (genericPoint rep₁.Z) = d` once for both Conjuncts 3 & 4.
  have hgZ_res : gZ.residueDegree (genericPoint rep₁.Z) = d := by
    obtain ⟨u₁, hu₁_iso, ⟨modu₁⟩⟩ := coarseSpace_iso_scheme S₁ W₁ rep₁
    obtain ⟨u₂, hu₂_iso, ⟨modu₂⟩⟩ := coarseSpace_iso_scheme S₂ W₂ rep₂
    have : IsIso u₁ := hu₁_iso
    have : IsIso u₂ := hu₂_iso
    obtain ⟨A, B, gAB, hAInt, hBInt, hgABDom, f, jA, jB, hfDense, ⟨modf⟩,
      hAAff, hANe, hBAff, hBNe, hjAOpen, hjADense, hjBOpen, hjBDense, hsq, hdeg⟩ := hd
    let mW₁ := selectedCoarseDenseAffineOpen X W₁
    let mW₂ := selectedCoarseDenseAffineOpen Y W₂
    have hfu : f.left.hom ≫ u₂.hom = u₁.hom ≫ yoneda.map gZ := by
      have equalHom : ∀ (T : Scheme.{u})
          (p q₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj rep₂.Z)).obj ⟨op T⟩)
          (α β : p ⟶ q₂), α = β := fun _ _ _ α β => Subsingleton.elim α β
      have hmod1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (mW₁.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom (f.left ≫ u₂).hom))
          (r.left.vcomp rep₂.pZInv)) := by
        refine ⟨{ app := fun ⟨⟨T⟩⟩ => Cat.Hom₂.ofNatTrans
                    { app := fun w => homOfEq (yoneda.obj rep₂.Z) ?_
                      naturality := fun _ _ _ => equalHom T _ _ _ _ }
                  naturality := fun {a b} φ => by
                    rcases b with ⟨⟨T⟩⟩; ext x; exact equalHom T _ _ _ _ }⟩
        have h1 := hom_eq mW₂.1.left.obj ((modf.app ⟨op T⟩).toNatTrans.app w)
        change f.left.hom.app (op T) (((mW₁.2.1.left.app ⟨op T⟩).toFunctor.obj w).down.as) =
          (((mW₂.2.1.left.app ⟨op T⟩).toFunctor.obj ((r.left.app ⟨op T⟩).toFunctor.obj w)).down.as) at h1
        have h2 := hom_eq (yoneda.obj rep₂.Z)
          ((modu₂.app ⟨op T⟩).toNatTrans.app ((r.left.app ⟨op T⟩).toFunctor.obj w))
        change u₂.hom.app (op T) (f.left.hom.app (op T)
          (((mW₁.2.1.left.app ⟨op T⟩).toFunctor.obj w).down.as)) =
          ((rep₂.pZInv.app ⟨op T⟩).toFunctor.obj ((r.left.app ⟨op T⟩).toFunctor.obj w)).down.as
        rw [h1]; exact h2
      have hmod2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (mW₁.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom (u₁ ≫ AlgSpace.ofScheme.map gZ).hom))
          (r.left.vcomp rep₂.pZInv)) := by
        refine ⟨{ app := fun ⟨⟨T⟩⟩ => Cat.Hom₂.ofNatTrans
                    { app := fun w => homOfEq (yoneda.obj rep₂.Z) ?_
                      naturality := fun _ _ _ => equalHom T _ _ _ _ }
                  naturality := fun {a b} φ => by
                    rcases b with ⟨⟨T⟩⟩; ext x; exact equalHom T _ _ _ _ }⟩
        have h1 := hom_eq (yoneda.obj rep₁.Z) ((modu₁.app ⟨op T⟩).toNatTrans.app w)
        change u₁.hom.app (op T) (((mW₁.2.1.left.app ⟨op T⟩).toFunctor.obj w).down.as) =
          ((rep₁.pZInv.app ⟨op T⟩).toFunctor.obj w).down.as at h1
        change (u₁.hom.app (op T) (((mW₁.2.1.left.app ⟨op T⟩).toFunctor.obj w).down.as)) ≫ gZ =
          ((rep₂.pZInv.app ⟨op T⟩).toFunctor.obj ((r.left.app ⟨op T⟩).toFunctor.obj w)).down.as
        rw [h1]
        exact (hgZ_pt T w).symm
      obtain ⟨h0, -, huniq⟩ := mW₁.2.2.2.2.2.2.2.1.1 (AlgSpace.ofScheme.obj rep₂.Z)
        (r.left.vcomp rep₂.pZInv)
      exact congrArg (·.hom) ((huniq _ hmod1).trans (huniq _ hmod2).symm)
    let eM₁ : mW₁.1.left.obj ≅ yoneda.obj rep₁.Z :=
      { hom := u₁.hom, inv := (inv u₁).hom
        hom_inv_id := congrArg (·.hom) (IsIso.hom_inv_id u₁)
        inv_hom_id := congrArg (·.hom) (IsIso.inv_hom_id u₁) }
    let eM₂ : mW₂.1.left.obj ≅ yoneda.obj rep₂.Z :=
      { hom := u₂.hom, inv := (inv u₂).hom
        hom_inv_id := congrArg (·.hom) (IsIso.hom_inv_id u₂)
        inv_hom_id := congrArg (·.hom) (IsIso.inv_hom_id u₂) }
    let jA' : A ⟶ rep₁.Z := yoneda.preimage (jA ≫ eM₁.hom)
    let jB' : B ⟶ rep₂.Z := yoneda.preimage (jB ≫ eM₂.hom)
    obtain ⟨hjA'_open, hjA'_dense⟩ := denseOpen_of_presheaf_iso jA eM₁ hjAOpen hjADense
    obtain ⟨hjB'_open, hjB'_dense⟩ := denseOpen_of_presheaf_iso jB eM₂ hjBOpen hjBDense
    have : IsOpenImmersion jA' := hjA'_open
    have : IsDominant jA' := ⟨hjA'_dense⟩
    have : IsOpenImmersion jB' := hjB'_open
    have : IsDominant jB' := ⟨hjB'_dense⟩
    have hsq_Z : gAB ≫ jB' = jA' ≫ gZ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_comp]
      change yoneda.map gAB ≫ yoneda.map (yoneda.preimage (jB ≫ eM₂.hom)) =
        yoneda.map (yoneda.preimage (jA ≫ eM₁.hom)) ≫ yoneda.map gZ
      rw [yoneda.map_preimage, yoneda.map_preimage]
      calc yoneda.map gAB ≫ (jB ≫ eM₂.hom)
          = (yoneda.map gAB ≫ jB) ≫ eM₂.hom := (Category.assoc _ _ _).symm
        _ = (jA ≫ f.left.hom) ≫ eM₂.hom := by rw [hsq]
        _ = jA ≫ (f.left.hom ≫ eM₂.hom) := Category.assoc _ _ _
        _ = jA ≫ (eM₁.hom ≫ yoneda.map gZ) := by rw [show f.left.hom ≫ eM₂.hom = eM₁.hom ≫ yoneda.map gZ from hfu]
        _ = (jA ≫ eM₁.hom) ≫ yoneda.map gZ := (Category.assoc _ _ _).symm
    have hfin_eq : (letI : Algebra rep₂.Z.functionField rep₁.Z.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap gZ).hom.toAlgebra;
        Module.finrank rep₂.Z.functionField rep₁.Z.functionField) = d :=
      (finrank_eq_of_square gZ gAB jA' jB' hsq_Z).trans hdeg
    have hfin_range : (letI : Algebra rep₂.Z.functionField rep₁.Z.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap gZ).hom.toAlgebra;
        Module.finrank rep₂.Z.functionField rep₁.Z.functionField) =
        Module.finrank (AlgebraicGeometry.Scheme.Hom.functionFieldMap gZ).hom.fieldRange rep₁.Z.functionField := by
      let : Algebra rep₂.Z.functionField rep₁.Z.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap gZ).hom.toAlgebra
      exact Algebra.finrank_eq_of_equiv_equiv
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap gZ).hom.rangeRestrictFieldEquiv
        (RingEquiv.refl _) (by
          ext c
          simp [RingHom.algebraMap_toAlgebra, Subfield.algebraMap_ofSubfield])
    exact gZ.finrank_fieldRange_functionFieldMap_eq_residueDegree.symm.trans
      (hfin_range.symm.trans hfin_eq)
  let x : S₁ := rep₁.i (genericPoint rep₁.Z)
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · let ξ₁' : StackPoints (schemeStack S₁) := ξ₁
    have hcl_eq : closure {ξ₁'} = closure {φ₁ x} :=
      hξ₁.trans (hrange_eq W₁ rep₁ U₁ t₁ ht₁_etale ht₁_surj)
    have hcl_S₁ : closure {hφ₁_homeo.homeomorph.symm ξ₁'} = closure {x} := by
      apply hφ₁_homeo.injective.image_injective
      rw [hφ₁_homeo.image_closure, hφ₁_homeo.image_closure, Set.image_singleton,
        Set.image_singleton]
      have h1 : φ₁ (hφ₁_homeo.homeomorph.symm ξ₁') = ξ₁' :=
        hφ₁_homeo.homeomorph.apply_symm_apply ξ₁'
      rw [h1]
      exact hcl_eq
    have hx_eq : hφ₁_homeo.homeomorph.symm ξ₁' = x := by
      have hspec1 : x ⤳ hφ₁_homeo.homeomorph.symm ξ₁' := by
        rw [specializes_iff_mem_closure, ← hcl_S₁]
        exact subset_closure rfl
      have hspec2 : hφ₁_homeo.homeomorph.symm ξ₁' ⤳ x := by
        rw [specializes_iff_mem_closure, hcl_S₁]
        exact subset_closure rfl
      exact (hspec2.antisymm hspec1).eq
    rw [← hx_eq]
    exact hφ₁_homeo.homeomorph.apply_symm_apply ξ₁'
  · have hgx : g x = rep₂.i (genericPoint rep₂.Z) := by
      dsimp only [x]
      rw [← Scheme.Hom.comp_apply rep₁.i g, ← hgZ_comm, Scheme.Hom.comp_apply gZ rep₂.i,
        gZ.genericPoint_eq_of_isDominant]
    rw [hgx]
    exact (hrange_eq W₂ rep₂ U₂ t₂ ht₂_etale ht₂_surj).symm
  · exact (Scheme.Hom.residueDegree_eq_of_comp_eq hgZ_comm (genericPoint rep₁.Z)).symm.trans hgZ_res
  · intro hdim
    by_contra hd0
    have hres_ne : gZ.residueDegree (genericPoint rep₁.Z) ≠ 0 := by rwa [hgZ_res]
    have hFT₁ := (closedSubstack_inherits_stack_properties X W₁).2.2
    have hFT₂ := (closedSubstack_inherits_stack_properties Y W₂).2.2
    have hLFT₁ : LocallyOfFiniteType (rep₁.i ≫ (S₁ ↘ Spec (.of K))) := by
      have h := chart_locallyOfFiniteType (W₁.W.toStackOver X) hFT₁ rep₁.Z rep₁.pZ rep₁.hpZ_et
      have heq : (W₁.W.toStackOver X).str ((rep₁.pZ.app ⟨op rep₁.Z⟩).toFunctor.obj ⟨⟨𝟙 rep₁.Z⟩⟩) =
          rep₁.i ≫ (S₁ ↘ Spec (.of K)) := by
        change ((rep₁.pZ.app ⟨op rep₁.Z⟩).toFunctor.obj ⟨⟨𝟙 rep₁.Z⟩⟩).obj.down.as ≫
          (S₁ ↘ Spec (.of K)) = _
        rw [rep₁.hpZ_incl]
        simp
      exact heq ▸ h
    have hLFT₂ : LocallyOfFiniteType (rep₂.i ≫ (S₂ ↘ Spec (.of K))) := by
      have h := chart_locallyOfFiniteType (W₂.W.toStackOver Y) hFT₂ rep₂.Z rep₂.pZ rep₂.hpZ_et
      have heq : (W₂.W.toStackOver Y).str ((rep₂.pZ.app ⟨op rep₂.Z⟩).toFunctor.obj ⟨⟨𝟙 rep₂.Z⟩⟩) =
          rep₂.i ≫ (S₂ ↘ Spec (.of K)) := by
        change ((rep₂.pZ.app ⟨op rep₂.Z⟩).toFunctor.obj ⟨⟨𝟙 rep₂.Z⟩⟩).obj.down.as ≫
          (S₂ ↘ Spec (.of K)) = _
        rw [rep₂.hpZ_incl]
        simp
      exact heq ▸ h
    let : rep₁.Z.Over (Spec (.of K)) := ⟨rep₁.i ≫ (S₁ ↘ Spec (.of K))⟩
    let : rep₂.Z.Over (Spec (.of K)) := ⟨rep₂.i ≫ (S₂ ↘ Spec (.of K))⟩
    have : LocallyOfFiniteType (rep₁.Z ↘ Spec (.of K)) := hLFT₁
    have : LocallyOfFiniteType (rep₂.Z ↘ Spec (.of K)) := hLFT₂
    have : gZ.IsOver (Spec (.of K)) := ⟨by
      change gZ ≫ (rep₂.i ≫ (S₂ ↘ Spec (.of K))) = rep₁.i ≫ (S₁ ↘ Spec (.of K))
      rw [← Category.assoc, hgZ_comm, Category.assoc]
      simp⟩
    have hht := height_apply_eq_height_of_residueDegree_ne_zero K gZ hres_ne
    rw [gZ.genericPoint_eq_of_isDominant] at hht
    have hht' : (Order.height (genericPoint rep₂.Z) : WithBot ℕ∞) =
        (Order.height (genericPoint rep₁.Z) : WithBot ℕ∞) := congrArg WithBot.some hht
    rw [height_eq_topologicalKrullDim_closure_singleton,
      height_eq_topologicalKrullDim_closure_singleton] at hht'
    have hdimZ₂ : topologicalKrullDim rep₂.Z = topologicalKrullDim rep₁.Z := by
      rw [← (Homeomorph.Set.univ rep₂.Z).isHomeomorph.topologicalKrullDim_eq,
        ← (Homeomorph.Set.univ rep₁.Z).isHomeomorph.topologicalKrullDim_eq,
        ← genericPoint_spec rep₂.Z, ← genericPoint_spec rep₁.Z]
      exact hht'
    have hW₁dim : topologicalKrullDim rep₁.Z = W₁.dimension :=
      W₁.dimension_eq_atlas rep₁.Z rep₁.pZ rep₁.hpZ_et rep₁.hpZ_surj
    have hW₂dim : topologicalKrullDim rep₂.Z = W₂.dimension :=
      W₂.dimension_eq_atlas rep₂.Z rep₂.pZ rep₂.hpZ_et rep₂.hpZ_surj
    exact hdim (hW₂dim.symm.trans (hdimZ₂.trans hW₁dim))

end HodgeAtoms.Stack
