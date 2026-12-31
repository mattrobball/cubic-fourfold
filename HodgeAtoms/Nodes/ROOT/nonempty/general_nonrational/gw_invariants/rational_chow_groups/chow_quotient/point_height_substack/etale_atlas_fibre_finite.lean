module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.compact_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Discreteness of the point space of the pullback of an étale algebraic space over a field
along an open immersion. -/
private theorem points_discreteTopology_of_etale_over_field {X : SchemePresheaf.{u}}
    {U V K : Scheme.{u}} (f : X ⟶ yoneda.obj U) (q : X ⟶ yoneda.obj K)
    (j : V ⟶ U) [IsOpenImmersion j] [IsLocallyArtinian K]
    (π : EtalePresentation X) (hq : Etale (yoneda.preimage (π.a ≫ q))) :
    DiscreteTopology (Points (pullback f (yoneda.map j))) := by
  classical
  have pcomp : ∀ {A₁ A₂ A₃ : SchemePresheaf.{u}} (φ : A₁ ⟶ A₂) (ψ : A₂ ⟶ A₃) (p : Points A₁),
      Points.map (φ ≫ ψ) p = Points.map ψ (Points.map φ p) := by
    exact pointsMap_comp
  have schemePoint_map : ∀ {S₁ S₂ : Scheme.{u}} (m : S₁ ⟶ S₂) (y : S₁),
      Points.map (yoneda.map m) (schemePoint S₁ y) = schemePoint S₂ (m y) := by
    intro S₁ S₂ m y
    simp only [schemePoint, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (S₁.residueField y), ⟨S₁.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (m.residueFieldMap y), ?_⟩
    change 𝟙 _ ≫ (S₁.fromSpecResidueField y ≫ m) =
      Spec.map (m.residueFieldMap y) ≫ S₂.fromSpecResidueField (m y)
    simp
  let u_U : π.U ⟶ U := yoneda.preimage (π.a ≫ f)
  have hu_U : yoneda.map u_U = π.a ≫ f := yoneda.map_preimage _
  let q_U : π.U ⟶ K := yoneda.preimage (π.a ≫ q)
  have : Etale q_U := hq
  let E : Scheme.{u} := pullback u_U j
  let e₁ : E ⟶ π.U := pullback.fst u_U j
  let e₂ : E ⟶ V := pullback.snd u_U j
  have : IsOpenImmersion e₁ := MorphismProperty.pullback_fst u_U j inferInstance
  have : Etale (e₁ ≫ q_U) := inferInstance
  have : IsLocallyArtinian E := IsLocallyArtinian.of_locallyQuasiFinite (e₁ ≫ q_U)
  have : DiscreteTopology E := IsLocallyArtinian.discreteTopology
  let P : SchemePresheaf.{u} := pullback f (yoneda.map j)
  let a_P : yoneda.obj E ⟶ P := pullback.lift (yoneda.map e₁ ≫ π.a) (yoneda.map e₂) (by
    rw [Category.assoc, ← hu_U, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg yoneda.map pullback.condition)
  rw [discreteTopology_iff_forall_isOpen]
  intro A
  rw [isOpen_iSup_iff]
  intro S
  rw [isOpen_iSup_iff]
  intro g
  rw [isOpen_coinduced]
  let g₁ : yoneda.obj S ⟶ X := g ≫ pullback.fst f (yoneda.map j)
  let g₂ : S ⟶ V := yoneda.preimage (g ≫ pullback.snd f (yoneda.map j))
  have hg₂ : yoneda.map g₂ = g ≫ pullback.snd f (yoneda.map j) := yoneda.map_preimage _
  let hrep := π.isEtaleAtlas.relativelyRepresentable
  let Q : Scheme.{u} := hrep.pullback g₁
  let h₁ : Q ⟶ π.U := hrep.fst' g₁
  let f₂ : Q ⟶ S := hrep.snd g₁
  have hf₂_et : Etale f₂ := π.isEtaleAtlas.etale_snd g₁
  have hf₂_surj : Surjective f₂ := π.isEtaleAtlas.surjective_snd g₁
  have hsq : IsPullback (yoneda.map h₁) (yoneda.map f₂) π.a g₁ := hrep.isPullback' g₁
  have hcond : h₁ ≫ u_U = (f₂ ≫ g₂) ≫ j := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hu_U, hg₂, ← Category.assoc,
      hsq.w, Category.assoc, Category.assoc]
    exact congrArg (yoneda.map f₂ ≫ g ≫ ·) pullback.condition
  let f₁ : Q ⟶ E := pullback.lift h₁ (f₂ ≫ g₂) hcond
  have hf_comm : yoneda.map f₁ ≫ a_P = yoneda.map f₂ ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← Functor.map_comp,
        pullback.lift_fst, hsq.w, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, ← Functor.map_comp, pullback.lift_snd,
        Functor.map_comp, hg₂, Category.assoc]
  have hpre_eq : (fun y : S => Points.map g (schemePoint S y)) ⁻¹' A =
      f₂ '' (f₁ ⁻¹' ((fun z : E => Points.map a_P (schemePoint E z)) ⁻¹' A)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨q₀, rfl⟩ := hf₂_surj.surj y
      refine ⟨q₀, ?_, rfl⟩
      change Points.map a_P (schemePoint E (f₁ q₀)) ∈ A
      rw [← schemePoint_map f₁ q₀, ← pcomp, hf_comm, pcomp, schemePoint_map f₂ q₀]
      exact hy
    · rintro ⟨q₀, hq₀, rfl⟩
      change Points.map g (schemePoint S (f₂ q₀)) ∈ A
      rw [← schemePoint_map f₂ q₀, ← pcomp, ← hf_comm, pcomp, schemePoint_map f₁ q₀]
      exact hq₀
  rw [hpre_eq]
  have : Etale f₂ := hf₂_et
  exact f₂.isOpenMap _ (isOpen_discrete _ |>.preimage f₁.continuous)

/-- The functor on categorical pullbacks induced by precomposition with `stA`, `stB`. -/
private def twoFibreProductCompFunctor {X : StackInGroupoids.{u}}
    {U K T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) X)
    (tK : StackInGroupoids.Hom (schemeStack K) X)
    (stA : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (stB : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack K).toSchPseudofunctor) :
    ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback ((stA.vcomp t).app ⟨b⟩).toFunctor
          ((stB.vcomp tK).app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (t.app ⟨b⟩).toFunctor (tK.app ⟨b⟩).toFunctor :=
  fun b =>
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
      (((CategoricalPullback.CatCommSqOver.transform _).obj
        ({ left := (stA.app ⟨b⟩).toFunctor
           base := 𝟭 _
           right := (stB.app ⟨b⟩).toFunctor
           squareLeft := ⟨Functor.rightUnitor _⟩
           squareRight := ⟨Functor.rightUnitor _⟩ } :
          CatCospanTransform ((stA.vcomp t).app ⟨b⟩).toFunctor ((stB.vcomp tK).app ⟨b⟩).toFunctor
            (t.app ⟨b⟩).toFunctor (tK.app ⟨b⟩).toFunctor)).obj
        ((CategoricalPullback.toCatCommSqOver _ _ _).obj (𝟭 _)))

/-- Compatibility of the two-fibre-product map with precomposition: the functor
`twoFibreProductCompFunctor` commutes with `TauCeti.Stack.twoFiberProduct.map`. -/
private def twoFibreProductCompFunctor_iso {X : StackInGroupoids.{u}}
    {U K T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) X)
    (tK : StackInGroupoids.Hom (schemeStack K) X)
    (stA : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (stB : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack K).toSchPseudofunctor) :
    ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (stA.vcomp t) (stB.vcomp tK) u ⋙
          twoFibreProductCompFunctor t tK stA stB b' ≅
        twoFibreProductCompFunctor t tK stA stB b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t tK u := by
  intro b b' u
  let aT : StackInGroupoids.Hom (schemeStack T) X := stA.vcomp t
  let bT : StackInGroupoids.Hom (schemeStack T) X := stB.vcomp tK
  let C : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (aT.app ⟨b⟩).toFunctor (bT.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (t.app ⟨b⟩).toFunctor (tK.app ⟨b⟩).toFunctor :=
    twoFibreProductCompFunctor t tK stA stB
  refine CategoricalPullback.mkNatIso
    (Functor.isoWhiskerLeft (CategoricalPullback.π₁ _ _) (Cat.Hom.toNatIso (stA.naturality u.toLoc)))
    (Functor.isoWhiskerLeft (CategoricalPullback.π₂ _ _) (Cat.Hom.toNatIso (stB.naturality u.toLoc))) ?_
  ext c
  have HA' : (aT.naturality u.toLoc).hom.toNatTrans.app c.fst =
      (t.app ⟨b'⟩).toFunctor.map ((stA.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
        (t.naturality u.toLoc).hom.toNatTrans.app ((stA.app ⟨b⟩).toFunctor.obj c.fst) :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app stA t u.toLoc c.fst
  have HB := Pseudofunctor.StrongTrans.comp_naturality_hom_app stB tK u.toLoc c.snd
  have keyB : (tK.naturality u.toLoc).inv.toNatTrans.app ((stB.app ⟨b⟩).toFunctor.obj c.snd) =
      (bT.naturality u.toLoc).inv.toNatTrans.app c.snd ≫
        (tK.app ⟨b'⟩).toFunctor.map ((stB.naturality u.toLoc).hom.toNatTrans.app c.snd) := by
    let IA := (Cat.Hom.toNatIso (bT.naturality u.toLoc)).app c.snd
    let IB := (Cat.Hom.toNatIso (tK.naturality u.toLoc)).app ((stB.app ⟨b⟩).toFunctor.obj c.snd)
    show IB.inv = IA.inv ≫
      (tK.app ⟨b'⟩).toFunctor.map ((stB.naturality u.toLoc).hom.toNatTrans.app c.snd)
    exact ((Iso.inv_comp_eq IA).mpr ((Iso.eq_comp_inv IB).mpr HB.symm)).symm
  have hC_iso : ∀ {s : Scheme.{u}ᵒᵖ}
      (x : CategoricalPullback (aT.app ⟨s⟩).toFunctor (bT.app ⟨s⟩).toFunctor),
      ((C s).obj x).iso.hom = x.iso.hom := by
    intro s x
    dsimp [C, twoFibreProductCompFunctor]
    simp
    change 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ = x.iso.hom
    rw [Category.id_comp, Category.comp_id]
  have hiso1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t tK u).obj ((C b).obj c)).iso.hom =
      (t.naturality u.toLoc).hom.toNatTrans.app ((stA.app ⟨b⟩).toFunctor.obj c.fst) ≫
        (X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
        (tK.naturality u.toLoc).inv.toNatTrans.app ((stB.app ⟨b⟩).toFunctor.obj c.snd) := by
    have h := (show ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t tK u).obj ((C b).obj c)).iso.hom =
        (t.naturality u.toLoc).hom.toNatTrans.app ((C b).obj c).fst ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((C b).obj c).iso.hom ≫
          (tK.naturality u.toLoc).inv.toNatTrans.app ((C b).obj c).snd by
      rfl)
    rw [h, hC_iso c]
    rfl
  have hiso2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aT bT u).obj c).iso.hom =
      (aT.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
        (X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
        (bT.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    rfl
  simp only [Functor.comp_obj, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.isoWhiskerLeft_hom, Category.id_comp, Category.comp_id]
  change (t.app ⟨b'⟩).toFunctor.map ((stA.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t tK u).obj ((C b).obj c)).iso.hom =
    ((C b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aT bT u).obj c)).iso.hom ≫
      (tK.app ⟨b'⟩).toFunctor.map ((stB.naturality u.toLoc).hom.toNatTrans.app c.snd)
  rw [hC_iso, hiso1, hiso2, keyB, HA']
  exact ((Category.assoc _ _ _).trans
    ((congrArg _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _))).symm

/-- For an étale scheme atlas `t : U → Z` of a separated Deligne–Mumford stack of finite type over
a scheme, each point of `|Z|` is the image of only finitely many points of any
quasi-compact open subset of `U`. -/
@[blueprint "dm_etale_atlas_fibre_finite"]
theorem etaleAtlas_fibre_inter_finite {B : Scheme.{u}} (Z : StackOver B)
    (_hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    {U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) Z.X)
    (_ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (W : U.Opens) (_hW : IsCompact (W : Set U)) (y : StackPoints Z.X) :
    {u : U | u ∈ W ∧ StackPoints.ofScheme t u = y}.Finite := by
  classical
  by_cases hy : {u : U | u ∈ W ∧ StackPoints.ofScheme t u = y}.Nonempty
  · obtain ⟨x, _, hx⟩ := hy
    have hxy : StackPoints.ofScheme t x = y := hx
    subst y
    let V : Scheme.{u} := W.toScheme
    let j : V ⟶ U := W.ι
    have : CompactSpace V := isCompact_iff_compactSpace.mp _hW
    suffices hVfin : {v : V | StackPoints.ofScheme t (j v) = StackPoints.ofScheme t x}.Finite by
      refine (hVfin.image j).subset ?_
      rintro u ⟨huW, hu⟩
      exact ⟨⟨u, huW⟩, hu, rfl⟩
    have pcomp : ∀ {A₁ A₂ A₃ : SchemePresheaf.{u}} (φ : A₁ ⟶ A₂) (ψ : A₂ ⟶ A₃) (p : Points A₁),
        Points.map (φ ≫ ψ) p = Points.map ψ (Points.map φ p) := by
      exact pointsMap_comp
    have pcont : ∀ {A₁ A₂ : SchemePresheaf.{u}} (φ : A₁ ⟶ A₂), Continuous (Points.map φ) := by
      intro A₁ A₂ φ
      refine continuous_iSup_dom.2 fun S => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      have hfun : (Points.map φ ∘ fun y : S => Points.map u (schemePoint S y)) =
          fun y : S => Points.map (u ≫ φ) (schemePoint S y) :=
        funext fun y => (pcomp u φ _).symm
      rw [hfun]
      exact continuous_iSup_rng (i := S)
        (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
    have fieldPoints : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
      intro S hS
      obtain ⟨F, hF, ⟨e⟩⟩ := hS
      let _ := hF.toField
      let e : S ≅ Spec (CommRingCat.of F) := e
      refine ⟨⟨fun s₁ s₂ => ?_⟩, ⟨e.inv default⟩⟩
      rw [← Scheme.hom_inv_apply e s₁, ← Scheme.hom_inv_apply e s₂,
        Subsingleton.elim (e.hom s₁) (e.hom s₂)]
    have schemePoint_inj : ∀ {S : Scheme.{u}}, Function.Injective (schemePoint S) := by
      intro S
      let ptS : ∀ a : FieldPoint (yoneda.obj S), a.S := fun a =>
        Classical.choice (fieldPoints a.isSpecOfField).2
      have hptS : ∀ (a : FieldPoint (yoneda.obj S)) (s : a.S), s = ptS a := fun a s =>
        (fieldPoints a.isSpecOfField).1.elim _ _
      let r : Points (yoneda.obj S) → S := Points.lift (fun a => (show a.S ⟶ S from a.x) (ptS a)) (by
        rintro a b ⟨L, hL, i, j', hij⟩
        obtain ⟨l₀⟩ := (fieldPoints hL).2
        have h₀ : i ≫ (show a.S ⟶ S from a.x) = j' ≫ (show b.S ⟶ S from b.x) := hij
        have h' := congrArg (fun φ : L ⟶ S => φ l₀) h₀
        simp only [Scheme.Hom.comp_apply] at h'
        dsimp only
        rw [← hptS a (i l₀), ← hptS b (j' l₀), h'])
      refine Function.LeftInverse.injective (g := r) fun y => ?_
      simp only [r, schemePoint, Points.lift_mk]
      exact Scheme.fromSpecResidueField_apply y _
    have hstr_iso : ∀ {S : Scheme.{u}} {y₁ y₂ : Z.X.toSchPseudofunctor.obj (.mk (op S))},
        (y₁ ≅ y₂) → Z.str y₁ = Z.str y₂ := by
      intro S y₁ y₂ e
      exact hom_eq (yoneda.obj B) ((Z.toBase.app (.mk (op S))).toFunctor.map e.hom)
    have hstr_app : ∀ {S₁ S₂ : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack S₂) Z.X)
        (g : S₁ ⟶ S₂),
        Z.str ((p.app (.mk (op S₁))).toFunctor.obj ⟨⟨g⟩⟩) =
          g ≫ Z.str ((p.app (.mk (op S₂))).toFunctor.obj ⟨⟨𝟙 S₂⟩⟩) := by
      intro S₁ S₂ p g
      let id2 : (schemeStack S₂).toSchPseudofunctor.obj (.mk (op S₂)) := ⟨⟨𝟙 S₂⟩⟩
      let e1 : ((p.app (.mk (op S₁))).toFunctor.obj ⟨⟨g⟩⟩) ≅
          (Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((p.app (.mk (op S₂))).toFunctor.obj id2) :=
        (p.app (.mk (op S₁))).toFunctor.mapIso
            (eqToIso (show (⟨⟨g⟩⟩ : (schemeStack S₂).toSchPseudofunctor.obj (.mk (op S₁))) =
              ⟨⟨g ≫ 𝟙 S₂⟩⟩ by simp)) ≪≫
          (Cat.Hom.toNatIso (p.naturality g.op.toLoc)).app id2
      have h1 : Z.str ((p.app (.mk (op S₁))).toFunctor.obj ⟨⟨g⟩⟩) =
          Z.str ((Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((p.app (.mk (op S₂))).toFunctor.obj id2)) := hstr_iso e1
      have h2 : Z.str ((Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((p.app (.mk (op S₂))).toFunctor.obj id2)) =
          g ≫ Z.str ((p.app (.mk (op S₂))).toFunctor.obj id2) := by
        have hnat := hom_eq (yoneda.obj B)
          ((Cat.Hom.toNatIso (Z.toBase.naturality g.op.toLoc)).app
            ((p.app (.mk (op S₂))).toFunctor.obj id2)).hom
        exact hnat.trans (pt_map (yoneda.obj B) g _)
      exact h1.trans h2
    -- Use the residue field of a point over y to form the represented fibre.
    let K : Scheme.{u} := Spec (U.residueField x)
    let cx : K ⟶ U := U.fromSpecResidueField x
    let tK : StackInGroupoids.Hom (schemeStack K) Z.X :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map cx)).vcomp t
    let strU : U ⟶ B := Z.str ((t.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)
    let strV : V ⟶ B := j ≫ strU
    let strK : K ⟶ B := cx ≫ strU
    let T : Scheme.{u} := pullback strV strK
    let pV : T ⟶ V := pullback.fst strV strK
    let pK : T ⟶ K := pullback.snd strV strK
    let stA : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (pV ≫ j))
    let stB : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack K).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map pK)
    let aT : StackInGroupoids.Hom (schemeStack T) Z.X := stA.vcomp t
    let bT : StackInGroupoids.Hom (schemeStack T) Z.X := stB.vcomp tK
    have hstr_eq :
        Z.str ((aT.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) =
          Z.str ((bT.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
      have ha : Z.str ((aT.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) = pV ≫ strV := by
        change Z.str ((t.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T ≫ pV ≫ j⟩⟩) = _
        rw [Category.id_comp, hstr_app t (pV ≫ j), Category.assoc]
      have hb : Z.str ((bT.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) = pK ≫ strK := by
        change Z.str ((t.app (.mk (op T))).toFunctor.obj ⟨⟨(𝟙 T ≫ pK) ≫ cx⟩⟩) = _
        rw [Category.id_comp, hstr_app t (pK ≫ cx), Category.assoc]
      rw [ha, hb]
      exact pullback.condition
    obtain ⟨R_U, π_U, hπ_U_et⟩ := _ht.2.2 K tK
    obtain ⟨R_T, _⟩ := (_hZ.2.1.1.diagonal T aT).2.2 T bT
    have hqc_T : IsQuasiCompactHom R_T.isomToBase := (_hZ.2.1.2 T aT bT hstr_eq R_T).2.1.1
    let P : SchemePresheaf.{u} := pullback R_U.toSource (yoneda.map j)
    have hT_comp : CompactSpace T := by
      have hstrK_qc : QuasiCompact strK := by
        refine ⟨fun U' _ _ => ?_⟩
        rcases Set.eq_empty_or_nonempty (strK ⁻¹' U') with h | h
        · rw [h]; exact isCompact_empty
        · have huniv : strK ⁻¹' U' = Set.univ := by
            ext t
            simp only [Set.mem_preimage, Set.mem_univ, iff_true]
            obtain ⟨s, hs⟩ := h
            have hts : t = s := Subsingleton.elim t s
            rw [hts]; exact hs
          rw [huniv]
          exact Set.Finite.isCompact Set.finite_univ
      have pV_qc : QuasiCompact pV := inferInstance
      exact QuasiCompact.compactSpace_of_compactSpace pV
    have hIsom_comp : CompactSpace (Points R_T.isomSpace) :=
      compactSpace_points_of_isQuasiCompactHom R_T.isomToBase hqc_T
    -- The diagonal isomorphism space over V ×_B K covers the restricted fibre.
    have hP_comp : CompactSpace (Points P) := by
      let mk : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, F.obj b →
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ := fun y => ⟨⟨y⟩⟩
      let C : ∀ b : Scheme.{u}ᵒᵖ,
          CategoricalPullback (aT.app ⟨b⟩).toFunctor (bT.app ⟨b⟩).toFunctor ⥤
            CategoricalPullback (t.app ⟨b⟩).toFunctor (tK.app ⟨b⟩).toFunctor :=
        twoFibreProductCompFunctor t tK stA stB
      have hc : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aT bT u ⋙ C b' ≅ C b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t tK u :=
        twoFibreProductCompFunctor_iso t tK stA stB
      have hRU : ∀ b, (R_U.equiv b).IsEquivalence := R_U.isEquivalence
      let EU (b : Scheme.{u}ᵒᵖ) := (R_U.equiv b).asEquivalence
      let ι_eq : R_T.isomSpace ⟶ R_T.space := equalizer.ι R_T.toSource R_T.toBase
      let k₀ (b : Scheme.{u}ᵒᵖ) (z : R_T.isomSpace.obj b) :=
        (EU b).inverse.obj ((C b).obj ((R_T.equiv b).obj (mk (ι_eq.app b z))))
      let φ₁ : R_T.isomSpace ⟶ R_U.space :=
        { app := fun b => TypeCat.ofHom fun z => pt R_U.space (T := b.unop) (k₀ b z)
          naturality := by
            intro b b' u
            ext z
            have hnat_ι : R_T.space.map u (ι_eq.app b z) = ι_eq.app b' (R_T.isomSpace.map u z) := by
              simp
            let i₁ := (R_U.naturality u).app (k₀ b z)
            let i₂ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t tK u).mapIso
              ((EU b).counitIso.app ((C b).obj ((R_T.equiv b).obj (mk (ι_eq.app b z)))))
            let i₃ := ((hc u).app ((R_T.equiv b).obj (mk (ι_eq.app b z)))).symm
            let i₄ := (C b').mapIso ((R_T.naturality u).app (mk (ι_eq.app b z))).symm
            let i₅ := (C b').mapIso ((R_T.equiv b').mapIso
              (eqToIso (congrArg mk hnat_ι)))
            let i₆ := ((EU b').counitIso.app
              ((C b').obj ((R_T.equiv b').obj (mk (ι_eq.app b' (R_T.isomSpace.map u z)))))).symm
            exact ((hom_eq R_U.space ((R_U.equiv b').preimage
              (i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄ ≪≫ i₅ ≪≫ i₆).hom)).symm.trans (pt_map R_U.space u.unop _)) }
      let φ₂ : R_T.isomSpace ⟶ yoneda.obj V := R_T.isomToBase ≫ yoneda.map pV
      have hφ_comm : φ₁ ≫ R_U.toSource = φ₂ ≫ yoneda.map j := by
        ext b z
        have h1 : R_U.toSource.app b (φ₁.app b z) =
            (R_T.toSource.app b (ι_eq.app b z)) ≫ (pV ≫ j) :=
          hom_eq (yoneda.obj U)
            ((EU b).counitIso.app ((C b).obj ((R_T.equiv b).obj (mk (ι_eq.app b z))))).hom.fst
        have heq_sb : R_T.toSource.app b (ι_eq.app b z) = R_T.toBase.app b (ι_eq.app b z) :=
          congrArg (fun f : R_T.isomSpace.obj b ⟶ (yoneda.obj T).obj b => f z)
            (congr_app (equalizer.condition R_T.toSource R_T.toBase) b)
        change R_U.toSource.app b (φ₁.app b z) = ((R_T.toBase.app b (ι_eq.app b z)) ≫ pV) ≫ j
        rw [h1, heq_sb, Category.assoc]
      let φ : R_T.isomSpace ⟶ P := pullback.lift φ₁ φ₂ hφ_comm
      have hφ_surj : Function.Surjective (Points.map φ) := by
        intro q
        obtain ⟨⟨S, hS, rP⟩, rfl⟩ := Points.exists_rep q
        let rU : R_U.space.obj (op S) := (pullback.fst R_U.toSource (yoneda.map j)).app (op S) rP
        let vS : S ⟶ V := (pullback.snd R_U.toSource (yoneda.map j)).app (op S) rP
        have hrU_src : R_U.toSource.app (op S) rU = vS ≫ j := by
          simpa [rU, vS] using congrArg (fun f : P.obj (op S) ⟶ (yoneda.obj U).obj (op S) => f rP)
            (congr_app (pullback.condition (f := R_U.toSource) (g := yoneda.map j)) (op S))
        let cU := (R_U.equiv (op S)).obj (mk rU)
        let kS : S ⟶ K := pt (yoneda.obj K) cU.snd
        have hfst_cU : cU.fst = ⟨⟨vS ≫ j⟩⟩ := by
          apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U) (op S)).injective
          exact hrU_src
        have hsnd_cU : cU.snd = ⟨⟨kS⟩⟩ :=
          ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj K) (op S)).symm_apply_apply cU.snd).symm
        have hstr_vS : vS ≫ strV = kS ≫ strK := by
          have h1 : Z.str ((t.app (.mk (op S))).toFunctor.obj cU.fst) = vS ≫ strV := by
            have := hstr_app t (vS ≫ j)
            rw [hfst_cU, this, Category.assoc]
          have h2 : Z.str ((tK.app (.mk (op S))).toFunctor.obj cU.snd) = kS ≫ strK := by
            have := hstr_app t (kS ≫ cx)
            rw [hsnd_cU]
            change Z.str ((t.app (.mk (op S))).toFunctor.obj ⟨⟨kS ≫ cx⟩⟩) = _
            rw [this, Category.assoc]
          exact h1.symm.trans ((hstr_iso cU.iso).trans h2)
        let wS : S ⟶ T := pullback.lift vS kS hstr_vS
        have hw_V : wS ≫ pV = vS := pullback.lift_fst _ _ _
        have hw_K : wS ≫ pK = kS := pullback.lift_snd _ _ _
        have hfst_eq : (stA.app (.mk (op S))).toFunctor.obj (mk wS) = cU.fst := by
          rw [hfst_cU]
          exact congrArg (fun y => ULift.up (Discrete.mk y))
            ((Category.assoc wS pV j).symm.trans (congrArg (· ≫ j) hw_V))
        have hsnd_eq : (stB.app (.mk (op S))).toFunctor.obj (mk wS) = cU.snd := by
          rw [hsnd_cU]
          exact congrArg (fun y => ULift.up (Discrete.mk y)) hw_K
        let cT : CategoricalPullback (aT.app (.mk (op S))).toFunctor (bT.app (.mk (op S))).toFunctor :=
          ⟨mk wS, mk wS,
            (t.app (.mk (op S))).toFunctor.mapIso (eqToIso hfst_eq) ≪≫
              cU.iso ≪≫
              (tK.app (.mk (op S))).toFunctor.mapIso (eqToIso hsnd_eq.symm)⟩
        have : (R_T.equiv (op S)).IsEquivalence := R_T.isEquivalence (op S)
        let zT_obj := (R_T.equiv (op S)).asEquivalence.inverse.obj cT
        let zT_iso := (R_T.equiv (op S)).asEquivalence.counitIso.app cT
        let zT : R_T.space.obj (op S) := pt R_T.space zT_obj
        have hzT_src : R_T.toSource.app (op S) zT = wS := hom_eq (yoneda.obj T) zT_iso.hom.fst
        have hzT_base : R_T.toBase.app (op S) zT = wS := hom_eq (yoneda.obj T) zT_iso.hom.snd
        have hproof : (yonedaEquiv.symm zT) ≫ R_T.toSource =
            (yonedaEquiv.symm zT) ≫ R_T.toBase := by
          apply yonedaEquiv.injective
          change R_T.toSource.app (op S) ((yonedaEquiv.symm zT).app (op S) (𝟙 S)) =
            R_T.toBase.app (op S) ((yonedaEquiv.symm zT).app (op S) (𝟙 S))
          have hz0 : (yonedaEquiv.symm zT).app (op S) (𝟙 S) = zT := by simp [yonedaEquiv]
          rw [hz0]
          exact hzT_src.trans hzT_base.symm
        let lift_eq : yoneda.obj S ⟶ R_T.isomSpace :=
          equalizer.lift (yonedaEquiv.symm zT) hproof
        let zI : R_T.isomSpace.obj (op S) := lift_eq.app (op S) (𝟙 S)
        have hzI_ι : ι_eq.app (op S) zI = zT := by
          have h := congrArg (fun m : yoneda.obj S ⟶ R_T.space => m.app (op S) (𝟙 S))
            (equalizer.lift_ι (yonedaEquiv.symm zT) hproof)
          have hz0 : (yonedaEquiv.symm zT).app (op S) (𝟙 S) = zT := by simp [yonedaEquiv]
          rw [hz0] at h
          exact h
        refine ⟨Points.mk (⟨S, hS, zI⟩ : FieldPoint R_T.isomSpace), ?_⟩
        rw [Points.map_mk]
        change Points.mk (⟨S, hS, φ.app (op S) zI⟩ : FieldPoint P) = Points.mk ⟨S, hS, rP⟩
        congr 1
        refine congrArg (FieldPoint.mk S hS) ?_
        have hproj1 : (pullback.fst R_U.toSource (yoneda.map j)).app (op S) (φ.app (op S) zI) = rU := by
          have h1 : (pullback.fst R_U.toSource (yoneda.map j)).app (op S) (φ.app (op S) zI) =
              φ₁.app (op S) zI :=
            congrArg (fun f : R_T.isomSpace.obj (op S) ⟶ R_U.space.obj (op S) => f zI)
              (congr_app (pullback.lift_fst φ₁ φ₂ hφ_comm) (op S))
          rw [h1]
          let iso1 : (R_U.equiv (op S)).obj (k₀ (op S) zI) ≅ (C (op S)).obj cT :=
            (EU (op S)).counitIso.app ((C (op S)).obj ((R_T.equiv (op S)).obj (mk (ι_eq.app (op S) zI)))) ≪≫
              (C (op S)).mapIso ((R_T.equiv (op S)).mapIso (eqToIso (congrArg mk hzI_ι))) ≪≫
              (C (op S)).mapIso zT_iso
          let iso2 : (C (op S)).obj cT ≅ cU :=
            CategoricalPullback.mkIso (eqToIso hfst_eq) (eqToIso hsnd_eq) (by
              have hC_iso : ((C (op S)).obj cT).iso.hom = cT.iso.hom := by
                dsimp [C, twoFibreProductCompFunctor]
                simp
                change 𝟙 _ ≫ cT.iso.hom ≫ 𝟙 _ = cT.iso.hom
                rw [Category.id_comp, Category.comp_id]
              rw [hC_iso]
              change (t.app (.mk (op S))).toFunctor.map (eqToHom hfst_eq) ≫ cU.iso.hom =
                ((t.app (.mk (op S))).toFunctor.map (eqToHom hfst_eq) ≫
                  cU.iso.hom ≫ (tK.app (.mk (op S))).toFunctor.map (eqToHom hsnd_eq.symm)) ≫
                  (tK.app (.mk (op S))).toFunctor.map (eqToHom hsnd_eq)
              rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
                eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id])
          exact hom_eq R_U.space ((R_U.equiv (op S)).preimage (iso1 ≪≫ iso2).hom)
        have hproj2 : (pullback.snd R_U.toSource (yoneda.map j)).app (op S) (φ.app (op S) zI) = vS := by
          have h2 : (pullback.snd R_U.toSource (yoneda.map j)).app (op S) (φ.app (op S) zI) =
              φ₂.app (op S) zI :=
            congrArg (fun f : R_T.isomSpace.obj (op S) ⟶ (yoneda.obj V).obj (op S) => f zI)
              (congr_app (pullback.lift_snd φ₁ φ₂ hφ_comm) (op S))
          rw [h2]
          change R_T.toBase.app (op S) (ι_eq.app (op S) zI) ≫ pV = vS
          rw [hzI_ι, hzT_base, hw_V]
        have hpb : IsPullback
            ((pullback.fst R_U.toSource (yoneda.map j)).app (op S))
            ((pullback.snd R_U.toSource (yoneda.map j)).app (op S))
            (R_U.toSource.app (op S)) ((yoneda.map j).app (op S)) :=
          (IsPullback.of_hasPullback R_U.toSource (yoneda.map j)).map
            ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op S))
        exact ((Types.isPullback_iff _ _ _ _).1 hpb).2.1 _ _ ⟨hproj1, hproj2⟩
      rw [← isCompact_univ_iff, ← hφ_surj.range_eq]
      exact isCompact_range (pcont φ)
    have hK_art : IsLocallyArtinian K := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
    have hP_disc : DiscreteTopology (Points P) :=
      points_discreteTopology_of_etale_over_field R_U.toSource R_U.toBase j π_U hπ_U_et
    have hP_fin : Finite (Points P) := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
    -- Equality of stack points gives a lift after passing to a common field.
    have hsub : schemePoint V '' { v : V | StackPoints.ofScheme t (j v) = StackPoints.ofScheme t x } ⊆
        Set.range (Points.map (pullback.snd R_U.toSource (yoneda.map j))) := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨L, hL, iU, jU, hiU, hjU, ⟨eL⟩⟩ :=
        pointedEtaleChartRefinementCommonFieldPoint t t (j v) x hv
      obtain ⟨l₀⟩ := (fieldPoints hL).2
      let L' : Scheme.{u} := Spec (L.residueField l₀)
      have hL' : IsSpecOfField L' := ⟨L.residueField l₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let k : L' ⟶ L := L.fromSpecResidueField l₀
      have hiU_range : Set.range (k ≫ iU) ⊆ Set.range j := by
        rintro _ ⟨l', rfl⟩
        rw [Scheme.Hom.comp_apply, hiU (k l')]
        exact ⟨v, rfl⟩
      let iV : L' ⟶ V := IsOpenImmersion.lift j (k ≫ iU) hiU_range
      have hiV_fac : iV ≫ j = k ≫ iU := IsOpenImmersion.lift_fac j (k ≫ iU) hiU_range
      let jK : L' ⟶ K :=
        Spec.map (jU.residueFieldMap l₀) ≫ Spec.map (U.residueFieldCongr (hjU l₀)).inv
      have hjK_fac : jK ≫ cx = k ≫ jU := by
        dsimp [jK, cx, k]
        rw [Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField (hjU l₀).symm,
          Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      let eL' : (t.app (.mk (op L'))).toFunctor.obj ⟨⟨iV ≫ j⟩⟩ ≅
          (tK.app (.mk (op L'))).toFunctor.obj ⟨⟨jK⟩⟩ := by
        let i1 : (t.app (.mk (op L'))).toFunctor.obj ⟨⟨iV ≫ j⟩⟩ ≅
            (Z.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
              ((t.app (.mk (op L))).toFunctor.obj ⟨⟨iU⟩⟩) :=
          (t.app (.mk (op L'))).toFunctor.mapIso (eqToIso (by rw [hiV_fac]; rfl)) ≪≫
            (Cat.Hom.toNatIso (t.naturality k.op.toLoc)).app ⟨⟨iU⟩⟩
        let i2 : (Z.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
              ((t.app (.mk (op L))).toFunctor.obj ⟨⟨iU⟩⟩) ≅
            (Z.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
              ((t.app (.mk (op L))).toFunctor.obj ⟨⟨jU⟩⟩) :=
          (Z.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.mapIso eL
        let i3 : (Z.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
              ((t.app (.mk (op L))).toFunctor.obj ⟨⟨jU⟩⟩) ≅
            (t.app (.mk (op L'))).toFunctor.obj ⟨⟨jK ≫ cx⟩⟩ :=
          (Cat.Hom.toNatIso (t.naturality k.op.toLoc)).symm.app ⟨⟨jU⟩⟩ ≪≫
            (t.app (.mk (op L'))).toFunctor.mapIso (eqToIso (by rw [hjK_fac]; rfl))
        exact i1 ≪≫ i2 ≪≫ i3
      let cL' : CategoricalPullback (t.app (.mk (op L'))).toFunctor (tK.app (.mk (op L'))).toFunctor :=
        ⟨⟨⟨iV ≫ j⟩⟩, ⟨⟨jK⟩⟩, eL'⟩
      have : (R_U.equiv (op L')).IsEquivalence := R_U.isEquivalence (op L')
      let r_obj := (R_U.equiv (op L')).asEquivalence.inverse.obj cL'
      let r_iso := (R_U.equiv (op L')).asEquivalence.counitIso.app cL'
      let r : R_U.space.obj (op L') := pt R_U.space r_obj
      have hr_src : R_U.toSource.app (op L') r = iV ≫ j := hom_eq (yoneda.obj U) r_iso.hom.fst
      have hproofP : (yonedaEquiv.symm r) ≫ R_U.toSource =
          (yoneda.map iV) ≫ (yoneda.map j) := by
        apply yonedaEquiv.injective
        change R_U.toSource.app (op L') ((yonedaEquiv.symm r).app (op L') (𝟙 L')) = (𝟙 L' ≫ iV) ≫ j
        have hr0 : (yonedaEquiv.symm r).app (op L') (𝟙 L') = r := by simp [yonedaEquiv]
        rw [hr0, Category.id_comp]
        exact hr_src
      let liftP : yoneda.obj L' ⟶ P := pullback.lift (yonedaEquiv.symm r) (yoneda.map iV) hproofP
      let pP : Points P := Points.mk (⟨L', hL', liftP.app (op L') (𝟙 L')⟩ : FieldPoint P)
      refine ⟨pP, ?_⟩
      have hsnd : (pullback.snd R_U.toSource (yoneda.map j)).app (op L') (liftP.app (op L') (𝟙 L')) = iV := by
        have h := congrArg (fun m : yoneda.obj L' ⟶ yoneda.obj V => m.app (op L') (𝟙 L'))
          (pullback.lift_snd (yonedaEquiv.symm r) (yoneda.map iV) hproofP)
        exact h
      have hmap : Points.map (pullback.snd R_U.toSource (yoneda.map j)) pP =
          Points.mk (⟨L', hL', iV⟩ : FieldPoint (yoneda.obj V)) := by
        dsimp only [pP]
        rw [Points.map_mk]
        change Points.mk (⟨L', hL', _⟩ : FieldPoint (yoneda.obj V)) =
          Points.mk (⟨L', hL', iV⟩ : FieldPoint (yoneda.obj V))
        rw [hsnd]
      rw [hmap]
      have hiV_pt : iV default = v := by
        apply j.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, hiV_fac, Scheme.Hom.comp_apply, hiU]
      rw [schemePoint]
      apply Points.sound
      refine ⟨Spec (L'.residueField default),
        ⟨L'.residueField default, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        L'.fromSpecResidueField default,
        Spec.map (iV.residueFieldMap default) ≫ Spec.map (V.residueFieldCongr hiV_pt.symm).hom, ?_⟩
      change L'.fromSpecResidueField default ≫ iV =
        (Spec.map (iV.residueFieldMap default) ≫
          Spec.map (V.residueFieldCongr hiV_pt.symm).hom) ≫ V.fromSpecResidueField v
      rw [Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField hiV_pt.symm,
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    have hImgFin : (schemePoint V '' { v : V | StackPoints.ofScheme t (j v) = StackPoints.ofScheme t x }).Finite :=
      (Set.finite_range _).subset hsub
    exact Set.Finite.of_finite_image hImgFin schemePoint_inj.injOn

  · rw [Set.not_nonempty_iff_eq_empty.mp hy]
    exact Set.finite_empty

end HodgeAtoms.Stack
