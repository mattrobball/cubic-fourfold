module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u u₁ v₁ v w

section CategoricalPullbackProjections

open CategoryTheory.Limits CategoricalPullback

variable {A B C : Type*} [Category A] [Category B] [Category C]

/-- The first projection of a categorical pullback along an equivalence is an equivalence. -/
theorem isEquivalence_catPullback_fst (f : A ⥤ B) (g : C ⥤ B) [g.IsEquivalence] :
    (π₁ f g).IsEquivalence := by
  have hfaith : (π₁ f g).Faithful := ⟨fun {x y} a b h => by
    apply CategoricalPullback.Hom.ext
    · exact h
    · apply g.map_injective
      rw [← cancel_epi x.iso.hom, ← a.w, ← b.w]
      exact congrArg (fun k => f.map k ≫ y.iso.hom) h⟩
  have hfull : (π₁ f g).Full := ⟨fun {x y} (a : x.fst ⟶ y.fst) =>
    ⟨⟨a, g.preimage (x.iso.inv ≫ f.map a ≫ y.iso.hom), by simp⟩, rfl⟩⟩
  have hess : (π₁ f g).EssSurj := ⟨fun a =>
    ⟨⟨a, g.inv.obj (f.obj a), (g.asEquivalence.counitIso.app _).symm⟩, ⟨Iso.refl _⟩⟩⟩
  exact { }

end CategoricalPullbackProjections

/-- The identity of the functor of points of a scheme is proper. -/
theorem isProperHom_id (T : Scheme.{u}) : IsProperHom (𝟙 (yoneda.obj T)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have hr : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
      MorphismProperty.relative_respectsIso (P := @IsClosedImmersion) (F := yoneda)
    have h0 : MorphismProperty.presheaf @IsClosedImmersion (𝟙 (yoneda.obj T)) := by
      simpa using MorphismProperty.relative_map (P := @IsClosedImmersion) (F := yoneda)
        (f := 𝟙 T) inferInstance
    have h1 := MorphismProperty.RespectsIso.postcomp
      (MorphismProperty.presheaf @IsClosedImmersion)
      (Limits.pullback.diagonal (𝟙 (yoneda.obj T))) (𝟙 _) h0
    simpa [IsSeparatedHom] using h1
  · intro V hV s
    have hc : CompactSpace (Points (yoneda.obj V)) := by
      obtain ⟨h⟩ := points_atlas_and_space_agreement.1
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V)
      let tP := dmFiniteTypeProperStacks.pointsTopology
        (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V))
      have hc' : CompactSpace (dmFiniteTypeProperStacks.points
          (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V))) :=
        (isHomeomorph_stackPointsOfScheme_id V).homeomorph.compactSpace
      exact h.symm.compactSpace
    exact @Homeomorph.compactSpace _ _ _ _ hc
      (pointsMap_isHomeomorph (Limits.pullback.snd (𝟙 (yoneda.obj T)) (yoneda.map s))).homeomorph.symm
  · exact ⟨⟨T, 𝟙 _, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, by
      simpa using (inferInstance : LocallyOfFiniteType (𝟙 T))⟩
  · intro T' s
    exact (pointsMap_isHomeomorph
      (Limits.pullback.snd (𝟙 (yoneda.obj T)) (yoneda.map s))).homeomorph.isClosedMap

section Representation

open CategoryTheory.Limits CategoricalPullback TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

/-- If `a ≫ b ≅ c` and the components of `b` and `c` at `s` are equivalences, so is that of `a`. -/
theorem isEquivalence_app_of_comp_iso {B : Type*} [Bicategory B] {F G H : B ⥤ᵖ Cat.{v, w}}
    (a : F ⟶ G) (b : G ⟶ H) (c : F ⟶ H) (e : a ≫ b ≅ c) (s : B)
    [(b.app s).toFunctor.IsEquivalence] [(c.app s).toFunctor.IsEquivalence] :
    (a.app s).toFunctor.IsEquivalence := by
  have η : (a ≫ b).app s ≅ c.app s := Iso.mk (e.hom.as.app s) (e.inv.as.app s)
    (congrArg (fun z => z.as.app s) e.hom_inv_id) (congrArg (fun z => z.as.app s) e.inv_hom_id)
  have hη : ((a.app s).toFunctor ⋙ (b.app s).toFunctor).IsEquivalence :=
    Functor.isEquivalence_of_iso (Cat.Hom.toNatIso η).symm
  exact Functor.isEquivalence_of_comp_right _ (b.app s).toFunctor

/-- A morphism that is an equivalence on every fibre is representable over any `t : h_T ⟶ G` by
`T` itself, with proper projection. -/
theorem exists_spaceRep_isProperHom {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G)
    (hf : ∀ b : Scheme.{u}ᵒᵖ, (f.app ⟨b⟩).toFunctor.IsEquivalence) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G) :
    ∃ R : SpaceRep f t, IsProperHom R.toBase := by
  let P := fun b : Scheme.{u}ᵒᵖ => π₂ (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  have hP : ∀ b, (P b).IsEquivalence := fun b => by
    have := hf b
    exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_π₂ _ _
  let R : SpaceRep f t :=
    { space := yoneda.obj T
      isAlgebraicSpace := (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T).2
      equiv := fun b => (P b).inv
      isEquivalence := fun b => (P b).asEquivalence.isEquivalence_inverse
      naturality := fun {b b'} u => NatIso.ofComponents
        (fun x => (P b').preimageIso ((P b').asEquivalence.counitIso.app _ ≪≫
          (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.mapIso
            ((P b).asEquivalence.counitIso.app x)).symm))
        (by
          rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ k
          obtain rfl : x = y := Discrete.eq_of_hom k
          obtain rfl : k = 𝟙 _ :=
            Subsingleton.elim (α := (Discrete.mk x ⟶ Discrete.mk x)) _ _
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
            Category.comp_id]) }
  refine ⟨R, ?_⟩
  have hb : R.toBase = (𝟙 (yoneda.obj T) : R.space ⟶ yoneda.obj T) := by
    ext b x
    exact hom_eq (yoneda.obj T) ((P b).asEquivalence.counitIso.hom.app ⟨⟨x⟩⟩)
  rw [hb]
  exact isProperHom_id T

/-- The second projection `X ×_X H ⟶ H` of the identity has a section. -/
theorem exists_section_snd_id {C : Type u₁} [Category.{v₁} C]
    {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (g : H ⟶ F) :
    ∃ σ : H ⟶ TauCeti.Stack.twoFiberProduct.{w, v} (𝟙 F) g,
      Nonempty (σ ≫ TauCeti.Stack.twoFiberProduct.snd (𝟙 F) g ≅ 𝟙 H) := by
  obtain ⟨L, -, eB, -⟩ := (twoFibreProduct_universal (𝟙 F) g H).1 g (𝟙 H)
    (Bicategory.rightUnitor g ≪≫ (Bicategory.leftUnitor g).symm)
  exact ⟨L, ⟨eB⟩⟩

/-- The components of the second projection of `F ×_F H` are equivalences. -/
theorem isEquivalence_snd_id_app {C : Type u₁} [Category.{v₁} C]
    {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (g : H ⟶ F)
    (b : LocallyDiscrete Cᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.snd (𝟙 F) g).app b).toFunctor.IsEquivalence := by
  have : ((𝟙 F : F ⟶ F).app b).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 _).IsEquivalence
  exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_π₂ _ _

/-- If `t` is an equivalence on fibres, the source projection of a representation of `a`, `t` is
an isomorphism of presheaves. -/
theorem isIso_toSource {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (ht : ∀ b : Scheme.{u}ᵒᵖ, (t.app ⟨b⟩).toFunctor.IsEquivalence) (R : SpaceRep a t) :
    IsIso R.toSource := by
  have hb : ∀ b, IsIso (R.toSource.app b) := fun b => by
    have := ht b
    have := R.isEquivalence b
    have h1 : (π₁ (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).IsEquivalence :=
      isEquivalence_catPullback_fst _ _
    let Q := R.equiv b ⋙ π₁ (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
    have hQ : Q.IsEquivalence := inferInstance
    rw [CategoryTheory.isIso_iff_bijective]
    constructor
    · intro x y hxy
      have e : Q.obj ⟨⟨x⟩⟩ = Q.obj ⟨⟨y⟩⟩ :=
        congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete _))) hxy
      exact Discrete.eq_of_hom (Q.preimage (eqToHom e))
    · intro y
      refine ⟨(Q.objPreimage ⟨⟨y⟩⟩).down.as, ?_⟩
      exact hom_eq (yoneda.obj U) (Q.objObjPreimageIso ⟨⟨y⟩⟩).hom
  exact NatIso.isIso_of_isIso_app _

/-- For a smooth atlas `U ⟶ F ×_F h_T`, the composite `U ⟶ T` is locally of finite type. -/
theorem locallyOfFiniteType_atlas_snd_id {F : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ F) (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} (𝟙 F) t)) :
    LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
      (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 F) t)))) := by
  obtain ⟨σ, ⟨eσ⟩⟩ := exists_section_snd_id.{u + 1, u, u, u + 1} t
  obtain ⟨-, -, hR⟩ := A.isSmooth
  obtain ⟨R, π, hπ⟩ := hR T σ
  have hσ : ∀ b : Scheme.{u}ᵒᵖ, (σ.app ⟨b⟩).toFunctor.IsEquivalence := fun b => by
    have := isEquivalence_snd_id_app.{u + 1, u, u, u + 1} t ⟨b⟩
    have : ((𝟙 (schemeStack T).toSchPseudofunctor :
        (schemeStack T).toSchPseudofunctor ⟶ _).app ⟨b⟩).toFunctor.IsEquivalence :=
      inferInstanceAs (𝟭 _).IsEquivalence
    exact isEquivalence_app_of_comp_iso σ _ (𝟙 _) eσ ⟨b⟩
  have hsrc := isIso_toSource hσ R
  have hatlas := π.isEtaleAtlas.comp_iso (asIso R.toSource)
  obtain ⟨v, hv⟩ := yoneda.map_surjective (π.a ≫ R.toSource)
  rw [asIso_hom, ← hv] at hatlas
  obtain ⟨hve, hvs⟩ := (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff v).1 hatlas
  let w := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
    (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 F) t)))
  have hcomp : R.toSource ≫ yoneda.map w = R.toBase := by
    rw [show yoneda.map w = homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
      (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 F) t)) from yoneda.map_preimage _]
    ext b r
    let o := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r⟩⟩)
    have η : (σ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 F) t).app ⟨b⟩ ≅
        (𝟙 (schemeStack T).toSchPseudofunctor :
          (schemeStack T).toSchPseudofunctor ⟶ _).app ⟨b⟩ :=
      Iso.mk (eσ.hom.as.app ⟨b⟩) (eσ.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) eσ.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) eσ.inv_hom_id)
    exact Pseudofunctor.ofPresheaf.eq_of_hom (X := b)
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 F) t).app ⟨b⟩).toFunctor.map o.iso.hom ≫
        (Cat.Hom.toNatIso η).hom.app o.snd)
  have hvw : v ≫ w = yoneda.preimage (π.a ≫ R.toBase) := by
    apply yoneda.map_injective
    simp [hv, ← hcomp]
  have hlft : LocallyOfFiniteType (v ≫ w) := by
    rw [hvw]
    infer_instance
  exact locallyOfFiniteType_of_etale_surjective_comp _ _ _ v w hve hvs hlft

/-- The chosen map on points of a morphism `W ⟶ h_T` that is an equivalence on fibres, with a
section up to isomorphism, is a homeomorphism. -/
theorem isHomeomorph_choose_of_section {W : StackInGroupoids.{u}} {T : Scheme.{u}}
    (φ : StackInGroupoids.Hom W (schemeStack T)) (σ : StackInGroupoids.Hom (schemeStack T) W)
    (hφ : ∀ b, (φ.app b).toFunctor.IsEquivalence)
    (e₁ : ∀ b (z : (schemeStack T).toSchPseudofunctor.obj b),
      Nonempty ((φ.app b).toFunctor.obj ((σ.app b).toFunctor.obj z) ≅ z)) :
    @IsHomeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology W)
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
      (Classical.choose (points_map_continuous φ)) := by
  obtain ⟨hf, hspec⟩ := Classical.choose_spec (points_map_continuous φ)
  generalize Classical.choose (points_map_continuous φ) = f at hf hspec ⊢
  have e₂ : ∀ b (w : W.toSchPseudofunctor.obj b),
      Nonempty ((σ.app b).toFunctor.obj ((φ.app b).toFunctor.obj w) ≅ w) := fun b w => by
    obtain ⟨e⟩ := e₁ b ((φ.app b).toFunctor.obj w)
    have := hφ b
    exact ⟨(φ.app b).toFunctor.preimageIso e⟩
  obtain ⟨g, hg, hgv⟩ := stackPoints_map_continuous σ
  obtain ⟨f', -, hf'v⟩ := stackPoints_map_continuous φ
  have hgf' : ∀ w, g (f' w) = w := by
    intro w
    induction w using Quot.ind with
    | mk a =>
      obtain ⟨S, hS, x⟩ := a
      refine (congrArg g (hf'v ⟨S, hS, x⟩)).trans ((hgv ⟨S, hS, _⟩).trans ?_)
      obtain ⟨e⟩ := e₂ _ x
      exact Quot.sound ⟨S, hS, 𝟙 _, 𝟙 _,
        ⟨(W.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso e⟩⟩
  have hfg : ∀ z, f (g z) = z := by
    intro z
    obtain ⟨s, rfl⟩ := (isHomeomorph_stackPointsOfScheme_id T).surjective z
    let idT := Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor
    have h1 : g (StackPoints.ofScheme idT s) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp idT σ) s := by
      refine (hgv ⟨Spec (T.residueField s),
        ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩).trans ?_
      exact Quot.sound ⟨Spec (T.residueField s),
        ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _,
        ⟨(W.toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (σ.naturality (T.fromSpecResidueField s).op.toLoc)).app _)⟩⟩
    obtain ⟨e⟩ := e₁ (.mk (Opposite.op T)) ((idT.app (.mk (Opposite.op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    exact (congrArg f h1).trans ((hspec T _ s).trans (Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _,
      ⟨((schemeStack T).toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
        (((schemeStack T).toSchPseudofunctor.map
          (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso e)⟩⟩))
  let tW := dmFiniteTypeProperStacks.pointsTopology W
  let tT := dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
  have hleft : ∀ w, g (f w) = w := fun w => by
    have h : f w = f' w := by
      conv_lhs => rw [← hgf' w]
      exact hfg _
    rw [h, hgf']
  exact (Homeomorph.mk ⟨f, g, hleft, hfg⟩ hf hg).isHomeomorph

/-- The chosen map on points of the second projection `X ×_X h_T ⟶ h_T` is a homeomorphism. -/
theorem isHomeomorph_choose_snd_id (X : StackInGroupoids.{u}) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) X) :
    @IsHomeomorph _ _
      (dmFiniteTypeProperStacks.pointsTopology
        (twoFibreProductStack (X := X) (Y := X) (𝟙 X.toSchPseudofunctor) t))
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
      (Classical.choose (points_map_continuous
        (X := twoFibreProductStack (X := X) (Y := X) (𝟙 X.toSchPseudofunctor) t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 X.toSchPseudofunctor) t))) := by
  obtain ⟨σ, ⟨eσ⟩⟩ := exists_section_snd_id.{u + 1, u, u, u + 1} (F := X.toSchPseudofunctor)
    (H := (schemeStack T).toSchPseudofunctor) t
  refine isHomeomorph_choose_of_section (W := twoFibreProductStack (X := X) (Y := X)
    (𝟙 X.toSchPseudofunctor) t) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 X.toSchPseudofunctor) t) σ
    (isEquivalence_snd_id_app.{u + 1, u, u, u + 1} (F := X.toSchPseudofunctor) t) (fun b z => ?_)
  have η : (σ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 X.toSchPseudofunctor) t).app b ≅
      (𝟙 (schemeStack T).toSchPseudofunctor :
        (schemeStack T).toSchPseudofunctor ⟶ _).app b :=
    Iso.mk (eσ.hom.as.app b) (eσ.inv.as.app b)
      (congrArg (fun z => z.as.app b) eσ.hom_inv_id)
      (congrArg (fun z => z.as.app b) eσ.inv_hom_id)
  exact ⟨(Cat.Hom.toNatIso η).app z⟩

/-- The identity of a stack has a relative diagonal that is proper. -/
theorem exists_proper_diagonal_id (F : SchPseudofunctor.{u}) (hF : IsGroupoidValued F) :
    ∃ (δ : F ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (𝟙 F) (𝟙 F))
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (𝟙 F) (𝟙 F) ≅ 𝟙 F)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 F) (𝟙 F) ≅ 𝟙 F),
      eA.hom ▷ (𝟙 F) = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (𝟙 F) (𝟙 F)) (𝟙 F)).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} (𝟙 F) (𝟙 F)).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 F) (𝟙 F)) (𝟙 F)).inv ≫ eB.hom ▷ (𝟙 F) ∧
      IsProperStack δ := by
  obtain ⟨δ, eA, eB, hc⟩ := (twoFibreProduct_universal.{u, u + 1} (𝟙 F) (𝟙 F) F).1
    (𝟙 F) (𝟙 F) (Iso.refl _)
  refine ⟨δ, eA, eB, by simpa using hc, hF,
    twoFibreProduct_isGroupoid.{u, u + 1} (𝟙 F) (𝟙 F) hF hF, fun T t => ?_⟩
  refine exists_spaceRep_isProperHom δ (fun b => ?_) t
  have hid : ((𝟙 F : F ⟶ F).app ⟨b⟩).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 (F.obj ⟨b⟩)).IsEquivalence
  have hfst : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (𝟙 F) (𝟙 F)).app ⟨b⟩).toFunctor.IsEquivalence :=
    isEquivalence_catPullback_fst ((𝟙 F : F ⟶ F).app ⟨b⟩).toFunctor
      ((𝟙 F : F ⟶ F).app ⟨b⟩).toFunctor
  exact isEquivalence_app_of_comp_iso δ _ (𝟙 F) eA ⟨b⟩

end Representation


end HodgeAtoms.Stack
