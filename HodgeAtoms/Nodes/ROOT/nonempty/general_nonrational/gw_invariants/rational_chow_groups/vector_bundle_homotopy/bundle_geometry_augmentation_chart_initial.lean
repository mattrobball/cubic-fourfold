module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra
public import HodgeAtoms.Nodes.«def».scheme_slice_augmented_functions
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.groupoid_grothendieck_slice_equivalence
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "𝒪[" X "]" =>
  Stack.StackBigFlatSite.structureSheaf (StackInGroupoids.toSchPseudofunctor X)
    (StackInGroupoids.isGroupoid X)

local notation "Γₛ[" E "]" =>
  PresheafOfModules.presheaf (SheafOfModules.val (StackFiniteLocallyFreeModule.carrier E))
    ⋙ CategoryTheory.forget AddCommGrpCat

/-- An equivalence from a category to the category of elements of `P`, coming from a
section along `π`, turns a universal element in the base into an initial structured
arrow. The universal element is `t` at `y`, over `a : d ⟶ y`: every arrow `b : d ⟶ z`
together with every element `u` over `z` is hit by a unique arrow `k : y ⟶ z` with
`a ≫ k = b` and `P.map k t = u`. -/
private theorem initialStructuredArrowOfUniversalElementWithIso.{u₁, u₂, v₁, v₂, w}
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (π : C ⥤ D) (P : D ⥤ Type w) (s : (π ⋙ P).sections)
    (hEq : (sectionElementsPrecomp π P s).IsEquivalence)
    (d y : D) (t : P.obj y) (a : d ⟶ y)
    (huniv : ∀ (z : D) (b : d ⟶ z) (u : P.obj z),
      ∃! k : y ⟶ z, a ≫ k = b ∧ P.map k t = u) :
    ∃ i : StructuredArrow d π, ∃ j : y ≅ π.obj i.right,
      i.hom = a ≫ j.hom ∧ P.map j.hom t = s.val i.right ∧
        P.map j.inv (s.val i.right) = t ∧ Nonempty (Limits.IsInitial i) := by
  classical
  let E : C ⥤ P.Elements :=
    { obj := fun y => P.elementsMk (π.obj y) (s.val y)
      map := fun f => Functor.Elements.homMk (π.map f) (s.property f) }
  haveI : E.IsEquivalence := by
    have h := hEq
    rw [sectionElementsPrecomp_def] at h
    exact h
  let e : P.Elements := P.elementsMk y t
  let c : C := E.objPreimage e
  let θ : E.obj c ≅ e := E.objObjPreimageIso e
  let φ : π.obj c ⟶ y := θ.hom.hom
  let ψ : y ⟶ π.obj c := θ.inv.hom
  have hφt : P.map φ (s.val c) = t := θ.hom.map_val
  have hψt : P.map ψ t = s.val c := θ.inv.map_val
  have hψφ : ψ ≫ φ = 𝟙 y := congrArg Functor.Elements.Hom.hom θ.inv_hom_id
  have hφψ : φ ≫ ψ = 𝟙 (π.obj c) := congrArg Functor.Elements.Hom.hom θ.hom_inv_id
  have hmap_hom : ∀ {c₁ c₂ : C} (f : c₁ ⟶ c₂), (E.map f).hom = π.map f :=
    fun f => rfl
  have hmap_val : ∀ {c₁ c₂ : C} (f : c₁ ⟶ c₂),
      P.map (π.map f) (s.val c₁) = s.val c₂ :=
    fun f => (E.map f).map_val
  let i : StructuredArrow d π := StructuredArrow.mk (Y := c) (a ≫ ψ)
  have key : ∀ g : StructuredArrow d π,
      ∃! kC : c ⟶ g.right, (a ≫ ψ) ≫ π.map kC = g.hom := by
    intro g
    obtain ⟨kD, hkD, hkDuniq⟩ := huniv (π.obj g.right) g.hom (s.val g.right)
    have hkπt : P.map (φ ≫ kD) (s.val c) = s.val g.right := by
      rw [P.map_comp_apply, hφt]
      exact hkD.2
    let hE : E.obj c ⟶ E.obj g.right := Functor.Elements.homMk (φ ≫ kD) hkπt
    have hEhom : hE.hom = φ ≫ kD := rfl
    refine ⟨E.preimage hE, ?_, ?_⟩
    · have hπpre : π.map (E.preimage hE) = φ ≫ kD := by
        rw [← hmap_hom (E.preimage hE), Functor.map_preimage E hE, hEhom]
      show (a ≫ ψ) ≫ π.map (E.preimage hE) = g.hom
      rw [hπpre, Category.assoc a ψ (φ ≫ kD), ← Category.assoc ψ φ kD, hψφ,
        Category.id_comp]
      exact hkD.1
    · intro kC' hkC'
      apply E.map_injective
      rw [Functor.map_preimage E hE]
      apply Functor.Elements.hom_ext
      rw [hmap_hom kC', hEhom]
      let kD' : y ⟶ π.obj g.right := ψ ≫ π.map kC'
      have hkD'a : a ≫ kD' = g.hom := by
        show a ≫ (ψ ≫ π.map kC') = g.hom
        rw [← Category.assoc]
        exact hkC'
      have hkD't : P.map kD' t = s.val g.right := by
        show P.map (ψ ≫ π.map kC') t = s.val g.right
        rw [P.map_comp_apply, hψt]
        exact hmap_val kC'
      have hkD'p : a ≫ kD' = g.hom ∧ P.map kD' t = s.val g.right :=
        ⟨hkD'a, hkD't⟩
      have hkD'eq : kD' = kD := hkDuniq kD' hkD'p
      have e1 : φ ≫ kD' = π.map kC' := by
        show φ ≫ (ψ ≫ π.map kC') = π.map kC'
        rw [← Category.assoc, hφψ, Category.id_comp]
      rw [hkD'eq] at e1
      exact e1.symm
  refine ⟨i, ⟨ψ, φ, hψφ, hφψ⟩, rfl, hψt, hφt, ⟨Limits.IsInitial.ofUniqueHom
    (fun g => StructuredArrow.homMk (key g).exists.choose
      (key g).exists.choose_spec) (fun g m => ?_)⟩⟩
  apply StructuredArrow.hom_ext
  exact (key g).unique (StructuredArrow.w m) (key g).exists.choose_spec

/-- Projection of `initialStructuredArrowOfUniversalElementWithIso` forgetting the
comparison isomorphism. -/
private theorem initialStructuredArrowOfUniversalElement.{u₁, u₂, v₁, v₂, w}
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (π : C ⥤ D) (P : D ⥤ Type w) (s : (π ⋙ P).sections)
    (hEq : (sectionElementsPrecomp π P s).IsEquivalence)
    (d y : D) (t : P.obj y) (a : d ⟶ y)
    (huniv : ∀ (z : D) (b : d ⟶ z) (u : P.obj z),
      ∃! k : y ⟶ z, a ≫ k = b ∧ P.map k t = u) :
    ∃ i : StructuredArrow d π, Nonempty (Limits.IsInitial i) := by
  obtain ⟨i, _, _, _, _, hi⟩ :=
    initialStructuredArrowOfUniversalElementWithIso π P s hEq d y t a huniv
  exact ⟨i, hi⟩

/-- An equivalence `F : Over x ⥤ D` and a natural bijection from `P`-sections to maps
into `Y` turn the product `Y ⨯ F.obj w` into a universal element over `w`: some
`v` over `x` with `F.obj v ≅ Y ⨯ F.obj w`, an arrow `a : v ⟶ w`, and an element
`t` over `v.left` hit uniquely from every base arrow and section. -/
private theorem universalElementOfProductForEquivWithIso.{u₁, u₂, v₁, v₂, w}
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [HasBinaryProducts D]
    (x : C) (F : Over x ⥤ D) [F.IsEquivalence] (P : Cᵒᵖ ⥤ Type w) (Y : D)
    (e : ∀ w : Over x, P.obj (op w.left) ≃ (F.obj w ⟶ Y))
    (he : ∀ {w₁ w₂ : Over x} (g : w₁ ⟶ w₂) (s : P.obj (op w₂.left)),
      e w₁ (P.map g.left.op s) = F.map g ≫ e w₂ s) :
    ∀ w : Over x, ∃ (v : Over x) (a : v ⟶ w) (t : P.obj (op v.left))
      (Eiso : F.obj v ≅ Y ⨯ F.obj w),
      e v t = Eiso.hom ≫ prod.fst ∧ F.map a = Eiso.hom ≫ prod.snd ∧
      ∀ (z : C) (b : z ⟶ w.left) (u : P.obj (op z)),
        ∃! k : z ⟶ v.left, k ≫ a.left = b ∧ P.map k.op t = u := by
  intro w
  let v : Over x := F.objPreimage (Y ⨯ F.obj w)
  let Eiso : F.obj v ≅ Y ⨯ F.obj w := F.objObjPreimageIso _
  let a : v ⟶ w := F.preimage (Eiso.hom ≫ prod.snd)
  have hFa : F.map a = Eiso.hom ≫ prod.snd := F.map_preimage _
  let t : P.obj (op v.left) := (e v).symm (Eiso.hom ≫ prod.fst)
  have ht : e v t = Eiso.hom ≫ prod.fst := Equiv.apply_symm_apply _ _
  refine ⟨v, a, t, Eiso, ht, hFa, ?_⟩
  intro z b u
  let wb : Over x := Over.mk (b ≫ w.hom)
  let gb : wb ⟶ w := Over.homMk b rfl
  have hgb_left : gb.left = b := rfl
  let pair : F.obj wb ⟶ Y ⨯ F.obj w := prod.lift (e wb u) (F.map gb)
  let hpair : F.obj wb ⟶ F.obj v := pair ≫ Eiso.inv
  let kOver : wb ⟶ v := F.preimage hpair
  have hFk : F.map kOver = hpair := F.map_preimage _
  have hpair_hom : hpair ≫ Eiso.hom = pair := by
    show (pair ≫ Eiso.inv) ≫ Eiso.hom = pair
    rw [Category.assoc pair Eiso.inv Eiso.hom, Iso.inv_hom_id, Category.comp_id]
  have hpair_fst : hpair ≫ (Eiso.hom ≫ prod.fst) = e wb u := by
    rw [← Category.assoc, hpair_hom]
    exact prod.lift_fst _ _
  have hpair_snd : hpair ≫ (Eiso.hom ≫ prod.snd) = F.map gb := by
    rw [← Category.assoc, hpair_hom]
    exact prod.lift_snd _ _
  have hk_left : kOver.left ≫ a.left = b := by
    have hcomp : kOver ≫ a = gb := by
      apply F.map_injective
      calc F.map (kOver ≫ a) = F.map kOver ≫ F.map a := Functor.map_comp _ _ _
        _ = hpair ≫ (Eiso.hom ≫ prod.snd) := by rw [hFk, hFa]
        _ = F.map gb := hpair_snd
    have := congrArg Over.Hom.left hcomp
    rw [hgb_left] at this
    exact this
  have hk_sec : P.map kOver.left.op t = u := by
    apply (e wb).injective
    rw [he kOver t, ht, hFk]
    exact hpair_fst
  refine ⟨kOver.left, ⟨hk_left, hk_sec⟩, ?_⟩
  intro k' hk'
  have hk'_left : k' ≫ a.left = b := hk'.1
  have hk'_sec : P.map k'.op t = u := hk'.2
  have hw : k' ≫ v.hom = wb.hom := by
    show k' ≫ v.hom = b ≫ w.hom
    rw [← Over.w a, ← Category.assoc, hk'_left]
  let g' : wb ⟶ v := Over.homMk k' hw
  have hg'_left : g'.left = k' := rfl
  have hggb : g' ≫ a = gb := by
    apply Over.OverMorphism.ext
    show k' ≫ a.left = b
    exact hk'_left
  have hFg' : F.map g' ≫ Eiso.hom = pair := by
    apply prod.hom_ext
    · calc (F.map g' ≫ Eiso.hom) ≫ prod.fst
          = F.map g' ≫ (Eiso.hom ≫ prod.fst) := by rw [Category.assoc]
        _ = F.map g' ≫ e v t := by rw [ht]
        _ = e wb (P.map g'.left.op t) := (he g' t).symm
        _ = e wb u := by rw [hg'_left, hk'_sec]
        _ = pair ≫ prod.fst := (prod.lift_fst _ _).symm
    · calc (F.map g' ≫ Eiso.hom) ≫ prod.snd
          = F.map g' ≫ (Eiso.hom ≫ prod.snd) := by rw [Category.assoc]
        _ = F.map g' ≫ F.map a := by rw [hFa]
        _ = F.map (g' ≫ a) := (Functor.map_comp _ _ _).symm
        _ = F.map gb := by rw [hggb]
        _ = pair ≫ prod.snd := (prod.lift_snd _ _).symm
  have hFg'eq : F.map g' = F.map kOver := by
    apply (cancel_mono Eiso.hom).mp
    rw [hFg', hFk]
    show pair = (pair ≫ Eiso.inv) ≫ Eiso.hom
    rw [Category.assoc pair Eiso.inv Eiso.hom, Iso.inv_hom_id, Category.comp_id]
  have hg'eq : g' = kOver := F.map_injective hFg'eq
  have := congrArg Over.Hom.left hg'eq
  rw [hg'_left] at this
  exact this

/-- Projection of `universalElementOfProductForEquivWithIso` forgetting the product
isomorphism and its two equations. -/
private theorem universalElementOfProductForEquiv.{u₁, u₂, v₁, v₂, w}
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [HasBinaryProducts D]
    (x : C) (F : Over x ⥤ D) [F.IsEquivalence] (P : Cᵒᵖ ⥤ Type w) (Y : D)
    (e : ∀ w : Over x, P.obj (op w.left) ≃ (F.obj w ⟶ Y))
    (he : ∀ {w₁ w₂ : Over x} (g : w₁ ⟶ w₂) (s : P.obj (op w₂.left)),
      e w₁ (P.map g.left.op s) = F.map g ≫ e w₂ s) :
    ∀ w : Over x, ∃ (v : Over x) (a : v ⟶ w) (t : P.obj (op v.left)),
      ∀ (z : C) (b : z ⟶ w.left) (u : P.obj (op z)),
        ∃! k : z ⟶ v.left, k ≫ a.left = b ∧ P.map k.op t = u := by
  intro w
  obtain ⟨v, a, t, _, _, _, huniv⟩ :=
    universalElementOfProductForEquivWithIso x F P Y e he w
  exact ⟨v, a, t, huniv⟩

/-- The morphism over `x.base` to the total space of the pullback of `E` to `x`
classified by a section of `E` over the left object of `w : Over x`, transported
along the pullback identification of sections. -/
private noncomputable def sliceSectionToTotalSpaceMap {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (w : Over x)
    (s : (Γₛ[E]).obj (op w.left)) :
    (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w ⟶
      (MorphismProperty.Over.forget _ _ x.base).obj
        ((totalSpaceScheme x.base).obj (E.pullback x)) :=
  let q := (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w
  let s' := ((E.pullbackIso x).hom.app (op w)).hom s
  let M := (Scheme.Modules.pullback q.hom).obj (E.pullback x).obj
  (totalSpaceHomEquiv (E.pullback x) q).symm
    ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M).symm s')

/-- The section classifying a morphism to the total space is the transported section,
and the classifying morphism is natural in `w` for arbitrary sections. -/
private theorem sliceSectionToTotalSpaceMap_spec {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    (∀ (w : Over x) (s : (Γₛ[E]).obj (op w.left)),
      AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w).hom).obj
            (E.pullback x).obj)
          (totalSpaceHomEquiv (E.pullback x)
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w)
            (sliceSectionToTotalSpaceMap x w s)) =
        ((E.pullbackIso x).hom.app (op w)).hom s) ∧
    (∀ {w₁ w₂ : Over x} (g : w₁ ⟶ w₂) (s : (Γₛ[E]).obj (op w₂.left)),
      sliceSectionToTotalSpaceMap x w₁ ((Γₛ[E]).map g.left.op s) =
        (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map g ≫
          sliceSectionToTotalSpaceMap x w₂ s) := by
  have hcomp : ∀ {B : Scheme.{u}} (F : FiniteLocallyFreeSheaf B) {T' T : Over B}
      (g : T' ⟶ T)
      (t : T ⟶ (MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj F)),
      AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback T'.hom).obj F.obj)
          (totalSpaceHomEquiv F T' (g ≫ t)) =
        Scheme.Modules.bigSectionsRestrict F.obj g
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback T.hom).obj F.obj)
            (totalSpaceHomEquiv F T t)) := by
    intro B F T' T g t
    rw [totalSpaceHomEquiv_comp, Scheme.Modules.bigSectionsRestrict_apply]
    erw [Scheme.Modules.unitHomEquivTop_apply]
    change (((Scheme.Modules.pullbackComp g.left T.hom).hom.app F.obj ≫
        (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F.obj).app ⊤)
      ((((Scheme.Modules.pullback g.left).map (totalSpaceHomEquiv F T t)).app ⊤)
        (((Scheme.Modules.pullbackObjUnitIso g.left).inv.app ⊤) (1 : Γ(T'.left, ⊤)))) = _
    congr 1
    have hn := Scheme.Hom.pullbackSections_naturality g.left (𝟙_ T.left.Modules) ⊤
      (totalSpaceHomEquiv F T t) (1 : Γ(T.left, ⊤))
    rw [← Scheme.Hom.pullbackObjUnitIso_inv_app_one g.left] at hn
    erw [Scheme.Modules.unitHomEquivTop_apply]
    exact hn
  have heq : ∀ (w : Over x) (s : (Γₛ[E]).obj (op w.left)),
      AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w).hom).obj
            (E.pullback x).obj)
          (totalSpaceHomEquiv (E.pullback x)
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w)
            (sliceSectionToTotalSpaceMap x w s)) =
        ((E.pullbackIso x).hom.app (op w)).hom s := by
    intro w s
    dsimp only [sliceSectionToTotalSpaceMap]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨heq, ?_⟩
  intro w₁ w₂ g s
  apply (totalSpaceHomEquiv (E.pullback x)
    ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w₁)).injective
  apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
    ((Scheme.Modules.pullback
      ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w₁).hom).obj
      (E.pullback x).obj)).injective
  refine (heq w₁ ((Γₛ[E]).map g.left.op s)).trans ?_
  refine (congrArg (fun τ => τ.hom s) ((E.pullbackIso x).hom.naturality g.op)).trans ?_
  refine (congrArg (Scheme.Modules.bigSectionsRestrict (E.pullback x).obj
    ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map g)) (heq w₂ s).symm).trans ?_
  exact (hcomp (E.pullback x) ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map g)
    (sliceSectionToTotalSpaceMap x w₂ s)).symm

/-- The scheme map over `x.base` attached to a structured arrow `g` over `op w.left`:
pair the classifier of the universal section of `g.right`, transported to the slice
`L g = Over.mk (g.hom.unop ≫ w.hom)`, with the postcomposed base map `L g ⟶ w`. -/
private noncomputable def chartMapK {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (w : Over x)
    (g : StructuredArrow (op w.left) (map G.proj).op) :
    (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
        (Over.mk (g.hom.unop ≫ w.hom)) ⟶
      ((MorphismProperty.Over.forget _ _ x.base).obj
        ((totalSpaceScheme x.base).obj (E.pullback x))) ⨯
        (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w :=
  prod.lift (sliceSectionToTotalSpaceMap x (Over.mk (g.hom.unop ≫ w.hom))
      (G.universal.1 g.right))
    ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map
      (Over.homMk g.hom.unop rfl))

/-- The first projection of `chartMapK` is the section classifier. -/
private theorem chartMapK_fst {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (w : Over x)
    (g : StructuredArrow (op w.left) (map G.proj).op) :
    chartMapK G x w g ≫ prod.fst =
      sliceSectionToTotalSpaceMap x (Over.mk (g.hom.unop ≫ w.hom))
        (G.universal.1 g.right) :=
  prod.lift_fst _ _

/-- The second projection of `chartMapK` is the postcomposed base map. -/
private theorem chartMapK_snd {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (w : Over x)
    (g : StructuredArrow (op w.left) (map G.proj).op) :
    chartMapK G x w g ≫ prod.snd =
      (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map
        (Over.homMk g.hom.unop rfl) :=
  prod.lift_snd _ _

/-- Specialising the abstract product lemma to slice sections of `E`: the bijection
between sections over `w.left` and maps from the postcomposed scheme to the total
space is `sliceSectionToTotalSpaceMap`, natural by its specification, and
`Over.post (forget _)` is an equivalence by the groupoid slice equivalence. The
resulting universal element gives, through `initialStructuredArrowOfUniversalElement`
applied to `G.represents`, an initial object of
`StructuredArrow ((Over.forget x).op.obj w) (map G.proj).op` for every `w`. -/
private theorem augmentationChartInitialExistsWithK {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (w : (Over x)ᵒᵖ) :
    ∃ i : StructuredArrow ((Over.forget x).op.obj w) (map G.proj).op,
      ∃ Kiso : (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
            (Over.mk (i.hom.unop ≫ w.unop.hom)) ≅
          ((MorphismProperty.Over.forget _ _ x.base).obj
            ((totalSpaceScheme x.base).obj (E.pullback x))) ⨯
            (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w.unop,
        Kiso.hom = chartMapK G x w.unop i ∧ Nonempty (Limits.IsInitial i) := by
  haveI : (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).IsEquivalence :=
    groupoidGrothendieckSlice_isEquivalence X.toSchPseudofunctor x
  let Yobj : Over x.base :=
    (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj (E.pullback x))
  let hequiv : ∀ w' : Over x, (Γₛ[E]).obj (op w'.left) ≃
      ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w' ⟶ Yobj) := by
    intro w'
    refine ⟨sliceSectionToTotalSpaceMap x w', fun m =>
      ((E.pullbackIso x).inv.app (op w')).hom
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w').hom).obj
            (E.pullback x).obj)
          (totalSpaceHomEquiv (E.pullback x)
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w') m)), ?_, ?_⟩
    · intro s
      show ((E.pullbackIso x).inv.app (op w')).hom
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback
              ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w').hom).obj
              (E.pullback x).obj)
            (totalSpaceHomEquiv (E.pullback x)
              ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w')
              (sliceSectionToTotalSpaceMap x w' s))) = s
      rw [(sliceSectionToTotalSpaceMap_spec x).1 w' s]
      have happ : ((E.pullbackIso x).hom.app (op w')) ≫
          ((E.pullbackIso x).inv.app (op w')) = 𝟙 _ :=
        congrArg (fun τ => τ.app (op w')) ((E.pullbackIso x).hom_inv_id)
      have hcancel : ∀ v, ((E.pullbackIso x).inv.app (op w')).hom
          (((E.pullbackIso x).hom.app (op w')).hom v) = v :=
        fun v => congrArg (fun φ => φ.hom v) happ
      exact hcancel s
    · intro m
      apply (totalSpaceHomEquiv (E.pullback x)
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w')).injective
      apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w').hom).obj
          (E.pullback x).obj)).injective
      show AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback
              ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w').hom).obj
              (E.pullback x).obj)
            (totalSpaceHomEquiv (E.pullback x)
              ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w')
              (sliceSectionToTotalSpaceMap x w'
                (((E.pullbackIso x).inv.app (op w')).hom
                  (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
                    ((Scheme.Modules.pullback
                      ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w').hom).obj
                      (E.pullback x).obj)
                    (totalSpaceHomEquiv (E.pullback x)
                      ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w') m))))) =
          AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback
              ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w').hom).obj
              (E.pullback x).obj)
            (totalSpaceHomEquiv (E.pullback x)
              ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w') m)
      rw [(sliceSectionToTotalSpaceMap_spec x).1 w'
        (((E.pullbackIso x).inv.app (op w')).hom
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback
              ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w').hom).obj
              (E.pullback x).obj)
            (totalSpaceHomEquiv (E.pullback x)
              ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w') m)))]
      have happ : ((E.pullbackIso x).inv.app (op w')) ≫
          ((E.pullbackIso x).hom.app (op w')) = 𝟙 _ :=
        congrArg (fun τ => τ.app (op w')) ((E.pullbackIso x).inv_hom_id)
      have hcancel : ∀ v, ((E.pullbackIso x).hom.app (op w')).hom
          (((E.pullbackIso x).inv.app (op w')).hom v) = v :=
        fun v => congrArg (fun φ => φ.hom v) happ
      exact hcancel _
  have hnat : ∀ {w₁ w₂ : Over x} (g : w₁ ⟶ w₂) (s : (Γₛ[E]).obj (op w₂.left)),
      hequiv w₁ ((Γₛ[E]).map g.left.op s) =
        (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map g ≫ hequiv w₂ s :=
    fun g s => (sliceSectionToTotalSpaceMap_spec x).2 g s
  obtain ⟨v, a, t, Eiso, ht, hFa, huniv⟩ := universalElementOfProductForEquivWithIso x
    (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)) (Γₛ[E]) Yobj hequiv hnat w.unop
  have hunivGen : ∀ (z : (Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)ᵒᵖ)
      (b : ((Over.forget x).op.obj w) ⟶ z) (uel : (Γₛ[E]).obj z),
      ∃! k : op v.left ⟶ z, (op a.left) ≫ k = b ∧ (Γₛ[E]).map k t = uel := by
    intro z b uel
    obtain ⟨k0, hk, huniq⟩ := huniv z.unop b.unop uel
    refine ⟨op k0, ⟨?_, ?_⟩, ?_⟩
    · have h1 : (k0 ≫ a.left).op = b := by
        rw [hk.1]
        exact Quiver.Hom.op_unop b
      rw [CategoryTheory.op_comp] at h1
      exact h1
    · exact hk.2
    · intro k' hk'
      have hk1 : k'.unop ≫ a.left = b.unop := by
        have h := congrArg Quiver.Hom.unop hk'.1
        rw [CategoryTheory.unop_comp] at h
        simpa using h
      have hk2 : (Γₛ[E]).map k'.unop.op t = uel := hk'.2
      have hkeq := huniq k'.unop ⟨hk1, hk2⟩
      rw [← Quiver.Hom.op_unop k', hkeq]
      rfl
  obtain ⟨i, j, hihom, hjh, _hjinv, hi⟩ :=
    initialStructuredArrowOfUniversalElementWithIso (map G.proj).op (Γₛ[E])
      G.universal G.represents ((Over.forget x).op.obj w) (op v.left) t (op a.left) hunivGen
  have hb : i.hom.unop = j.hom.unop ≫ a.left := by
    rw [hihom, CategoryTheory.unop_comp]
    rfl
  let θleft : (Over.mk (i.hom.unop ≫ w.unop.hom)).left ≅ v.left :=
    ⟨j.hom.unop, j.inv.unop,
      by rw [← CategoryTheory.unop_comp, j.inv_hom_id]; rfl,
      by rw [← CategoryTheory.unop_comp, j.hom_inv_id]; rfl⟩
  have hwθ : θleft.hom ≫ v.hom = (Over.mk (i.hom.unop ≫ w.unop.hom)).hom := by
    show j.hom.unop ≫ v.hom = i.hom.unop ≫ w.unop.hom
    rw [← Over.w a, ← Category.assoc, ← hb]
  let θiso : Over.mk (i.hom.unop ≫ w.unop.hom) ≅ v := Over.isoMk θleft hwθ
  let Kiso := ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).mapIso θiso) ≪≫ Eiso
  refine ⟨i, Kiso, ?_, hi⟩
  show ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map θiso.hom ≫ Eiso.hom) =
    chartMapK G x w.unop i
  apply prod.hom_ext
  · have hspec := (sliceSectionToTotalSpaceMap_spec x).2 θiso.hom t
    rw [show θiso.hom.left.op = j.hom from rfl, hjh] at hspec
    calc ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map θiso.hom ≫
          Eiso.hom) ≫ prod.fst
        = (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map θiso.hom ≫
            (Eiso.hom ≫ prod.fst) := Category.assoc _ _ _
      _ = (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map θiso.hom ≫
            hequiv v t := by rw [← ht]
      _ = sliceSectionToTotalSpaceMap x (Over.mk (i.hom.unop ≫ w.unop.hom))
            (G.universal.1 i.right) := hspec.symm
      _ = chartMapK G x w.unop i ≫ prod.fst := (chartMapK_fst G x w.unop i).symm
  · rw [chartMapK_snd, Category.assoc, ← hFa, ← Functor.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    show θiso.hom.left ≫ a.left = i.hom.unop
    rw [show θiso.hom.left = j.hom.unop from rfl]
    exact hb.symm

/-- Projection of `augmentationChartInitialExistsWithK` forgetting the chart isomorphism. -/
private theorem augmentationChartInitialExists {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (w : (Over x)ᵒᵖ) :
    ∃ i : StructuredArrow ((Over.forget x).op.obj w) (map G.proj).op,
      Nonempty (Limits.IsInitial i) := by
  obtain ⟨i, _, _, hi⟩ := augmentationChartInitialExistsWithK G x w
  exact ⟨i, hi⟩

/-- Change of base for `chartMapK` in the slice over `x.base`: for `h : w₁ ⟶ w₂` in the
slice over `x`, a comma morphism `m : g₂ ⟶ (StructuredArrow.map h.left.op).obj g₁`, and
the lifted arrow `ℓ : L₁ ⟶ L₂` over `(map G.proj).map m.right.unop`, the postcomposition
of `ℓ` followed by `K(w₂, g₂)` equals `K(w₁, g₁)` followed by
`prod.map (𝟙 Y) (H.map h)`. Forgetting to schemes, the first factor is the base of
`m.right.unop`. -/
private theorem chartMapK_changeOfBase {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) {w₁ w₂ : Over x} (h : w₁ ⟶ w₂)
    (g₁ : StructuredArrow (op w₁.left) (map G.proj).op)
    (g₂ : StructuredArrow (op w₂.left) (map G.proj).op)
    (m : g₂ ⟶ (StructuredArrow.map h.left.op).obj g₁)
    (ℓ : Over.mk (g₁.hom.unop ≫ w₁.hom) ⟶ Over.mk (g₂.hom.unop ≫ w₂.hom))
    (hℓ : ℓ.left = (map G.proj).map m.right.unop) :
    (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ ≫ chartMapK G x w₂ g₂ =
      chartMapK G x w₁ g₁ ≫ prod.map (𝟙 _) ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
        (X := x)).map h) := by
  have hw : ℓ.left ≫ g₂.hom.unop = g₁.hom.unop ≫ h.left := by
    have h0 := congrArg Quiver.Hom.unop (StructuredArrow.w m)
    simp only [StructuredArrow.map_obj_hom, CategoryTheory.unop_comp] at h0
    rw [hℓ]
    exact h0
  apply prod.hom_ext
  · have hnat := G.universal.2 m.right
    have hspec := (sliceSectionToTotalSpaceMap_spec x).2 ℓ (G.universal.1 g₂.right)
    calc ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ ≫
          chartMapK G x w₂ g₂) ≫ prod.fst
        = (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ ≫
            (chartMapK G x w₂ g₂ ≫ prod.fst) := Category.assoc _ _ _
      _ = (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ ≫
            sliceSectionToTotalSpaceMap x (Over.mk (g₂.hom.unop ≫ w₂.hom))
              (G.universal.1 g₂.right) := by rw [chartMapK_fst]
      _ = sliceSectionToTotalSpaceMap x (Over.mk (g₁.hom.unop ≫ w₁.hom))
            (G.universal.1 g₁.right) := by
          rw [← hspec]
          congr 1
          rw [hℓ]
          exact hnat
      _ = chartMapK G x w₁ g₁ ≫ prod.fst := (chartMapK_fst G x w₁ g₁).symm
      _ = chartMapK G x w₁ g₁ ≫ (prod.fst ≫ 𝟙 _) :=
          congrArg (fun f => chartMapK G x w₁ g₁ ≫ f) (Category.comp_id prod.fst).symm
      _ = chartMapK G x w₁ g₁ ≫ (prod.map (𝟙 _)
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map h) ≫
            prod.fst) :=
          congrArg (fun f => chartMapK G x w₁ g₁ ≫ f) (prod.map_fst _ _).symm
      _ = (chartMapK G x w₁ g₁ ≫ prod.map (𝟙 _)
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map h)) ≫
            prod.fst := (Category.assoc _ _ _).symm
  · calc ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ ≫
          chartMapK G x w₂ g₂) ≫ prod.snd
        = (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ ≫
            (chartMapK G x w₂ g₂ ≫ prod.snd) := Category.assoc _ _ _
      _ = (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ ≫
            (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map
              (Over.homMk g₂.hom.unop rfl) := by rw [chartMapK_snd]
      _ = (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map
            (ℓ ≫ Over.homMk g₂.hom.unop rfl) := (Functor.map_comp _ _ _).symm
      _ = (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map
            (Over.homMk g₁.hom.unop rfl ≫ h) := by
          congr 1
          apply Over.OverMorphism.ext
          show ℓ.left ≫ g₂.hom.unop = g₁.hom.unop ≫ h.left
          exact hw
      _ = (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map
            (Over.homMk g₁.hom.unop rfl) ≫
            (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map h :=
          Functor.map_comp _ _ _
      _ = (chartMapK G x w₁ g₁ ≫ prod.snd) ≫
            (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map h := by
          rw [chartMapK_snd]
      _ = chartMapK G x w₁ g₁ ≫ (prod.snd ≫
            (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map h) :=
          Category.assoc _ _ _
      _ = chartMapK G x w₁ g₁ ≫ (prod.map (𝟙 _)
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map h) ≫
            prod.snd) :=
          congrArg (fun f => chartMapK G x w₁ g₁ ≫ f) (prod.map_snd _ _).symm
      _ = (chartMapK G x w₁ g₁ ≫ prod.map (𝟙 _)
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map h)) ≫
            prod.snd := (Category.assoc _ _ _).symm

/-- The classifier of the zero section at `w` is the zero point of the total space:
`toUnit ≫ AddMonObj.zero` in the slice over `x.base`. -/
private theorem sliceSectionToTotalSpaceMap_zero {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X}
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (w : Over x) :
    sliceSectionToTotalSpaceMap x w (0 : (Γₛ[E]).obj (op w.left)) =
      (totalSpaceHomEquiv (E.pullback x)
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w)).symm 0 := by
  apply (totalSpaceHomEquiv (E.pullback x)
    ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w)).injective
  apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
    ((Scheme.Modules.pullback
      (((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w).hom)).obj
      (E.pullback x).obj)).injective
  rw [(sliceSectionToTotalSpaceMap_spec (E := E) x).1 w 0,
    Equiv.apply_symm_apply]
  erw [AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_zero]
  exact map_zero ((E.pullbackIso x).hom.app (op w)).hom

/-- The comparison `zeroProj` for a geography: the unopposite of its inverse component at
`w.left` has identity underlying scheme map. The components of `mapCompIso` and `mapIdIso`
are `eqToIso`s, and the equality transport in `proj_zero` does not move the base. -/
private theorem zeroProj_inv_app_unop_forget_map_id {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (w : Over x) :
    (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
      ((NatIso.op (mapCompIso G.zero G.proj) ≪≫
        (eqToIso (congrArg (fun (f : StackInGroupoids.Hom X X) => (map f).op)
          G.proj_zero)) ≪≫
        (NatIso.op (mapIdIso X.toSchPseudofunctor)).symm).inv.app (op w.left)).unop =
      𝟙 w.left.base := by
  have hself : ∀ {S : Scheme.{u}} (p : S = S), eqToHom p = 𝟙 S := by
    intro S p
    cases p
    rfl
  have hbase : ∀ {a b : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (p : a = b),
      (eqToHom p).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base p) := by
    intro a b p
    cases p
    rfl
  simp [Iso.trans_inv, mapCompIso, mapIdIso, eqToHom_unop, hbase]
  exact eqToHom_refl w.left.base _

/-- Factorization of restriction along the initial structured arrow through the chart
map `K`: for every structured arrow `g` over `w`, the structure sheaf map along
`(hi w).to g` is restriction along the inverse of `K(w, i w)` followed by restriction
along `K(w, g)`, using the underlying scheme maps. -/
private theorem chartMapK_factorization {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (i : ∀ w : (Over x)ᵒᵖ, StructuredArrow (op w.unop.left) (map G.proj).op)
    (hi : ∀ w : (Over x)ᵒᵖ, Limits.IsInitial (i w))
    (Kiso : ∀ w : (Over x)ᵒᵖ, (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
        (Over.mk ((i w).hom.unop ≫ w.unop.hom)) ≅
      ((MorphismProperty.Over.forget _ _ x.base).obj
        ((totalSpaceScheme x.base).obj (E.pullback x))) ⨯
        (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w.unop)
    (hKiso : ∀ w : (Over x)ᵒᵖ, (Kiso w).hom = chartMapK G x w.unop (i w))
    (w : (Over x)ᵒᵖ) (g : StructuredArrow (op w.unop.left) (map G.proj).op) :
    𝒪[G.total].obj.map ((hi w).to g).right =
      (Scheme.Γ.mapIso ((Over.forget x.base).mapIso (Kiso w)).symm.op).hom ≫
        Scheme.Γ.map ((Over.forget x.base).map (chartMapK G x w.unop g)).op := by
  have hw_i : ((map G.proj).map ((hi w).to g).right.unop) ≫ (i w).hom.unop =
      g.hom.unop := by
    have h0 := congrArg Quiver.Hom.unop (StructuredArrow.w ((hi w).to g))
    simp only [CategoryTheory.unop_comp] at h0
    exact h0
  let m' : i w ⟶ (StructuredArrow.map (𝟙 w.unop.left).op).obj g :=
    StructuredArrow.homMk ((hi w).to g).right (by
      show (i w).hom ≫ (map G.proj).op.map ((hi w).to g).right =
        (𝟙 w.unop.left).op ≫ g.hom
      rw [StructuredArrow.w ((hi w).to g)]
      simp)
  let ℓ' : Over.mk (g.hom.unop ≫ w.unop.hom) ⟶
      Over.mk ((i w).hom.unop ≫ w.unop.hom) :=
    Over.homMk ((map G.proj).map ((hi w).to g).right.unop) (by
      show ((map G.proj).map ((hi w).to g).right.unop) ≫
          ((i w).hom.unop ≫ w.unop.hom) = g.hom.unop ≫ w.unop.hom
      rw [← Category.assoc, hw_i])
  have hco := chartMapK_changeOfBase G x (𝟙 w.unop) g (i w) m' ℓ' rfl
  have hscheme := congrArg (Over.forget x.base).map hco
  -- Stay in Over.forget x.base so identity objects match.
  have hscheme2 :
      (Over.forget x.base).map
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ') ≫
        (Over.forget x.base).map (Kiso w).hom =
      (Over.forget x.base).map (chartMapK G x w.unop g) := by
    refine (((Over.forget x.base).map_comp
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ')
        (Kiso w).hom).symm).trans ?_
    rw [hKiso w]
    rw [CategoryTheory.Functor.map_id] at hscheme
    have hid : prod.map (𝟙 ((MorphismProperty.Over.forget _ _ x.base).obj
          ((totalSpaceScheme x.base).obj (E.pullback x))))
        (𝟙 ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w.unop)) = 𝟙 _ :=
      prod.map_id_id
    erw [hid, Category.comp_id] at hscheme
    exact hscheme
  have hreassoc :
      (Over.forget x.base).map
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ') =
        (Over.forget x.base).map (chartMapK G x w.unop g) ≫
          (Over.forget x.base).map (Kiso w).inv := by
    have hKhKi :
        (Over.forget x.base).map (Kiso w).hom ≫
          (Over.forget x.base).map (Kiso w).inv =
        𝟙 ((Over.forget x.base).obj
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
            (Over.mk ((i w).hom.unop ≫ w.unop.hom)))) := by
      refine (((Over.forget x.base).map_comp (Kiso w).hom (Kiso w).inv).symm).trans ?_
      exact (congrArg (Over.forget x.base).map (Iso.hom_inv_id (Kiso w))).trans
        ((Over.forget x.base).map_id _)
    refine (Category.comp_id _).symm.trans ?_
    refine (congrArg (_ ≫ ·) hKhKi.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ (Over.forget x.base).map (Kiso w).inv) hscheme2
  -- Bridge: forget on the total stack equals Over.forget of the postcomposed lift.
  have hbridge :
      (Pseudofunctor.CoGrothendieck.forget G.total.toSchPseudofunctor).map ((hi w).to g).right.unop =
        (Over.forget x.base).map
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ') := by
    -- ℓ'.left = (map G.proj).map right.unop; Over.forget ∘ Over.post = base of left;
    -- and forget_X ∘ map G.proj = forget_total.
    rfl
  have h𝒪 : 𝒪[G.total].obj.map ((hi w).to g).right =
      Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget G.total.toSchPseudofunctor).map
        ((hi w).to g).right.unop).op :=
    StackBigFlatSite.structureSheaf_map_op _ _ _
  have hΓ :
      Scheme.Γ.map
        (((Over.forget x.base).map (chartMapK G x w.unop g) ≫
          (Over.forget x.base).map (Kiso w).inv).op) =
      Scheme.Γ.map ((Over.forget x.base).map (Kiso w).inv).op ≫
        Scheme.Γ.map ((Over.forget x.base).map (chartMapK G x w.unop g)).op := by
    rw [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp]
  rw [h𝒪, show (Scheme.Γ.mapIso ((Over.forget x.base).mapIso (Kiso w)).symm.op).hom =
    Scheme.Γ.map ((Over.forget x.base).map (Kiso w).inv).op from rfl, hbridge, hreassoc]
  exact hΓ

/-- The chart map at the zero structured arrow is the zero graph, after forgetting to
schemes: its first component is the zero classifier and its second component is the
identity base map from `zeroProj`. -/
private theorem chartMapK_zeroObj_scheme {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (w : Over x) :
    (Over.forget x.base).map (chartMapK G x w (StructuredArrow.mk (Y := ((map G.zero).op).obj (op w.left))
      ((NatIso.op (mapCompIso G.zero G.proj) ≪≫
              (eqToIso (congrArg (fun (f : StackInGroupoids.Hom X X) => (map f).op)
                G.proj_zero)) ≪≫
              (NatIso.op (mapIdIso X.toSchPseudofunctor)).symm).inv.app (op w.left)))) =
      (Over.forget x.base).map (prod.lift
        (CartesianMonoidalCategory.toUnit
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w) ≫
          (AddMonObj.zero : 𝟙_ (Over x.base) ⟶
            (MorphismProperty.Over.forget _ _ x.base).obj
              ((totalSpaceScheme x.base).obj (E.pullback x)))) (𝟙 _)) := by
  set zeroProj : (map G.zero).op ⋙ (map G.proj).op ≅ 𝟭 _ :=
    NatIso.op (mapCompIso G.zero G.proj) ≪≫
      (eqToIso (congrArg (fun (f : StackInGroupoids.Hom X X) => (map f).op)
        G.proj_zero)) ≪≫
      (NatIso.op (mapIdIso X.toSchPseudofunctor)).symm with hzeroProj
  let Yobj : Over x.base := (MorphismProperty.Over.forget _ _ x.base).obj
    ((totalSpaceScheme x.base).obj (E.pullback x))
  let g0 : StructuredArrow (op w.left) (map G.proj).op :=
    StructuredArrow.mk (Y := ((map G.zero).op).obj (op w.left))
      (zeroProj.inv.app (op w.left))
  have huniv0 : G.universal.1 g0.right =
      (0 : (Γₛ[E]).obj (op ((map G.proj).obj ((map G.zero).obj w.left)))) :=
    G.zero_universal w.left
  have hz : (totalSpaceHomEquiv (E.pullback x)
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
          (Over.mk (g0.hom.unop ≫ w.hom)))).symm 0 =
      CartesianMonoidalCategory.toUnit
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
            (Over.mk (g0.hom.unop ≫ w.hom))) ≫
        (AddMonObj.zero : 𝟙_ (Over x.base) ⟶ Yobj) :=
    (totalSpaceHomEquiv (E.pullback x) _).symm_apply_eq.mpr
      (totalSpaceHomEquiv_toUnit_comp_zero _ _).symm
  have hgen : ∀ {C : Type (u+1)} [Category.{u} C] [HasBinaryProducts C]
      [SemiCartesianMonoidalCategory C] {A B Y : C} (u : A ⟶ B) (z : 𝟙_ C ⟶ Y)
      (k : A ⟶ Y ⨯ B), k ≫ prod.fst = CartesianMonoidalCategory.toUnit A ≫ z →
      k ≫ prod.snd = u → k = u ≫ prod.lift (CartesianMonoidalCategory.toUnit B ≫ z) (𝟙 B) := by
    intro C _ _ _ A B Y u z k hk1 hk2
    apply prod.hom_ext
    · rw [hk1, Category.assoc, prod.lift_fst, ← Category.assoc]
      exact congrArg (· ≫ z) (SemiCartesianMonoidalCategory.toUnit_unique _ _)
    · rw [hk2, Category.assoc, prod.lift_snd, Category.comp_id]
  have hk1 : chartMapK G x w g0 ≫ prod.fst =
      CartesianMonoidalCategory.toUnit
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
            (Over.mk (g0.hom.unop ≫ w.hom))) ≫
        (AddMonObj.zero : 𝟙_ (Over x.base) ⟶ Yobj) := by
    rw [chartMapK_fst, huniv0, sliceSectionToTotalSpaceMap_zero, hz]
  have hchart := hgen (((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map
      (Over.homMk g0.hom.unop rfl)) :
        (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
            (Over.mk (g0.hom.unop ≫ w.hom)) ⟶
          (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w)
    (AddMonObj.zero : 𝟙_ (Over x.base) ⟶ Yobj)
    (chartMapK G x w g0) hk1
    (chartMapK_snd G x w g0)
  have hu : (Over.forget x.base).map (((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map (Over.homMk g0.hom.unop rfl)) : (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk (g0.hom.unop ≫ w.hom)) ⟶ (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w) = 𝟙 _ := by
    show (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map (zeroProj.inv.app (op w.left)).unop = 𝟙 _
    exact zeroProj_inv_app_unop_forget_map_id G x w
  have hfinal : (Over.forget x.base).map (chartMapK G x w g0) =
      (Over.forget x.base).map (prod.lift
        (CartesianMonoidalCategory.toUnit
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w) ≫
          (AddMonObj.zero : 𝟙_ (Over x.base) ⟶ Yobj))
        (𝟙 ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w))) := by
    rw [hchart]
    erw [Functor.map_comp, hu, Category.id_comp]
    rfl
  exact hfinal

private theorem chartMapK_graph_scheme {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (y : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)
    (a : (map G.proj).obj y ⟶ x) :
    (Over.forget x.base).map (chartMapK G x (Over.mk a)
    (StructuredArrow.mk (Y := op y) (𝟙 _))) =
  (Over.forget x.base).map (prod.lift
    ((totalSpaceHomEquiv (E.pullback x)
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a))).symm
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback
          (((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a)).hom)).obj
          (E.pullback x).obj)).symm
        ((E.pullbackIso x).hom.app (op (Over.mk a)) (G.universal.1 (op y)))))
    (𝟙 _))  := by
  let g1 : StructuredArrow (op (Over.mk a).left) (map G.proj).op :=
    StructuredArrow.mk (Y := op y) (𝟙 _)
  have hgen : ∀ {C : Type (u+1)} [Category.{u} C] [HasBinaryProducts C] {A B Y : C}
      (u : A ⟶ B) (t : B ⟶ Y) (k : A ⟶ Y ⨯ B),
      k ≫ prod.fst = u ≫ t → k ≫ prod.snd = u →
      k = u ≫ prod.lift t (𝟙 B) := by
    intro C _ _ A B Y u t k hk1 hk2
    apply prod.hom_ext
    · rw [hk1, Category.assoc, prod.lift_fst]
    · rw [hk2, Category.assoc, prod.lift_snd, Category.comp_id]
  have hk1 : chartMapK G x (Over.mk a) g1 ≫ prod.fst =
      (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map
          (Over.homMk g1.hom.unop rfl) ≫
        ((totalSpaceHomEquiv (E.pullback x)
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a))).symm
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback
              (((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a)).hom)).obj
              (E.pullback x).obj)).symm
            ((E.pullbackIso x).hom.app (op (Over.mk a)) (G.universal.1 (op y))))) := by
    rw [chartMapK_fst]
    let θ : Over.mk (g1.hom.unop ≫ a) ⟶ Over.mk a := Over.homMk g1.hom.unop rfl
    have hspec := (sliceSectionToTotalSpaceMap_spec x).2 θ (G.universal.1 (op y))
    have hmap : (Γₛ[E]).map θ.left.op (G.universal.1 (op y)) =
        G.universal.1 (op y) := by
      simp [θ, g1]
      rfl
    rw [hmap] at hspec
    exact hspec
  have hchart := hgen (((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map
      (Over.homMk g1.hom.unop rfl)) :
        (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
            (Over.mk (g1.hom.unop ≫ a)) ⟶
          (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a))
    ((totalSpaceHomEquiv (E.pullback x)
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a))).symm
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback
          (((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a)).hom)).obj
          (E.pullback x).obj)).symm
        ((E.pullbackIso x).hom.app (op (Over.mk a)) (G.universal.1 (op y)))))
    (chartMapK G x (Over.mk a) g1) hk1
    (chartMapK_snd G x (Over.mk a) g1)
  have hu : (Over.forget x.base).map
      (((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map
        (Over.homMk g1.hom.unop rfl)) :
          (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
              (Over.mk (g1.hom.unop ≫ a)) ⟶
            (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a)) = 𝟙 _ := by
    show (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map (𝟙 _) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  have hfinal : (Over.forget x.base).map (chartMapK G x (Over.mk a) g1) =
      (Over.forget x.base).map (prod.lift
        ((totalSpaceHomEquiv (E.pullback x)
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a))).symm
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback
              (((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a)).hom)).obj
              (E.pullback x).obj)).symm
            ((E.pullbackIso x).hom.app (op (Over.mk a)) (G.universal.1 (op y)))))
        (𝟙 ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj (Over.mk a)))) := by
    rw [hchart]
    erw [Functor.map_comp, hu, Category.id_comp]
  exact hfinal

/-- For every `w` in the opposite slice `(Over x)ᵒᵖ` over a base scheme `x`, the category
`StructuredArrow (G'.obj w) (map G.proj).op`, i.e. `StructuredArrow (op u) P.op` for `u`
the point underlying `unop w` and `P = map G.proj` (equivalently `(P ↓ u)ᵒᵖ`, not
`StructuredArrow u P`), has an initial object, namely the universal point over the
product of the pulled-back bundle's total space with the slice scheme, and the value
of the total stack's structure sheaf at that point is identified with global functions
on the product, naturally in `w`, compatibly with the zero section, with restriction
along every object of that structured-arrow category, and with the graph of the
classifying map of a universal section. -/
@[blueprint "bundle_geometry_augmentation_chart_initial"]
theorem bundleGeometry_augmentationChartInitial {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    {G : BundleTotalGeography X hX r E} :
    ∀ (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor),
      let F := (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).op
      let G' := (Over.forget x).op
      let Y := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj
        (E.pullback x))
      let A' := schemeSliceAugmentedFunctions Y AddMonObj.zero
      ∃ (i : ∀ w : (Over x)ᵒᵖ, StructuredArrow (G'.obj w) (map G.proj).op)
        (hi : ∀ w, IsInitial (i w))
        (v : ∀ w, 𝒪[G.total].obj.obj (i w).right ≅ (F ⋙ A'.left.right).obj w),
        (∀ {w w' : (Over x)ᵒᵖ} (φ : w' ⟶ w),
          (v w').hom ≫ (F ⋙ A'.left.right).map φ =
            𝒪[G.total].obj.map
              ((hi w').to ((StructuredArrow.map (G'.map φ)).obj (i w))).right ≫ (v w).hom) ∧
        (∀ w,
          let zeroProj : (map G.zero).op ⋙ (map G.proj).op ≅ 𝟭 _ :=
            NatIso.op (mapCompIso G.zero G.proj) ≪≫
              (eqToIso (congrArg (fun (f : StackInGroupoids.Hom X X) => (map f).op)
                G.proj_zero)) ≪≫
              (NatIso.op (mapIdIso X.toSchPseudofunctor)).symm
          (v w).hom ≫ (Functor.whiskerLeft F A'.hom.right).app w =
            𝒪[G.total].obj.map ((hi w).to
              (StructuredArrow.mk (Y := ((map G.zero).op).obj (G'.obj w))
                (zeroProj.inv.app (G'.obj w)))).right) ∧
        (∀ (w : (Over x)ᵒᵖ) (g : StructuredArrow (G'.obj w) (map G.proj).op),
          (Functor.whiskerLeft F A'.left.hom).app w ≫ (v w).inv ≫
              𝒪[G.total].obj.map ((hi w).to g).right =
            𝒪[X].obj.map g.hom) ∧
        ∀ (y : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)
          (a : (map G.proj).obj y ⟶ x),
          let w := Over.mk a
          let q := F.unop.obj w
          let s := (E.pullbackIso x).hom.app (op w) (G.universal.1 (op y))
          let M := (Scheme.Modules.pullback q.hom).obj (E.pullback x).obj
          let t : q ⟶ Y := (totalSpaceHomEquiv (E.pullback x) q).symm
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M).symm s)
          let graph : q ⟶ Y ⨯ q := Limits.prod.lift t (𝟙 q)
          𝒪[G.total].obj.map ((hi (op w)).to
              (StructuredArrow.mk (Y := op y) (𝟙 _))).right =
            (v (op w)).hom ≫ Scheme.Γ.map ((Over.forget x.base).map graph).op := by
  intro x
  have hchoose : ∀ w : (Over x)ᵒᵖ, ∃ (i : StructuredArrow (op w.unop.left) (map G.proj).op)
      (hi : Limits.IsInitial i)
      (Kiso : (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj
          (Over.mk (i.hom.unop ≫ w.unop.hom)) ≅
        ((MorphismProperty.Over.forget _ _ x.base).obj
          ((totalSpaceScheme x.base).obj (E.pullback x))) ⨯
          (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).obj w.unop),
      Kiso.hom = chartMapK G x w.unop i := by
    intro w
    obtain ⟨i, Kiso, hK, ⟨hi⟩⟩ := augmentationChartInitialExistsWithK G x w
    exact ⟨i, hi, Kiso, hK⟩
  choose i hi Kiso hKiso using hchoose
  let v := fun w => Scheme.Γ.mapIso (((Over.forget x.base).mapIso (Kiso w)).symm.op)
  let H := Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)
  let Y : Over x.base := (MorphismProperty.Over.forget _ _ x.base).obj
    ((totalSpaceScheme x.base).obj (E.pullback x))
  have hΓcomp {A B C : Over x.base} (f : A ⟶ B) (g : B ⟶ C) :
      Scheme.Γ.map ((Over.forget x.base).map g).op ≫
        Scheme.Γ.map ((Over.forget x.base).map f).op =
      Scheme.Γ.map ((Over.forget x.base).map (f ≫ g)).op := by
    rw [Functor.map_comp, op_comp, Functor.map_comp]
  have hfact := chartMapK_factorization G x i hi Kiso hKiso
  refine ⟨i, hi, v, ?_, ?_, ?_, ?_⟩
  · intro w w' φ
    have hw' : ((map G.proj).map
        ((hi w').to ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i w))).right.unop) ≫
        (i w').hom.unop = (i w).hom.unop ≫ φ.unop.left := by
      have h0 := congrArg Quiver.Hom.unop
        (StructuredArrow.w ((hi w').to ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i w))))
      simp only [StructuredArrow.map_obj_hom, CategoryTheory.unop_comp] at h0
      exact h0
    let ℓ : Over.mk ((i w).hom.unop ≫ w.unop.hom) ⟶
        Over.mk ((i w').hom.unop ≫ w'.unop.hom) :=
      Over.homMk ((map G.proj).map
        ((hi w').to ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i w))).right.unop) (by
        show ((map G.proj).map
            ((hi w').to ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i w))).right.unop) ≫
            ((i w').hom.unop ≫ w'.unop.hom) = (i w).hom.unop ≫ w.unop.hom
        rw [← Category.assoc, hw', Category.assoc, Over.w φ.unop])
    have hco := chartMapK_changeOfBase G x φ.unop (i w) (i w')
      ((hi w').to ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i w))) ℓ rfl
    let p := prod.map (𝟙 Y) (H.map φ.unop)
    have hnat : p ≫ (Kiso w').inv =
        (Kiso w).inv ≫ H.map ℓ := by
      rw [← hKiso w', ← hKiso w] at hco
      have hinv {A B C D : Over x.base} (e : A ≅ B) (e' : C ≅ D)
          (s : A ⟶ C) (t : B ⟶ D) (h : s ≫ e'.hom = e.hom ≫ t) :
          t ≫ e'.inv = e.inv ≫ s := by
        rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← h,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact hinv (Kiso w) (Kiso w') (H.map ℓ) p hco
    have h𝒪 : 𝒪[G.total].obj.map
        ((hi w').to ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i w))).right =
        Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget G.total.toSchPseudofunctor).map
          ((hi w').to ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i w))).right.unop).op :=
      StackBigFlatSite.structureSheaf_map_op _ _ _
    have hFℓ : (Pseudofunctor.CoGrothendieck.forget G.total.toSchPseudofunctor).map
        ((hi w').to ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i w))).right.unop =
        (Over.forget x.base).map ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).map ℓ) :=
      rfl
    have hmap := schemeSliceAugmentedFunctions_left_right_map Y AddMonObj.zero (H.map φ.unop)
    refine (congrArg (fun f => (v w').hom ≫ f) hmap).trans ?_
    refine (hΓcomp p (Kiso w').inv).trans ?_
    refine (congrArg Scheme.Γ.map
      (congrArg Quiver.Hom.op (congrArg (Over.forget x.base).map hnat))).trans ?_
    refine (hΓcomp (Kiso w).inv (H.map ℓ)).symm.trans ?_
    exact congrArg (fun f => f ≫ (v w).hom)
      ((congrArg Scheme.Γ.map (congrArg Quiver.Hom.op hFℓ.symm)).trans h𝒪.symm)
  · intro w zeroProj
    refine (congrArg (fun f => (v w).hom ≫ f) ?_).trans
      (hfact w (StructuredArrow.mk (Y := ((map G.zero).op).obj ((Over.forget x).op.obj w))
        (zeroProj.inv.app ((Over.forget x).op.obj w)))).symm
    have hscheme := chartMapK_zeroObj_scheme G x w.unop
    exact (schemeSliceAugmentedFunctions_hom_right_app Y AddMonObj.zero (H.obj w.unop)).trans
      (congrArg Scheme.Γ.map (congrArg Quiver.Hom.op hscheme.symm))
  · intro w g
    have h𝒪X : 𝒪[X].obj.map g.hom =
        Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map g.hom.unop).op :=
      StackBigFlatSite.structureSheaf_map_op _ _ _
    let K := chartMapK G x w.unop g
    rw [hfact w g]
    refine (congrArg (fun f => (schemeSliceAugmentedFunctions Y AddMonObj.zero).left.hom.app
      (op (H.obj w.unop)) ≫ f) (Iso.inv_hom_id_assoc (v w)
        (Scheme.Γ.map ((Over.forget x.base).map K).op))).trans ?_
    refine (congrArg (fun f => f ≫ Scheme.Γ.map ((Over.forget x.base).map K).op)
      (schemeSliceAugmentedFunctions_left_hom_app Y AddMonObj.zero (H.obj w.unop))).trans ?_
    let q : Over x.base := H.obj w.unop
    let π : Y ⨯ q ⟶ q := prod.snd
    refine (hΓcomp K π).trans ?_
    exact (congrArg Scheme.Γ.map (congrArg Quiver.Hom.op
      (congrArg (Over.forget x.base).map (chartMapK_snd G x w.unop g)))).trans h𝒪X.symm
  · intro y a
    refine (hfact (op (Over.mk a))
      (StructuredArrow.mk (Y := op y) (𝟙 _))).trans ?_
    have hscheme := chartMapK_graph_scheme G x y a
    exact congrArg (fun f => (v (op (Over.mk a))).hom ≫ f)
      (congrArg Scheme.Γ.map (congrArg Quiver.Hom.op hscheme))

end HodgeAtoms.Stack
