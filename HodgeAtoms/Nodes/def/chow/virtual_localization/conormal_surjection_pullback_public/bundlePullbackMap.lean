module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.base_change_section.api
import HodgeAtoms.Nodes.«def».section_elements_precomp.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A section along `P` whose elements functor is an equivalence maps to every other section along
`P` by a unique transformation of presheaves; here its existence. -/
private theorem exists_natTrans_of_representing_section {C : Type*} [Category* C] {D : Type*}
    [Category* D] (P : C ⥤ D) (F G : D ⥤ Type u) (a : (P ⋙ F).sections) (b : (P ⋙ G).sections)
    (ha : (sectionElementsPrecomp P F a).IsEquivalence) :
    ∃ Φ : F ⟶ G, ∀ y : C, Φ.app (P.obj y) (a.1 y) = b.1 y := by
  rw [sectionElementsPrecomp_def] at ha
  let Ea : C ⥤ F.Elements :=
    { obj := fun y => F.elementsMk (P.obj y) (a.1 y)
      map := fun f => Functor.Elements.homMk (P.map f) (a.2 f) }
  have : Ea.IsEquivalence := ha
  let e := Ea.asEquivalence
  let ε : ∀ x : F.Elements, P.obj (e.inverse.obj x) ⟶ x.1 := fun x => (e.counitIso.hom.app x).hom
  have hb : ∀ {y y' : C} (k : y ⟶ y'), G.map (P.map k) (b.1 y) = b.1 y' := fun k => b.2 k
  have hcomp : ∀ {d₀ d₁ d₂ : D} (f : d₀ ⟶ d₁) (g : d₁ ⟶ d₂) (t : G.obj d₀),
      G.map g (G.map f t) = G.map (f ≫ g) t := by
    intro d₀ d₁ d₂ f g t
    rw [Functor.map_comp]
    rfl
  let Φ : ∀ d : D, F.obj d → G.obj d := fun d s =>
    G.map (ε (F.elementsMk d s)) (b.1 (e.inverse.obj (F.elementsMk d s)))
  have hnat : ∀ {d d' : D} (g : d ⟶ d') (s : F.obj d), Φ d' (F.map g s) = G.map g (Φ d s) := by
    intro d d' g s
    let G₀ : F.elementsMk d s ⟶ F.elementsMk d' (F.map g s) := Functor.Elements.homMk g rfl
    have hε : P.map (e.inverse.map G₀) ≫ ε (F.elementsMk d' (F.map g s)) =
        ε (F.elementsMk d s) ≫ g := congrArg (fun k => k.hom) (e.counitIso.hom.naturality G₀)
    refine (congrArg (G.map _) (hb (e.inverse.map G₀)).symm).trans ?_
    refine (hcomp _ _ _).trans ?_
    rw [hε]
    exact (hcomp _ _ _).symm
  refine ⟨{ app := fun d => TypeCat.ofHom (Φ d), naturality := fun d d' g => ?_ }, fun y => ?_⟩
  · ext s
    exact hnat g s
  · change G.map (ε (Ea.obj y)) (b.1 (e.inverse.obj (Ea.obj y))) = b.1 y
    have h : ε (Ea.obj y) = P.map (e.unitInv.app y) :=
      congrArg (fun k => k.hom) (e.counit_app_functor y)
    rw [h]
    exact hb _

/-- Two sections of presheaves along the same functor, each identifying its source with the category
of elements of its presheaf, differ by an isomorphism of the presheaves. -/
private theorem exists_iso_of_representing_sections {C : Type*} [Category* C] {D : Type*} [Category* D]
    (P : C ⥤ D) (F G : D ⥤ Type u) (a : (P ⋙ F).sections) (b : (P ⋙ G).sections)
    (ha : (sectionElementsPrecomp P F a).IsEquivalence)
    (hb : (sectionElementsPrecomp P G b).IsEquivalence) :
    ∃ Φ : F ≅ G, ∀ y : C, Φ.hom.app (P.obj y) (a.1 y) = b.1 y := by
  obtain ⟨Φ, hΦ⟩ := exists_natTrans_of_representing_section P F G a b ha
  obtain ⟨Ψ, hΨ⟩ := exists_natTrans_of_representing_section P G F b a hb
  have key : ∀ (F G : D ⥤ Type u) (a : (P ⋙ F).sections) (b : (P ⋙ G).sections)
      (_ : (sectionElementsPrecomp P F a).IsEquivalence) (Φ : F ⟶ G) (Ψ : G ⟶ F)
      (_ : ∀ y : C, Φ.app (P.obj y) (a.1 y) = b.1 y)
      (_ : ∀ y : C, Ψ.app (P.obj y) (b.1 y) = a.1 y), Φ ≫ Ψ = 𝟙 F := by
    intro F G a b ha Φ Ψ hΦ hΨ
    ext d s
    obtain ⟨y, ⟨i⟩⟩ := ha.essSurj.mem_essImage (F.elementsMk d s)
    rw [sectionElementsPrecomp_obj] at i
    have hs : F.map i.hom.hom (a.1 y) = s := i.hom.map_val
    have hyd : ∀ t : F.obj (P.obj y), Ψ.app d (Φ.app d (F.map i.hom.hom t)) =
        F.map i.hom.hom (Ψ.app (P.obj y) (Φ.app (P.obj y) t)) := by
      intro t
      have h₁ : Φ.app d (F.map i.hom.hom t) = G.map i.hom.hom (Φ.app (P.obj y) t) :=
        ConcreteCategory.congr_hom (Φ.naturality i.hom.hom) t
      rw [h₁]
      exact ConcreteCategory.congr_hom (Ψ.naturality i.hom.hom) _
    change Ψ.app d (Φ.app d s) = s
    rw [← hs, hyd, hΦ, hΨ]
  exact ⟨⟨Φ, Ψ, key F G a b ha Φ Ψ hΦ hΨ, key G F b a hb Ψ Φ hΨ hΦ⟩, hΦ⟩

/-- The universal section of every total space of `E` is the tautological section of the section
stack followed by an isomorphism of the presheaves of sections. -/
private theorem exists_universal_iso_section {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {r : ℕ} (E : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E) :
    ∃ (univ : ((Pseudofunctor.CoGrothendieck.map V.proj).op ⋙
          ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat)).sections)
      (Φ : (bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat ≅
        E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat),
      (∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
        V.universal.1 (op y) = Φ.hom.app (op ((Pseudofunctor.CoGrothendieck.map V.proj).obj y))
          (univ.1 (op y))) ∧
      ∀ {Y : StackInGroupoids.{u}}
        (f : Y.toSchPseudofunctor ⟶ V.total.toSchPseudofunctor)
        (y : Y.toSchPseudofunctor.CoGrothendieck),
        ∃ h : (Pseudofunctor.CoGrothendieck.map V.proj).obj
            ((Pseudofunctor.CoGrothendieck.map f).obj y) =
              cartesianBundleSectionStack_base (bundleSectionSheaf X E) f y,
          univ.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
            ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
              (cartesianBundleSectionStack_sec (bundleSectionSheaf X E) f y) := by
  obtain ⟨univ, hEquiv, -, -, hsec⟩ :=
    cartesianBundleSectionStack_represents_explicit X (bundleSectionSheaf X E)
  have ha : (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map V.proj).op
      ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat) univ).IsEquivalence := by
    rw [sectionElementsPrecomp_def]
    exact hEquiv
  obtain ⟨Φ, hΦ⟩ := exists_iso_of_representing_sections (Pseudofunctor.CoGrothendieck.map V.proj).op
    ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat)
    (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) univ V.universal ha V.represents
  exact ⟨univ, Φ, fun y => (hΦ (op y)).symm, fun f y => ⟨_, hsec f y⟩⟩

/-- **The map of total spaces over a map of bases.** Let `E₁` on `Y` be identified with the pullback of
`E` along `g : Y ⟶ X`. For any total spaces of `E` and `E₁` there is a map between them over `g` under
which the universal section of `E` restricts to that of `E₁`, and the square over the two projections
is 2-Cartesian. -/
@[blueprint "vector_bundle_total_space_map_universal"]
theorem exists_bundleTotal_map_universal {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) {r : ℕ} (E : StackFiniteLocallyFreeModule X)
    (E₁ : StackFiniteLocallyFreeModule Y)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection Y hY r E₁)
    (g : StackInGroupoids.Hom Y X)
    (τ : E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      (Pseudofunctor.CoGrothendieck.map g).op ⋙
        (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)) :
    ∃ u : StackInGroupoids.Hom V₁.total V.total,
      IsTwoCartesian u V₁.proj V.proj g ∧ u.vcomp V.proj = V₁.proj.vcomp g ∧
      ∀ y : V₁.total.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (Pseudofunctor.CoGrothendieck.map V.proj).obj
              ((Pseudofunctor.CoGrothendieck.map u).obj y) =
            (Pseudofunctor.CoGrothendieck.map g).obj ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y),
          V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map u).obj y)) =
            (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
              (τ.hom.app (op ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y))
                (V₁.universal.1 (op y))) := by
  obtain ⟨univ, Φ, hΦ, hsec⟩ := exists_universal_iso_section hX E V
  obtain ⟨univ₁, Φ₁, hΦ₁, hsec₁⟩ := exists_universal_iso_section hY E₁ V₁
  obtain ⟨L, hL, sq, -, hsecL⟩ := cartesianBundleSectionStack_baseChangeSquareAt_sec g
    (bundleSectionSheaf Y E₁) (bundleSectionSheaf X E)
    (Φ₁ ≪≫ τ ≪≫ Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map g).op Φ.symm)
  have hb : ∀ y : V₁.total.toSchPseudofunctor.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.map V.proj).obj ((Pseudofunctor.CoGrothendieck.map L).obj y) =
        (Pseudofunctor.CoGrothendieck.map g).obj
          ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y) := by
    intro y
    obtain ⟨h₂, -⟩ := hsec L y
    obtain ⟨hz, -⟩ := hsecL y
    obtain ⟨h₁, -⟩ := hsec₁ (𝟙 _) y
    exact (h₂.trans hz).trans (congrArg (Pseudofunctor.CoGrothendieck.map g).obj h₁.symm)
  refine ⟨L, ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩, hL, fun y => ⟨hb y, ?_⟩⟩
  obtain ⟨h₂, hs₂⟩ := hsec L y
  obtain ⟨hz, hs⟩ := hsecL y
  obtain ⟨h₁, hs₁⟩ := hsec₁ (𝟙 _) y
  have hcomp : ∀ {a b c : X.toSchPseudofunctor.CoGrothendieck} (p : a = b) (q : b = c)
      (x : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op c)),
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom p).op
        ((E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom q).op x) =
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        (eqToHom (p.trans q)).op x := by
    intro a b c p q x
    subst p q
    simp
    rfl
  have key : ∀ (b : Y.toSchPseudofunctor.CoGrothendieck)
      (t : ((bundleSectionSheaf Y E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op b))
      (e₁ : (Pseudofunctor.CoGrothendieck.map V₁.proj).obj y = b)
      (a : X.toSchPseudofunctor.CoGrothendieck)
      (e₂ : a = (Pseudofunctor.CoGrothendieck.map g).obj b)
      (e : a = (Pseudofunctor.CoGrothendieck.map g).obj
        ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y)),
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom e₂).op
          (τ.hom.app (op b) (Φ₁.hom.app (op b) t)) =
        (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom e).op
          (τ.hom.app (op ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y))
            (Φ₁.hom.app (op ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y))
              (((bundleSectionSheaf Y E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
                (eqToHom e₁).op t))) := by
    intro b t e₁ a e₂ e
    subst e₁
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hΦn : ∀ {a b : X.toSchPseudofunctor.CoGrothendieck} (p : a = b)
      (x : ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op b)),
      Φ.hom.app (op a) (((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom p).op x) =
        (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom p).op
          (Φ.hom.app (op b) x) :=
    fun p x => ConcreteCategory.congr_hom (Φ.hom.naturality (eqToHom p).op) x
  have hinv : ∀ (a : X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
      (x : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj a),
      Φ.hom.app a (Φ.inv.app a x) = x :=
    fun a x => ConcreteCategory.congr_hom (Φ.inv_hom_id_app a) x
  have hα : ∀ (b : Y.toSchPseudofunctor.CoGrothendieck)
      (t : ((bundleSectionSheaf Y E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op b)),
      (Φ₁ ≪≫ τ ≪≫ Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map g).op Φ.symm).hom.app
          (op b) t =
        Φ.inv.app (op ((Pseudofunctor.CoGrothendieck.map g).obj b))
          (τ.hom.app (op b) (Φ₁.hom.app (op b) t)) := fun _ _ => rfl
  have hu₁ : univ₁.1 (op y) =
      ((bundleSectionSheaf Y E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h₁).op
        (cartesianBundleSectionStack_sec (bundleSectionSheaf Y E₁) (𝟙 _) y) := hs₁
  refine (hΦ _).trans ?_
  rw [hs₂, hs, hΦn, hΦn, hα, hΦ₁ y, hu₁, hcomp]
  refine (congrArg _ (hinv _ _)).trans ?_
  exact key _ _ h₁ _ _ _

end HodgeAtoms.Stack
