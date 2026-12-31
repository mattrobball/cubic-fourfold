module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.Sites.Canonical
import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions
import TauCeti.AlgebraicGeometry.Pullback.Carrier

public section
open CategoryTheory Limits Opposite AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- A map to a scheme glued from two closed pieces along a common closed subscheme that avoids the
second piece factors through the first. -/
theorem exists_lift_of_isPushout {Z X Y P T : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y} {a : X ⟶ P}
    {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion a]
    [IsClosedImmersion b] (h : IsPushout i j a b) (σ : T ⟶ P) (hσ : ∀ t, σ t ∉ Set.range b) :
    ∃ τ : T ⟶ X, τ ≫ a = σ := by
  let U : P.Opens := ⟨(Set.range b)ᶜ, (Scheme.Hom.isClosedEmbedding b).isClosed_range.isOpen_compl⟩
  have hU : b ⁻¹ᵁ U = ⊥ := by
    ext y
    exact ⟨fun h => h ⟨y, rfl⟩, fun h => h.elim⟩
  have : IsIso (a ∣_ U) :=
    Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_isPushout_of_preimage_eq_bot h U hU
  have hr : Set.range σ ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    exact hσ t
  refine ⟨IsOpenImmersion.lift U.ι σ hr ≫ inv (a ∣_ U) ≫ (a ⁻¹ᵁ U).ι, ?_⟩
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
    IsOpenImmersion.lift_fac]

/-- In a scheme glued from two closed pieces along a common closed subscheme, the first piece meets
the second in that subscheme. -/
theorem range_of_isPushout {Z X Y P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y} {a : X ⟶ P}
    {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j] (h : IsPushout i j a b) (x : X) :
    a x ∈ Set.range b ↔ x ∈ Set.range i := by
  have := h.hasPushout
  have hp := Stacks.AlgebraicGeometry.isPullback_pushout_of_isClosedImmersion i j
  have hq : IsPullback i j a b := hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) h.isoPushout.symm
    (by simp) (by simp) (by simp) (by simp)
  rw [AlgebraicGeometry.Scheme.Pullback.range_fst_of_isPullback hq]
  rfl

variable {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (K : CoGrothendieck Q ⥤ Scheme.{u})
  (b : ∀ z, K.obj z ⟶ z.base)

/-- The sections of a family of schemes over all objects of a stack. -/
noncomputable abbrev sectionPresheaf (h : ∀ {z w : CoGrothendieck Q} (f : z ⟶ w),
    IsPullback (K.map f) (b z) (b w) f.base) : (CoGrothendieck Q)ᵒᵖ ⥤ Type u where
  obj z := { s : z.unop.base ⟶ K.obj z.unop // s ≫ b z.unop = 𝟙 _ }
  map {w z} f := ↾fun s => ⟨(h f.unop).lift (f.unop.base ≫ s.1) (𝟙 _) (by
    rw [Category.assoc, s.2, Category.comp_id, Category.id_comp]), (h f.unop).lift_snd _ _ _⟩
  map_id z := by
    ext s
    refine (h (𝟙 z.unop)).hom_ext ?_ ?_
    · exact ((h _).lift_fst _ _ _).trans (by simp)
    · exact ((h _).lift_snd _ _ _).trans s.2.symm
  map_comp {x y z} f g := by
    ext s
    refine (h (g.unop ≫ f.unop)).hom_ext ?_ ?_
    · refine ((h _).lift_fst _ _ _).trans ?_
      rw [K.map_comp]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ K.map f.unop) ((h g.unop).lift_fst _ _ _).symm)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (g.unop.base ≫ ·) ((h f.unop).lift_fst _ _ _).symm)
      exact Category.assoc _ _ _
    · exact ((h _).lift_snd _ _ _).trans ((h _).lift_snd _ _ _).symm

variable (h : ∀ {z w : CoGrothendieck Q} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base)

/-- The restriction of a section, followed by the map of families. -/
theorem sectionPresheaf_map_comp {z w : CoGrothendieck Q} (f : z ⟶ w)
    (s : (sectionPresheaf K b h).obj (op w)) :
    ((sectionPresheaf K b h).map f.op s).1 ≫ K.map f = f.base ≫ s.1 :=
  (h f).lift_fst _ _ _

/-- A section is the restriction of another one if the map of families carries it there. -/
theorem sectionPresheaf_map_eq {z w : CoGrothendieck Q} (f : z ⟶ w)
    (s : (sectionPresheaf K b h).obj (op w)) (t : (sectionPresheaf K b h).obj (op z))
    (e : t.1 ≫ K.map f = f.base ≫ s.1) : (sectionPresheaf K b h).map f.op s = t :=
  Subtype.ext ((h f).hom_ext ((sectionPresheaf_map_comp K b h f s).trans e.symm)
    (((sectionPresheaf K b h).map f.op s).2.trans t.2.symm))

/-- Sections that agree on a flat cover are equal. -/
theorem sectionPresheaf_separated (z : CoGrothendieck Q) (R : Sieve z.base)
    (hR : R ∈ Scheme.fppfTopology z.base) (σ σ' : (sectionPresheaf K b h).obj (op z))
    (H : ∀ (V : Scheme.{u}) (g : V ⟶ z.base), R g → ∃ (q : Q.obj ⟨op V⟩)
      (e : CoGrothendieck.mk V q ⟶ z), e.base = g ∧
        (sectionPresheaf K b h).map e.op σ = (sectionPresheaf K b h).map e.op σ') : σ = σ' := by
  apply Subtype.ext
  refine ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
    (yoneda.obj (K.obj z))) R hR).isSeparatedFor.ext fun V g hg => ?_
  obtain ⟨q, e, rfl, he⟩ := H V g hg
  exact (sectionPresheaf_map_comp K b h e σ).symm.trans
    ((congrArg (fun t => t.1 ≫ K.map e) he).trans (sectionPresheaf_map_comp K b h e σ'))

/-- Closed families in a family of schemes: a point lies in the closed part if its image in another
member of the family does. -/
theorem mem_range_iff_of_isPullback {X Y S X' Y' S' : Scheme.{u}} {f : X ⟶ X'} {p : X ⟶ S}
    {p' : X' ⟶ S'} {g : S ⟶ S'} (h : IsPullback f p p' g) {k : Y ⟶ Y'} {q : Y ⟶ S} {q' : Y' ⟶ S'}
    (hY : IsPullback k q q' g) {j : Y ⟶ X} {j' : Y' ⟶ X'} (hj : j ≫ p = q) (hj' : j' ≫ p' = q')
    (e : j ≫ f = k ≫ j') (x : X) : x ∈ Set.range j ↔ f x ∈ Set.range j' := by
  subst hj hj'
  have : IsPullback j k f j' := (IsPullback.of_bot hY e.symm h).flip
  rw [AlgebraicGeometry.Scheme.Pullback.range_fst_of_isPullback this]
  rfl

end HodgeAtoms.Stack
