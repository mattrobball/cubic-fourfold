module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Precoverage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1

/-!
# Fibre products of coverings on the total site of a diagram of algebraic spaces

A covering arrow of the total site has an isomorphism as its indexing map and an étale map of
algebraic spaces. Its fibre product with any arrow is the fibre product of the algebraic spaces,
over the index of the second arrow. It does not depend on the property which defines the charts,
as long as that property is stable under precomposition with étale maps.
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w

/-- In a comma category, a commutative square whose left components form a fibre product and whose
right components are isomorphisms in one direction is a fibre product. -/
theorem isPullback_of_comma_left {A B T : Type*} [Category A] [Category B] [Category T]
    {L : A ⥤ T} {R : B ⥤ T} {Z W S U : Comma L R} {p : Z ⟶ W} {q : Z ⟶ S} {f : W ⟶ U}
    {g : S ⟶ U} (w : p ≫ f = q ≫ g) (hq : IsIso q.right) (hf : IsIso f.right)
    (h : IsPullback p.left q.left f.left g.left) : IsPullback p q f g := by
  have hl (s : PullbackCone f g) : s.fst.left ≫ f.left = s.snd.left ≫ g.left :=
    congrArg CommaMorphism.left s.condition
  have hr (s : PullbackCone f g) : s.fst.right ≫ f.right = s.snd.right ≫ g.right :=
    congrArg CommaMorphism.right s.condition
  have wr : p.right ≫ f.right = q.right ≫ g.right := congrArg CommaMorphism.right w
  have hw (s : PullbackCone f g) :
      L.map (h.lift s.fst.left s.snd.left (hl s)) ≫ Z.hom =
        s.pt.hom ≫ R.map (s.snd.right ≫ inv q.right) := by
    have h1 : L.map (h.lift s.fst.left s.snd.left (hl s)) ≫ L.map q.left = L.map s.snd.left := by
      rw [← L.map_comp, h.lift_snd]
    rw [← cancel_mono (R.map q.right), Category.assoc, Category.assoc, ← R.map_comp,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← q.w, reassoc_of% h1]
    exact s.snd.w
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => { left := h.lift s.fst.left s.snd.left (hl s)
                right := s.snd.right ≫ inv q.right
                w := hw s }) (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · refine CommaMorphism.ext (h.lift_fst _ _ _) ?_
    rw [← cancel_mono f.right]
    change ((s.snd.right ≫ inv q.right) ≫ p.right) ≫ f.right = s.fst.right ≫ f.right
    rw [Category.assoc, Category.assoc, wr, IsIso.inv_hom_id_assoc, hr]
  · refine CommaMorphism.ext (h.lift_snd _ _ _) ?_
    change (s.snd.right ≫ inv q.right) ≫ q.right = s.snd.right
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · have e₁ : m.left ≫ p.left = s.fst.left := congrArg CommaMorphism.left h₁
    have e₂ : m.left ≫ q.left = s.snd.left := congrArg CommaMorphism.left h₂
    have e₃ : m.right ≫ q.right = s.snd.right := congrArg CommaMorphism.right h₂
    refine CommaMorphism.ext (h.hom_ext ?_ ?_) ?_
    · exact e₁.trans (h.lift_fst _ _ _).symm
    · exact e₂.trans (h.lift_snd _ _ _).symm
    · exact (IsIso.eq_comp_inv _).2 e₃

namespace SimplicialSpaceEtaleSite

variable {C : Type v} [Category.{w} C] {X : Cᵒᵖ ⥤ AlgSpace.{u}} {P : MorphismProperty AlgSpace.{u}}

/-- A commutative square on the total site is a fibre product when its square of algebraic spaces
is one and the indexing maps of two opposite sides are isomorphisms. -/
theorem isPullback_of_left {Z W S U : SimplicialSpaceEtaleSite X P} {p : Z ⟶ W} {q : Z ⟶ S}
    {f : W ⟶ U} {g : S ⟶ U} (w : p ≫ f = q ≫ g) (hq : IsIso q.hom.right)
    (hf : IsIso f.hom.right)
    (h : IsPullback p.hom.left.hom q.hom.left.hom f.hom.left.hom g.hom.left.hom) :
    IsPullback p q f g := by
  have wC : p.hom ≫ f.hom = q.hom ≫ g.hom := congrArg (fun k => k.hom) w
  have hA : IsPullback p.hom.left q.hom.left f.hom.left g.hom.left :=
    IsPullback.of_map (ObjectProperty.ι _) (congrArg CommaMorphism.left wC) h
  exact IsPullback.of_map (ObjectProperty.ι _) w (isPullback_of_comma_left wC hq hf hA)

/-- An arrow with invertible indexing map and étale map of algebraic spaces has a fibre product
with every arrow, computed on the algebraic spaces. -/
theorem exists_isPullback_left
    (hP : ∀ {A B D : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ D), IsEtaleSpaceHom a → P b → P (a ≫ b))
    {W S U : SimplicialSpaceEtaleSite X P} (f : W ⟶ U) (g : S ⟶ U) (hf : IsIso f.hom.right)
    (hfe : IsEtaleSpaceHom f.hom.left) :
    ∃ (Z : SimplicialSpaceEtaleSite X P) (p : Z ⟶ W) (q : Z ⟶ S), p ≫ f = q ≫ g ∧
      IsIso q.hom.right ∧
        IsPullback p.hom.left.hom q.hom.left.hom f.hom.left.hom g.hom.left.hom := by
  let E : AlgSpace.{u} := ⟨pullback f.hom.left.hom g.hom.left.hom,
    isAlgebraicSpace_pullback _ _ W.obj.left.property S.obj.left.property U.obj.left.property⟩
  let a : E ⟶ W.obj.left := ObjectProperty.homMk (pullback.fst f.hom.left.hom g.hom.left.hom)
  let b : E ⟶ S.obj.left := ObjectProperty.homMk (pullback.snd f.hom.left.hom g.hom.left.hom)
  have h : IsPullback a.hom b.hom f.hom.left.hom g.hom.left.hom := IsPullback.of_hasPullback _ _
  have hab : a ≫ f.hom.left = b ≫ g.hom.left := ObjectProperty.hom_ext _ h.w
  have hb : IsEtaleSpaceHom b := isEtaleSpaceHom_of_isPullback_fst b a _ _ h.flip hfe
  have wf : f.hom.left ≫ U.obj.hom = W.obj.hom ≫ X.map f.hom.right := f.hom.w
  have wg : g.hom.left ≫ U.obj.hom = S.obj.hom ≫ X.map g.hom.right := g.hom.w
  let Z : SimplicialSpaceEtaleSite X P := ⟨⟨E, S.obj.right, b ≫ S.obj.hom⟩, hP b _ hb S.property⟩
  let p : Z ⟶ W := ObjectProperty.homMk
    { left := a
      right := g.hom.right ≫ inv f.hom.right
      w := by
        change a ≫ W.obj.hom = (b ≫ S.obj.hom) ≫ X.map (g.hom.right ≫ inv f.hom.right)
        rw [← cancel_mono (X.map f.hom.right), Category.assoc, ← wf, reassoc_of% hab, wg,
          Category.assoc, Category.assoc, ← X.map_comp, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id] }
  let q : Z ⟶ S := ObjectProperty.homMk
    { left := b
      right := 𝟙 _
      w := by
        change b ≫ S.obj.hom = (b ≫ S.obj.hom) ≫ X.map (𝟙 _)
        rw [X.map_id, Category.comp_id] }
  refine ⟨Z, p, q, ?_, inferInstanceAs (IsIso (𝟙 S.obj.right)), h⟩
  refine ObjectProperty.hom_ext _ (CommaMorphism.ext hab ?_)
  change (g.hom.right ≫ inv f.hom.right) ≫ f.hom.right = 𝟙 _ ≫ g.hom.right
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- Every fibre product of an arrow with invertible indexing map and étale map of algebraic spaces
is computed on the algebraic spaces, and its second projection has an invertible indexing map. -/
theorem isPullback_left
    (hP : ∀ {A B D : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ D), IsEtaleSpaceHom a → P b → P (a ≫ b))
    {Z W S U : SimplicialSpaceEtaleSite X P} {p : Z ⟶ W} {q : Z ⟶ S} {f : W ⟶ U} {g : S ⟶ U}
    (h : IsPullback p q f g) (hf : IsIso f.hom.right) (hfe : IsEtaleSpaceHom f.hom.left) :
    IsIso q.hom.right ∧
      IsPullback p.hom.left.hom q.hom.left.hom f.hom.left.hom g.hom.left.hom := by
  obtain ⟨Z', p', q', w', hq', h'⟩ := exists_isPullback_left hP f g hf hfe
  let e : Z ≅ Z' := h.isoIsPullback _ _ (isPullback_of_left w' hq' hf h')
  have ep : e.hom ≫ p' = p := h.isoIsPullback_hom_fst _ _ _
  have eq : e.hom ≫ q' = q := h.isoIsPullback_hom_snd _ _ _
  let Fr : SimplicialSpaceEtaleSite X P ⥤ Cᵒᵖ := ObjectProperty.ι _ ⋙ Comma.snd _ _
  let Fl : SimplicialSpaceEtaleSite X P ⥤ SchemePresheaf.{u} :=
    ObjectProperty.ι _ ⋙ Comma.fst _ _ ⋙ ObjectProperty.ι _
  constructor
  · have h₁ : IsIso (Fr.map q') := hq'
    have h₂ : Fr.map e.hom ≫ Fr.map q' = Fr.map q := by rw [← Fr.map_comp, eq]
    have h₃ : IsIso (Fr.map q) := by rw [← h₂]; infer_instance
    exact h₃
  · have h₁ : IsPullback (Fl.map p') (Fl.map q') (Fl.map f) (Fl.map g) := h'
    have h₂ : IsPullback (Fl.map p) (Fl.map q) (Fl.map f) (Fl.map g) :=
      h₁.of_iso (Fl.mapIso e.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rw [← ep, Fl.map_comp]; simp) (by rw [← eq, Fl.map_comp]; simp) (by simp) (by simp)
    exact h₂

/-- The coverings of the total site are stable under base change. -/
theorem precoverage_isStableUnderBaseChange
    (hP : ∀ {A B D : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ D), IsEtaleSpaceHom a → P b → P (a ≫ b)) :
    (precoverage X P).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι S W} f hR {Y} g {Z} p₁ p₂ h := by
    replace hR := (precoverage_mem_iff X P _ _).1 hR
    have hf (i : ι) := hR.1 (f i) ⟨i⟩
    have hd (i : ι) := isPullback_left hP (h i).flip (hf i).1 (hf i).2
    refine (precoverage_mem_iff X P _ _).2 ⟨?_, fun x => ?_⟩
    · rintro _ _ ⟨i⟩
      exact ⟨(hd i).1, isEtaleSpaceHom_of_isPullback_fst _ _ _ _ (hd i).2.flip (hf i).2⟩
    · obtain ⟨_, _, ⟨i⟩, y, hy⟩ := hR.2 (Points.map (source.map g).hom x)
      obtain ⟨Q, a, ha⟩ := (Z i).obj.left.property.exists_etaleAtlas
      obtain ⟨z, hz⟩ := exists_points_lift_of_isPullback (hd i).2.flip ha x y hy.symm
      refine ⟨_, _, ⟨i⟩, Points.map a z, ?_⟩
      refine Eq.trans ?_ hz
      induction z using Points.ind with
      | _ z =>
        change Points.map (p₁ i).hom.left.hom (Points.map a (Points.mk z)) = _
        simp only [Points.map_mk]
        rfl

/-- Coverings of the total site have fibre products with every arrow. -/
theorem precoverage_hasPullbacks
    (hP : ∀ {A B D : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ D), IsEtaleSpaceHom a → P b → P (a ≫ b)) :
    (precoverage X P).HasPullbacks where
  hasPullbacks_of_mem {S U R} g hR := by
    replace hR := (precoverage_mem_iff X P _ _).1 hR
    refine ⟨fun {W f} hf => ?_⟩
    obtain ⟨Z, p, q, hw, hq, h⟩ := exists_isPullback_left hP f g (hR.1 f hf).1 (hR.1 f hf).2
    first
      | exact (isPullback_of_left hw hq (hR.1 f hf).1 h).hasPullback
      | exact (isPullback_of_left hw hq (hR.1 f hf).1 h).flip.hasPullback

end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
