module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.lifted_topology_functors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.lifted_topology_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.source
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w

/-- Fibre products of algebraic spaces. -/
theorem exists_isPullback_algSpace {X Y Z : AlgSpace.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (Q : AlgSpace.{u}) (p : Q ⟶ X) (q : Q ⟶ Y), IsPullback p q f g ∧
      IsPullback p.hom q.hom f.hom g.hom := by
  let Q : AlgSpace.{u} :=
    ⟨pullback f.hom g.hom, isAlgebraicSpace_pullback f.hom g.hom X.property Y.property Z.property⟩
  let p : Q ⟶ X := ⟨pullback.fst f.hom g.hom⟩
  let q : Q ⟶ Y := ⟨pullback.snd f.hom g.hom⟩
  have h : IsPullback p.hom q.hom f.hom g.hom := IsPullback.of_hasPullback f.hom g.hom
  exact ⟨Q, p, q, IsPullback.of_map (ObjectProperty.ι IsAlgebraicSpace)
    (InducedCategory.hom_ext h.w) h, h⟩

/-- Covering families of algebraic spaces: étale and jointly surjective on points. -/
def etaleSpaceCoverings : Precoverage AlgSpace.{u} where
  coverings V := {R | (∀ ⦃U : AlgSpace.{u}⦄ (t : U ⟶ V), R t → IsEtaleSpaceHom t) ∧
    ∀ x : Points V.obj, ∃ (U : AlgSpace.{u}) (t : U ⟶ V), R t ∧
      ∃ y : Points U.obj, Points.map t.hom y = x}

theorem mem_etaleSpaceCoverings_iff {V : AlgSpace.{u}} (R : Presieve V) :
    R ∈ etaleSpaceCoverings V ↔ (∀ ⦃U : AlgSpace.{u}⦄ (t : U ⟶ V), R t → IsEtaleSpaceHom t) ∧
      ∀ x : Points V.obj, ∃ (U : AlgSpace.{u}) (t : U ⟶ V), R t ∧
        ∃ y : Points U.obj, Points.map t.hom y = x := by
  unfold etaleSpaceCoverings
  rfl

/-- An arrow of the total site with invertible index map is a cartesian lift of its source map. -/
theorem isCartesianLiftOf_source {C : Type v} [Category.{w} C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}
    {P : MorphismProperty AlgSpace.{u}} {a' a : SimplicialSpaceEtaleSite X P} (φ : a' ⟶ a)
    (h : IsIso φ.hom.right) {V : AlgSpace.{u}}
    (t : V ⟶ (SimplicialSpaceEtaleSite.source (P := P)).obj a)
    (e : (SimplicialSpaceEtaleSite.source (P := P)).obj a' ≅ V)
    (he : e.hom ≫ t = (SimplicialSpaceEtaleSite.source (P := P)).map φ) :
    IsCartesianLiftOf (SimplicialSpaceEtaleSite.source (P := P)) φ t := by
  refine (isCartesianLiftOf_iff _ _ _).2 ⟨?_, e, he⟩
  refine { universal_property' := ?_ }
  intro b g φ' hφ'
  have hw : g ≫ φ.hom.left = φ'.hom.left :=
    CategoryTheory.IsHomLift.eq_of_isHomLift (SimplicialSpaceEtaleSite.source (P := P))
      (g ≫ (SimplicialSpaceEtaleSite.source (P := P)).map φ) φ'
  have aux : ∀ {A₁ A₂ A₃ A₄ A₅ : AlgSpace.{u}} (g : A₁ ⟶ A₂) (l : A₂ ⟶ A₃) (l' : A₁ ⟶ A₃)
      (_ : g ≫ l = l') (m : A₃ ⟶ A₄) (n : A₄ ⟶ A₅), g ≫ (l ≫ m) ≫ n = (l' ≫ m) ≫ n := by
    rintro _ _ _ _ _ g l _ rfl m n
    simp only [Category.assoc]
  let k : b.obj ⟶ a'.obj :=
    { left := g
      right := φ'.hom.right ≫ inv φ.hom.right
      w := by
        have h1 := φ'.hom.w
        have h2 := φ.hom.w
        have h3 : (φ.hom.left ≫ a.obj.hom) ≫ X.map (inv φ.hom.right) = a'.obj.hom := by
          refine (congrArg (· ≫ X.map (inv φ.hom.right)) h2).trans ?_
          rw [Category.assoc, ← X.map_comp, IsIso.hom_inv_id, X.map_id, Category.comp_id]
        change g ≫ a'.obj.hom = b.obj.hom ≫ X.map (φ'.hom.right ≫ inv φ.hom.right)
        rw [X.map_comp, ← Category.assoc, ← h3]
        refine Eq.trans ?_ (congrArg (· ≫ X.map (inv φ.hom.right)) h1)
        exact aux g φ.hom.left φ'.hom.left hw a.obj.hom _ }
  refine ⟨ObjectProperty.homMk k, ⟨?_, ?_⟩, ?_⟩
  · exact inferInstanceAs ((SimplicialSpaceEtaleSite.source (P := P)).IsHomLift
      ((SimplicialSpaceEtaleSite.source (P := P)).map (ObjectProperty.homMk k : b ⟶ a'))
      (ObjectProperty.homMk k : b ⟶ a'))
  · apply InducedCategory.hom_ext
    apply CommaMorphism.ext
    · exact hw
    · change (φ'.hom.right ≫ inv φ.hom.right) ≫ φ.hom.right = _
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · rintro k' ⟨hk₁, hk₂⟩
    apply InducedCategory.hom_ext
    apply CommaMorphism.ext
    · exact (CategoryTheory.IsHomLift.eq_of_isHomLift (SimplicialSpaceEtaleSite.source (P := P)) g k').symm
    · change k'.hom.right = φ'.hom.right ≫ inv φ.hom.right
      rw [← hk₂]
      change _ = (k'.hom.right ≫ φ.hom.right) ≫ inv φ.hom.right
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Étale maps lift to the total site when its class of charts absorbs them. -/
theorem exists_isCartesianLiftOf_source {C : Type v} [Category.{w} C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}
    {P : MorphismProperty AlgSpace.{u}}
    (hP : ∀ ⦃V U W : AlgSpace.{u}⦄ (t : V ⟶ U) (q : U ⟶ W), IsEtaleSpaceHom t → P q → P (t ≫ q))
    (a : SimplicialSpaceEtaleSite X P) {V : AlgSpace.{u}}
    (t : V ⟶ (SimplicialSpaceEtaleSite.source (P := P)).obj a) (ht : IsEtaleSpaceHom t) :
    ∃ (a' : SimplicialSpaceEtaleSite X P) (φ : a' ⟶ a), IsIso φ.hom.right ∧
      IsCartesianLiftOf (SimplicialSpaceEtaleSite.source (P := P)) φ t := by
  let a' : SimplicialSpaceEtaleSite X P := ⟨⟨V, a.obj.right, t ≫ a.obj.hom⟩, hP _ _ ht a.property⟩
  let f : a'.obj ⟶ a.obj :=
    { left := t
      right := 𝟙 _
      w := by
        change t ≫ a.obj.hom = (t ≫ a.obj.hom) ≫ X.map (𝟙 _)
        rw [X.map_id, Category.comp_id] }
  have hf : IsIso (ObjectProperty.homMk f : a' ⟶ a).hom.right :=
    inferInstanceAs (IsIso (𝟙 a.obj.right))
  exact ⟨a', ObjectProperty.homMk f, hf,
    isCartesianLiftOf_source _ hf t (Iso.refl _) (Category.id_comp _)⟩

/-- The étale topology of the total site is lifted from the covering families of algebraic
spaces. -/
theorem isLiftedTopology_source {C : Type v} [Category.{w} C] (X : Cᵒᵖ ⥤ AlgSpace.{u})
    (P : MorphismProperty AlgSpace.{u})
    (hP : ∀ ⦃V U W : AlgSpace.{u}⦄ (t : V ⟶ U) (q : U ⟶ W), IsEtaleSpaceHom t → P q → P (t ≫ q)) :
    IsLiftedTopology (SimplicialSpaceEtaleSite.source (P := P)) etaleSpaceCoverings.{u}
      (SimplicialSpaceEtaleSite.topology X P) := by
  rw [SimplicialSpaceEtaleSite.topology_eq X P]
  refine isLiftedTopology_toGrothendieck _ _ _ @IsEtaleSpaceHom ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro V R hR V' t ht
    exact ((mem_etaleSpaceCoverings_iff R).1 hR).1 t ht
  · intro V
    refine ⟨fun U t => IsIso t, (mem_etaleSpaceCoverings_iff _).2 ⟨fun U t ht => ?_, fun x => ?_⟩,
      fun U t ht => ht⟩
    · have : IsIso t := ht
      exact iso_isEtaleSpaceHom (asIso t)
    · exact ⟨V, 𝟙 V, inferInstanceAs (IsIso (𝟙 V)), x, pointsMap_id _ x⟩
  · intro V V' g R hR
    obtain ⟨h₁, h₂⟩ := (mem_etaleSpaceCoverings_iff R).1 hR
    refine ⟨fun W t' => IsEtaleSpaceHom t' ∧ ∃ (U : AlgSpace.{u}) (t : U ⟶ V) (g' : W ⟶ U),
      R t ∧ g' ≫ t = t' ≫ g, (mem_etaleSpaceCoverings_iff _).2 ⟨fun U t ht => ht.1, fun x => ?_⟩,
      fun W t' ht' => ht'.2⟩
    obtain ⟨U, t, ht, y, hy⟩ := h₂ (Points.map g.hom x)
    obtain ⟨Q, p, q, hQ, hQ'⟩ := exists_isPullback_algSpace g t
    obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback hQ' x y hy.symm
    exact ⟨Q, p, ⟨isEtaleSpaceHom_of_isPullback_fst p q g t hQ' (h₁ t ht), U, t, q, ht, hQ.w.symm⟩,
      z, hz⟩
  · intro V R hR G hG
    obtain ⟨h₁, h₂⟩ := (mem_etaleSpaceCoverings_iff R).1 hR
    refine ⟨fun W r => IsEtaleSpaceHom r ∧ G r, (mem_etaleSpaceCoverings_iff _).2
      ⟨fun U t ht => ht.1, fun x => ?_⟩, fun W r hr => hr.2⟩
    obtain ⟨U, t, ht, y, hy⟩ := h₂ x
    obtain ⟨R', hR', h'⟩ := hG t ht
    obtain ⟨h₁', h₂'⟩ := (mem_etaleSpaceCoverings_iff R').1 hR'
    obtain ⟨W, r, hr, z, hz⟩ := h₂' y
    refine ⟨W, r ≫ t, ⟨isEtaleSpaceHom_comp r t (h₁' r hr) (h₁ t ht), h' r hr⟩, z, ?_⟩
    exact (pointsMap_comp r.hom t.hom z).trans ((congrArg (Points.map t.hom) hz).trans hy)
  · intro a V t ht
    obtain ⟨a', φ, -, hφ⟩ := exists_isCartesianLiftOf_source hP a t ht
    exact ⟨a', φ, hφ⟩
  · intro a R hR
    obtain ⟨h₁, h₂⟩ := (SimplicialSpaceEtaleSite.precoverage_mem_iff X P a R).1 hR
    refine ⟨fun V t => ∃ (a' : SimplicialSpaceEtaleSite X P) (φ : a' ⟶ a), R φ ∧
      IsCartesianLiftOf (SimplicialSpaceEtaleSite.source (P := P)) φ t,
      (mem_etaleSpaceCoverings_iff _).2 ⟨?_, fun x => ?_⟩, fun V t ht => ht⟩
    · rintro V t ⟨a', φ, hφ, hφ'⟩
      obtain ⟨-, e, he⟩ := (isCartesianLiftOf_iff _ _ _).1 hφ'
      have h3 : t = e.inv ≫ (SimplicialSpaceEtaleSite.source (P := P)).map φ := by
        rw [← he, e.inv_hom_id_assoc]
      rw [h3]
      exact isEtaleSpaceHom_comp _ _ (iso_isEtaleSpaceHom e.symm) (h₁ φ hφ).2
    · obtain ⟨a', φ, hφ, y, hy⟩ := h₂ x
      exact ⟨_, (SimplicialSpaceEtaleSite.source (P := P)).map φ, ⟨a', φ, hφ,
        isCartesianLiftOf_source φ (h₁ φ hφ).1 _ (Iso.refl _) (Category.id_comp _)⟩, y, hy⟩
  · intro a S R hR h
    obtain ⟨h₁, h₂⟩ := (mem_etaleSpaceCoverings_iff R).1 hR
    refine ⟨fun a' φ => S φ ∧ IsIso φ.hom.right ∧
      IsEtaleSpaceHom ((SimplicialSpaceEtaleSite.source (P := P)).map φ),
      (SimplicialSpaceEtaleSite.precoverage_mem_iff X P a _).2 ⟨fun W f hf => hf.2, fun x => ?_⟩,
      fun a' φ hφ => hφ.1⟩
    obtain ⟨U, t, ht, y, hy⟩ := h₂ x
    obtain ⟨b, ψ, hSψ, hψ⟩ := h t ht
    obtain ⟨a', φ, hφ, hφ'⟩ := exists_isCartesianLiftOf_source hP a t (h₁ t ht)
    obtain ⟨-, e, he⟩ := (isCartesianLiftOf_iff _ _ _).1 hφ'
    refine ⟨a', φ, ⟨sieve_of_isCartesianLiftOf S hSψ hψ φ e.hom he, hφ, ?_⟩,
      Points.map e.inv.hom y, ?_⟩
    · rw [← he]
      exact isEtaleSpaceHom_comp _ _ (iso_isEtaleSpaceHom e) (h₁ t ht)
    · have h3 : e.inv ≫ (SimplicialSpaceEtaleSite.source (P := P)).map φ = t := by
        rw [← he, e.inv_hom_id_assoc]
      refine (pointsMap_comp e.inv.hom _ y).symm.trans ?_
      refine Eq.trans ?_ hy
      exact congrArg (fun m : U ⟶ _ => Points.map m.hom y) h3

end HodgeAtoms.Stack
