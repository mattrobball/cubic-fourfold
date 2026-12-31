module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strict_lift_of_evaluation
public import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-! # Sections of a stack as trivialized points of a strict diagram

A strict diagram with an evaluation functor along `β : D₀ ⥤ C`, whose evaluated points are the
points of a category `𝓕` over `D₀`, contains `𝓕` as the points over the image of `β`. -/

public section

open CategoryTheory Opposite

universe w w' v v' v₁ v₂ v₃ u u' u₁ u₂ u₃

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {K : Cᵒᵖ ⥤ Cat.{w, w'}} {D₀ : Type u'} [Category.{v'} D₀]
  {β : D₀ ⥤ C} {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B] {p : E ⥤ B}
  {𝓕 : Type u₃} [Category.{v₃} 𝓕]

/-- The points of `𝓕` over `D₀` are, through a functor `T`, the possible values of an evaluation
of the diagram `K` along `β`. -/
structure SectionEvaluation (V : StrictEvaluation K β p) (L : D₀ᵒᵖ ⥤ B) (M : 𝓕 ⥤ D₀)
    (T : 𝓕ᵒᵖ ⥤ E) : Prop where
  ev_lift : ∀ (d : D₀) {x y : K.obj (op (β.obj d))} (ξ : x ⟶ y),
    p.IsHomLift (𝟙 (L.obj (op d))) ((V.ev d).map ξ)
  θ_lift : ∀ {a b : D₀} (g : a ⟶ b) (x : K.obj (op (β.obj b))),
    p.IsHomLift (L.map g.op) (V.θ g x)
  T_lift : ∀ {z z' : 𝓕} (h : z ⟶ z'), p.IsHomLift (L.map (M.map h).op) (T.map h.op)
  full : ∀ {z z' : 𝓕} (g : M.obj z ⟶ M.obj z') (k : T.obj (op z') ⟶ T.obj (op z)),
    p.IsHomLift (L.map g.op) k → ∃! h : z ⟶ z', M.map h = g ∧ T.map h.op = k
  ess : ∀ (d : D₀) (e : E), p.obj e = L.obj (op d) → ∃ (z : 𝓕) (_ : M.obj z = d)
    (i : e ≅ T.obj (op z)), p.IsHomLift (𝟙 (L.obj (op d))) i.hom
  pt : ∀ z : 𝓕, ∃ (x : K.obj (op (β.obj (M.obj z)))) (i : (V.ev (M.obj z)).obj x ≅ T.obj (op z)),
    p.IsHomLift (𝟙 (L.obj (op (M.obj z)))) i.hom

namespace StrictEvaluation

private theorem map_eq_of_isHomLift {a b a' b' : E} {c d : B} (f : a ⟶ b) (f' : a' ⟶ b')
    (t : c ⟶ d) [hf : p.IsHomLift t f] [hf' : p.IsHomLift t f'] (h : p.obj a = p.obj a')
    (k : p.obj b = p.obj b') : p.map f ≫ eqToHom k = eqToHom h ≫ p.map f' := by
  rw [IsHomLift.fac' p t f, IsHomLift.fac' p t f']
  simp

variable (V : StrictEvaluation K β p)

private theorem fill_of_lift (d : D₀) {x y : K.obj (op (β.obj d))} {e : E} {c c' : B} (t : c ⟶ c')
    (a : e ⟶ (V.ev d).obj x) (b : e ⟶ (V.ev d).obj y) [p.IsHomLift t a] [p.IsHomLift t b] :
    ∃! ξ : x ⟶ y, a ≫ (V.ev d).map ξ = b :=
  V.fill d a b ((map_eq_of_isHomLift a b t rfl _).trans (Category.id_comp _))

include V in
private theorem id_obj_of_eq {a : D₀} (g : a ⟶ a) (hg : g = 𝟙 a) (x : K.obj (op (β.obj a))) :
    (K.map (β.map g).op).toFunctor.obj x = x := by
  subst hg; exact V.id_obj a x

private theorem θ_id_of_eq {a : D₀} (g : a ⟶ a) (hg : g = 𝟙 a) (x : K.obj (op (β.obj a))) :
    V.θ g x = eqToHom (congrArg (V.ev a).obj (V.id_obj_of_eq g hg x).symm) := by
  subst hg; exact V.θ_id a x

include V in
private theorem comp_obj_of_eq {a b c : D₀} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c) (h : k = f ≫ g)
    (x : K.obj (op (β.obj c))) : (K.map (β.map f).op).toFunctor.obj
      ((K.map (β.map g).op).toFunctor.obj x) = (K.map (β.map k).op).toFunctor.obj x := by
  subst h; exact V.comp_obj f g x

private theorem θ_comp_of_eq {a b c : D₀} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c) (h : k = f ≫ g)
    (x : K.obj (op (β.obj c))) : V.θ k x = V.θ g x ≫ V.θ f _ ≫
      eqToHom (congrArg (V.ev a).obj (V.comp_obj_of_eq f g k h x)) := by
  subst h; exact V.θ_comp f g x

/-- An evaluation restricts along a functor to the index category. -/
private def restrict (M : 𝓕 ⥤ D₀) : StrictEvaluation K (M ⋙ β) p where
  ev z := V.ev (M.obj z)
  base z := V.base (M.obj z)
  base_eq z := V.base_eq (M.obj z)
  fill z _ _ _ a b h := V.fill (M.obj z) a b h
  θ h x := V.θ (M.map h) x
  θ_nat h _ _ ξ := V.θ_nat (M.map h) ξ
  id_obj z := V.id_obj_of_eq _ (M.map_id z)
  θ_id z := V.θ_id_of_eq _ (M.map_id z)
  comp_obj f g := V.comp_obj_of_eq _ _ _ (M.map_comp f g)
  θ_comp f g := V.θ_comp_of_eq _ _ _ (M.map_comp f g)

variable {V} {L : D₀ᵒᵖ ⥤ B} {M : 𝓕 ⥤ D₀} {T : 𝓕ᵒᵖ ⥤ E}

/-- Lifting data whose arrows correspond to the arrows of `T`. -/
private theorem exists_data (H : SectionEvaluation V L M T) :
    ∃ (N : StrictLiftData K (M ⋙ β))
      (ι : ∀ z, (V.ev (M.obj z)).obj (N.pt z) ≅ T.obj (op z)),
      (∀ z, p.IsHomLift (𝟙 (L.obj (op (M.obj z)))) (ι z).hom) ∧
      ∀ {z z' : 𝓕} (h : z ⟶ z'), ((ι z').hom ≫ T.map h.op ≫ (ι z).inv) ≫
        (V.ev (M.obj z)).map (N.hom h) = V.θ (M.map h) (N.pt z') := by
  choose x ι hι using H.pt
  have hs : ∀ {a b : 𝓕} (f : a ⟶ b),
      p.map ((ι b).hom ≫ T.map f.op ≫ (ι a).inv) ≫ eqToHom
        (((V.restrict M).base_eq a (x a)).trans ((V.restrict M).base_eq a
          ((K.map ((M ⋙ β).map f).op).toFunctor.obj (x b))).symm) =
        p.map ((V.restrict M).θ f (x b)) := by
    intro a b f
    have := hι a
    have := hι b
    have := H.T_lift f
    have : p.IsHomLift (L.map (M.map f).op) ((V.restrict M).θ f (x b)) := H.θ_lift (M.map f) (x b)
    have h₁ : p.IsHomLift (𝟙 (L.obj (op (M.obj b))) ≫ L.map (M.map f).op ≫ 𝟙 _)
      ((ι b).hom ≫ T.map f.op ≫ (ι a).inv) := inferInstance
    rw [Category.id_comp, Category.comp_id] at h₁
    exact (map_eq_of_isHomLift ((ι b).hom ≫ T.map f.op ≫ (ι a).inv)
      ((V.restrict M).θ f (x b)) (L.map (M.map f).op) rfl _).trans (Category.id_comp _)
  obtain ⟨N, hN, hN'⟩ := (V.restrict M).exists_strictLiftData T x ι hs
  subst hN
  refine ⟨N, ι, hι, fun {z z'} h => ?_⟩
  have := hN' h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

private theorem hom_eq_iff (H : SectionEvaluation V L M T) (N : StrictLiftData K (M ⋙ β))
    (ι : ∀ z, (V.ev (M.obj z)).obj (N.pt z) ≅ T.obj (op z))
    (hι : ∀ z, p.IsHomLift (𝟙 (L.obj (op (M.obj z)))) (ι z).hom)
    (hN : ∀ {z z' : 𝓕} (h : z ⟶ z'), ((ι z').hom ≫ T.map h.op ≫ (ι z).inv) ≫
        (V.ev (M.obj z)).map (N.hom h) = V.θ (M.map h) (N.pt z')) {z z' : 𝓕} (h : z ⟶ z')
    (ξ : N.pt z ≅ (K.map (β.map (M.map h)).op).toFunctor.obj (N.pt z')) :
    N.hom h = ξ.hom ↔ T.map h.op = (ι z').inv ≫ V.θ (M.map h) (N.pt z') ≫
      (V.ev (M.obj z)).map ξ.inv ≫ (ι z).hom := by
  constructor
  · intro e
    rw [← hN h, e]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← (V.ev (M.obj z)).map_comp_assoc, ξ.hom_inv_id, (V.ev (M.obj z)).map_id,
      Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  · intro e
    have := H.θ_lift (M.map h) (N.pt z')
    have := hι z
    have := hι z'
    have := H.T_lift h
    have h₁ : p.IsHomLift (𝟙 (L.obj (op (M.obj z'))) ≫ L.map (M.map h).op ≫ 𝟙 _)
      ((ι z').hom ≫ T.map h.op ≫ (ι z).inv) := inferInstance
    rw [Category.id_comp, Category.comp_id] at h₁
    refine (V.fill_of_lift (M.obj z) (L.map (M.map h).op) ((ι z').hom ≫ T.map h.op ≫ (ι z).inv)
      (V.θ (M.map h) (N.pt z'))).unique (hN h) ?_
    rw [e]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← (V.ev (M.obj z)).map_comp, ξ.inv_hom_id, (V.ev (M.obj z)).map_id]
    exact Category.comp_id _

/-- The Cartesian property holds for any lifting data with compatible
evaluation identifications, in particular for a previously chosen lift. -/
theorem strictLiftData_cartesian_of (H : SectionEvaluation V L M T)
    (hK : ∀ c, IsGroupoid (K.obj c))
    (N : StrictLiftData K (M ⋙ β))
    (ι : ∀ z, (V.ev (M.obj z)).obj (N.pt z) ≅ T.obj (op z))
    (hι : ∀ z, p.IsHomLift (𝟙 (L.obj (op (M.obj z)))) (ι z).hom)
    (hN : ∀ {z z' : 𝓕} (h : z ⟶ z'), ((ι z').hom ≫ T.map h.op ≫ (ι z).inv) ≫
      (V.ev (M.obj z)).map (N.hom h) = V.θ (M.map h) (N.pt z')) :
      (∀ {z z' : 𝓕} (n : N.functor.obj z ⟶ N.functor.obj z') (g : M.obj z ⟶ M.obj z'),
        n.base ≫ eqToHom (Functor.congr_obj N.functor_forget z') =
          eqToHom (Functor.congr_obj N.functor_forget z) ≫ β.map g →
            ∃! h : z ⟶ z', M.map h = g ∧ N.functor.map h = n) ∧
      ∀ (y : (strictPseudofunctor K).CoGrothendieck) (d : D₀) (ζ : y.base ≅ β.obj d),
        ∃ (z : 𝓕) (hz : M.obj z = d) (k : y ≅ N.functor.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj N.functor_forget z) ≫
            β.map (eqToHom hz) = ζ.hom := by
  constructor
  · intro z z' n g hn
    obtain ⟨m, ξ, hm, hmap⟩ := N.exists_map_eq_iff n
    obtain rfl : m = β.map g := (cancel_epi _).1 (hm.symm.trans hn)
    have := (hK (op (β.obj (M.obj z)))).all_isIso ξ
    have := H.θ_lift g (N.pt z')
    have := H.ev_lift (M.obj z) (inv ξ)
    have := hι z
    have := hι z'
    have h₁ : p.IsHomLift (𝟙 (L.obj (op (M.obj z'))) ≫ L.map g.op ≫ 𝟙 _ ≫ 𝟙 _)
      ((ι z').inv ≫ V.θ g (N.pt z') ≫ (V.ev (M.obj z)).map (inv ξ) ≫ (ι z).hom) := inferInstance
    rw [Category.id_comp, Category.comp_id, Category.comp_id] at h₁
    have key : ∀ h : z ⟶ z', (M.map h = g ∧ T.map h.op = (ι z').inv ≫ V.θ g (N.pt z') ≫
        (V.ev (M.obj z)).map (inv ξ) ≫ (ι z).hom) ↔ (M.map h = g ∧ N.functor.map h = n) := by
      intro h
      refine and_congr_right fun e => ?_
      subst e
      rw [hmap h]
      refine (hom_eq_iff H N ι hι hN h (asIso ξ)).symm.trans ?_
      constructor
      · intro e
        exact ⟨rfl, (Category.comp_id _).trans e⟩
      · rintro ⟨_, e⟩
        exact (Category.comp_id _).symm.trans e
    exact (existsUnique_congr key).1 (H.full g _ h₁)
  · intro y d ζ
    let x' : K.obj (op (β.obj d)) := (K.map ζ.inv.op).toFunctor.obj y.fiber
    have h₀ := H.ev_lift d (𝟙 x')
    obtain ⟨z, rfl, i, hi⟩ := H.ess d ((V.ev d).obj x')
      (IsHomLift.domain_eq p (𝟙 (L.obj (op d))) ((V.ev d).map (𝟙 x')))
    have := hι z
    have := H.ev_lift (M.obj z) (𝟙 x')
    have h₁ : p.IsHomLift (𝟙 (L.obj (op (M.obj z))) ≫ 𝟙 _) (i.hom ≫ (ι z).inv) := inferInstance
    rw [Category.comp_id] at h₁
    obtain ⟨ξ, -, -⟩ := V.fill_of_lift (M.obj z) (𝟙 (L.obj (op (M.obj z))))
      ((V.ev (M.obj z)).map (𝟙 x')) (i.hom ≫ (ι z).inv)
    obtain ⟨k, hk⟩ := N.exists_iso hK y ζ ξ
    refine ⟨z, rfl, k, ?_⟩
    rw [eqToHom_refl, β.map_id]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans hk

/-- The lifting data behind `exists_cartesian_functor`: its points evaluate to the values of
`T`, its arrows are determined by the arrows of `T`, and its functor to the total category is
cartesian over the image of `β`. -/
theorem exists_strictLiftData_cartesian (H : SectionEvaluation V L M T)
    (hK : ∀ c, IsGroupoid (K.obj c)) :
    ∃ (N : StrictLiftData K (M ⋙ β))
      (ι : ∀ z, (V.ev (M.obj z)).obj (N.pt z) ≅ T.obj (op z)),
      (∀ z, p.IsHomLift (𝟙 (L.obj (op (M.obj z)))) (ι z).hom) ∧
      (∀ {z z' : 𝓕} (h : z ⟶ z'), ((ι z').hom ≫ T.map h.op ≫ (ι z).inv) ≫
        (V.ev (M.obj z)).map (N.hom h) = V.θ (M.map h) (N.pt z')) ∧
      (∀ {z z' : 𝓕} (n : N.functor.obj z ⟶ N.functor.obj z') (g : M.obj z ⟶ M.obj z'),
        n.base ≫ eqToHom (Functor.congr_obj N.functor_forget z') =
          eqToHom (Functor.congr_obj N.functor_forget z) ≫ β.map g →
            ∃! h : z ⟶ z', M.map h = g ∧ N.functor.map h = n) ∧
      ∀ (y : (strictPseudofunctor K).CoGrothendieck) (d : D₀) (ζ : y.base ≅ β.obj d),
        ∃ (z : 𝓕) (hz : M.obj z = d) (k : y ≅ N.functor.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj N.functor_forget z) ≫
            β.map (eqToHom hz) = ζ.hom := by
  obtain ⟨N, ι, hι, hN⟩ := exists_data H
  exact ⟨N, ι, hι, hN, strictLiftData_cartesian_of H hK N ι hι hN⟩

/-- **Sections are trivialized points.** The points of `𝓕` are the points of the total category of
`K` over the image of `β`: there is a functor over `β` which is bijective on arrows over an arrow
of `D₀`, and every point over an object isomorphic to `β d` comes from `𝓕`. -/
@[blueprint "section_evaluation_cartesian"]
theorem exists_cartesian_functor (H : SectionEvaluation V L M T)
    (hK : ∀ c, IsGroupoid (K.obj c)) :
    ∃ (Φ : 𝓕 ⥤ (strictPseudofunctor K).CoGrothendieck)
      (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget (strictPseudofunctor K) = M ⋙ β),
      (∀ {z z' : 𝓕} (n : Φ.obj z ⟶ Φ.obj z') (g : M.obj z ⟶ M.obj z'),
        n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
          eqToHom (Functor.congr_obj hΦ z) ≫ β.map g → ∃! h : z ⟶ z', M.map h = g ∧ Φ.map h = n) ∧
      ∀ (y : (strictPseudofunctor K).CoGrothendieck) (d : D₀) (ζ : y.base ≅ β.obj d),
        ∃ (z : 𝓕) (hz : M.obj z = d) (k : y ≅ Φ.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫ β.map (eqToHom hz) = ζ.hom := by
  obtain ⟨N, -, -, -, h₁, h₂⟩ := exists_strictLiftData_cartesian H hK
  exact ⟨N.functor, N.functor_forget, h₁, h₂⟩

end StrictEvaluation

end HodgeAtoms.Stack
