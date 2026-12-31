module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

namespace HodgeAtoms.Stack

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

/-- Points of a represented scheme: for a space representation whose representing
presheaf is the functor of points of a scheme `X`, the assignment sending a map
`φ : b ⟶ X` to the attached fibre object is injective and surjective up to
isomorphism, and natural under restriction up to isomorphism. -/
theorem spaceRep_point_family {F G : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) {X : Scheme.{u}} (hR : R.space = yoneda.obj X) :
    (∀ (b : Scheme.{u}) (φ φ' : b ⟶ X),
      Nonempty ((R.objOf (hR.symm ▸ φ : R.space.obj (op b))) ≅
        (R.objOf (hR.symm ▸ φ' : R.space.obj (op b)))) → φ = φ') ∧
    (∀ (b : Scheme.{u})
      (c : CategoricalPullback (f.app ⟨op b⟩).toFunctor (t.app ⟨op b⟩).toFunctor),
      ∃ φ : b ⟶ X, Nonempty ((R.objOf (hR.symm ▸ φ : R.space.obj (op b))) ≅ c)) ∧
    (∀ {b b' : Scheme.{u}} (s : b' ⟶ b) (φ : b ⟶ X),
      Nonempty ((R.objOf (hR.symm ▸ (s ≫ φ) : R.space.obj (op b'))) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t s.op).obj
          (R.objOf (hR.symm ▸ φ : R.space.obj (op b))))) := by
  have cast_inj : ∀ {P Q : SchemePresheaf.{u}} (h : P = Q) {d : Scheme.{u}ᵒᵖ}
      {x y : Q.obj d}, (h.symm ▸ x : P.obj d) = (h.symm ▸ y : P.obj d) → x = y := by
    intro P Q h d x y hh
    subst h
    exact hh
  have cast_map : ∀ {P Q : SchemePresheaf.{u}} (h : P = Q) {d d' : Scheme.{u}ᵒᵖ}
      (u : d ⟶ d') (x : Q.obj d), P.map u (h.symm ▸ x : P.obj d) =
        (h.symm ▸ (Q.map u x) : P.obj d') := by
    intro P Q h d d' u x
    subst h
    rfl
  have cast_cast : ∀ {P Q : SchemePresheaf.{u}} (h : P = Q) {d : Scheme.{u}ᵒᵖ}
      (y : P.obj d), (h.symm ▸ (h ▸ y : Q.obj d) : P.obj d) = y := by
    intro P Q h d y
    subst h
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro b φ φ' hiso
    have hpoint : R.pointOf (R.objOf (hR.symm ▸ φ : R.space.obj (op b))) =
        R.pointOf (R.objOf (hR.symm ▸ φ' : R.space.obj (op b))) :=
      (R.pointOf_eq_iff).mpr hiso
    rw [R.pointOf_objOf, R.pointOf_objOf] at hpoint
    exact cast_inj hR hpoint
  · intro b c
    refine ⟨(hR ▸ R.pointOf c : (yoneda.obj X).obj (op b)), ?_⟩
    have hcast : (hR.symm ▸ (hR ▸ R.pointOf c : (yoneda.obj X).obj (op b)) :
        R.space.obj (op b)) = R.pointOf c := cast_cast hR _
    rw [hcast]
    exact R.objOf_pointOf_iso c
  · intro b b' s φ
    have hpoint : R.pointOf (R.objOf (hR.symm ▸ (s ≫ φ) : R.space.obj (op b'))) =
        R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t s.op).obj
          (R.objOf (hR.symm ▸ φ : R.space.obj (op b)))) := by
      rw [R.pointOf_objOf, R.pointOf_restrict, R.pointOf_objOf]
      exact (cast_map hR s.op φ).symm
    exact (R.pointOf_eq_iff).mp hpoint

/-- Two point families for one fibre: if `Ffam` and `Gfam` assign to every scheme
`b` and map `b ⟶ X`, resp. `b ⟶ Z`, an object of the fibre of a 2-fibre product
over `b`, both injective and surjective up to isomorphism, natural under
restriction up to isomorphism, and compatible with given maps `X ⟶ T`, `Z ⟶ T`
to the base, then `X` and `Z` are isomorphic over `T`. -/
theorem point_family_iso {F G : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T X Z : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (famX : X ⟶ T) (famZ : Z ⟶ T)
    (Ffam : ∀ (b : Scheme.{u}), (b ⟶ X) →
      CategoricalPullback (f.app ⟨op b⟩).toFunctor (t.app ⟨op b⟩).toFunctor)
    (Gfam : ∀ (b : Scheme.{u}), (b ⟶ Z) →
      CategoricalPullback (f.app ⟨op b⟩).toFunctor (t.app ⟨op b⟩).toFunctor)
    (hinjF : ∀ (b : Scheme.{u}) (φ φ' : b ⟶ X),
      Nonempty (Ffam b φ ≅ Ffam b φ') → φ = φ')
    (hinjG : ∀ (b : Scheme.{u}) (ψ ψ' : b ⟶ Z),
      Nonempty (Gfam b ψ ≅ Gfam b ψ') → ψ = ψ')
    (hsurjF : ∀ (b : Scheme.{u})
      (c : CategoricalPullback (f.app ⟨op b⟩).toFunctor (t.app ⟨op b⟩).toFunctor),
      ∃ φ : b ⟶ X, Nonempty (Ffam b φ ≅ c))
    (hsurjG : ∀ (b : Scheme.{u})
      (c : CategoricalPullback (f.app ⟨op b⟩).toFunctor (t.app ⟨op b⟩).toFunctor),
      ∃ ψ : b ⟶ Z, Nonempty (Gfam b ψ ≅ c))
    (hnatF : ∀ {b b' : Scheme.{u}} (s : b' ⟶ b) (φ : b ⟶ X),
      Nonempty (Ffam b' (s ≫ φ) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t s.op).obj (Ffam b φ)))
    (hnatG : ∀ {b b' : Scheme.{u}} (s : b' ⟶ b) (ψ : b ⟶ Z),
      Nonempty (Gfam b' (s ≫ ψ) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t s.op).obj (Gfam b ψ)))
    (hcompatF : ∀ (b : Scheme.{u}) (φ : b ⟶ X),
      (Ffam b φ).snd = schemePt (φ ≫ famX))
    (hcompatG : ∀ (b : Scheme.{u}) (ψ : b ⟶ Z),
      (Gfam b ψ).snd = schemePt (ψ ≫ famZ)) :
    ∃ e : X ≅ Z, e.hom ≫ famZ = famX := by
  classical
  choose gmap hgmap using fun (b : Scheme.{u}) (φ : b ⟶ X) => hsurjG b (Ffam b φ)
  choose fmap hfmap using fun (b : Scheme.{u}) (ψ : b ⟶ Z) => hsurjF b (Gfam b ψ)
  have hgcompat : ∀ (b : Scheme.{u}) (φ : b ⟶ X), gmap b φ ≫ famZ = φ ≫ famX := by
    intro b φ
    obtain ⟨e⟩ := hgmap b φ
    have hsnd := e.hom.snd
    rw [hcompatG b (gmap b φ), hcompatF b φ] at hsnd
    exact eq_of_hom_schemePt hsnd
  have gmap_nat : ∀ {b b' : Scheme.{u}} (s : b' ⟶ b) (φ : b ⟶ X),
      gmap b' (s ≫ φ) = s ≫ gmap b φ := by
    intro b b' s φ
    apply hinjG b' (gmap b' (s ≫ φ)) (s ≫ gmap b φ)
    obtain ⟨e1⟩ := hgmap b' (s ≫ φ)
    obtain ⟨e2⟩ := hnatF s φ
    obtain ⟨e3⟩ := hgmap b φ
    obtain ⟨e4⟩ := hnatG s (gmap b φ)
    exact ⟨e1 ≪≫ e2 ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t s.op).mapIso e3.symm ≪≫ e4.symm⟩
  have fmap_nat : ∀ {b b' : Scheme.{u}} (s : b' ⟶ b) (ψ : b ⟶ Z),
      fmap b' (s ≫ ψ) = s ≫ fmap b ψ := by
    intro b b' s ψ
    apply hinjF b' (fmap b' (s ≫ ψ)) (s ≫ fmap b ψ)
    obtain ⟨e1⟩ := hfmap b' (s ≫ ψ)
    obtain ⟨e2⟩ := hnatG s ψ
    obtain ⟨e3⟩ := hfmap b ψ
    obtain ⟨e4⟩ := hnatF s (fmap b ψ)
    exact ⟨e1 ≪≫ e2 ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t s.op).mapIso e3.symm ≪≫ e4.symm⟩
  have hinvGF : ∀ (b : Scheme.{u}) (φ : b ⟶ X), fmap b (gmap b φ) = φ := by
    intro b φ
    apply hinjF b (fmap b (gmap b φ)) φ
    obtain ⟨e1⟩ := hfmap b (gmap b φ)
    obtain ⟨e2⟩ := hgmap b φ
    exact ⟨e1 ≪≫ e2⟩
  have hinvFG : ∀ (b : Scheme.{u}) (ψ : b ⟶ Z), gmap b (fmap b ψ) = ψ := by
    intro b ψ
    apply hinjG b (gmap b (fmap b ψ)) ψ
    obtain ⟨e1⟩ := hgmap b (fmap b ψ)
    obtain ⟨e2⟩ := hfmap b ψ
    exact ⟨e1 ≪≫ e2⟩
  let ψ₀ : X ⟶ Z := gmap X (𝟙 X)
  let φ₀ : Z ⟶ X := fmap Z (𝟙 Z)
  have fmap_eq : ∀ (b : Scheme.{u}) (ψ : b ⟶ Z), fmap b ψ = ψ ≫ φ₀ := by
    intro b ψ
    have h := fmap_nat ψ (𝟙 Z)
    simpa using h
  have gmap_eq : ∀ (b : Scheme.{u}) (φ : b ⟶ X), gmap b φ = φ ≫ ψ₀ := by
    intro b φ
    have h := gmap_nat φ (𝟙 X)
    simpa using h
  have hψφ : ψ₀ ≫ φ₀ = 𝟙 X := by
    have h1 := fmap_eq X ψ₀
    have h2 := hinvGF X (𝟙 X)
    rw [← h1]
    exact h2
  have hφψ : φ₀ ≫ ψ₀ = 𝟙 Z := by
    have h1 := gmap_eq Z φ₀
    have h2 := hinvFG Z (𝟙 Z)
    rw [← h1]
    exact h2
  refine ⟨⟨ψ₀, φ₀, hψφ, hφψ⟩, ?_⟩
  have hcompat := hgcompat X (𝟙 X)
  simp only [Category.id_comp] at hcompat
  exact hcompat

end HodgeAtoms.Stack
