module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.two_fiber_product_naturality_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.section_matching
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso

/-! # Matching the points of a 2-fibre product with sections of a family

Given a representation of the slice data of a morphism `π : U ⟶ sliceExtension M₀` by a
pseudofunctor `U₀` over the slice, whose objects over one object `ξ` of `M₀` are the points of a
scheme `C`, the objects of the 2-fibre product of `π` with a point of `M` are matched with the
points of `C`.
-/

public section

open CategoryTheory Opposite Bicategory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The relation between objects of the 2-fibre product of `π` and `t` and points of `C`
determined by slice data for `π` and a point map for the objects of `U₀` over base changes of
`ξ`. -/
@[blueprint "marked_sections_absolute_point_relation"]
theorem exists_pointRelation_of_sliceData
    (S : Scheme.{0}) (M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (U : SchPseudofunctor.{0}) (hU : ∀ b, IsGroupoid (U.obj b))
    (π : U ⟶ sliceExtension M₀)
    (I : ∀ d : Over S, M₀.obj ⟨op d⟩ ⥤ (sliceExtension M₀).obj ⟨op d.left⟩)
    (hI : ∀ d : Over S, I d = inclFibre (F := M₀) d.left d.hom)
    (In : ∀ (W V : Scheme.{0}) (v : V ⟶ W) (a : W ⟶ S) (m : M₀.obj ⟨op (Over.mk a)⟩),
      (I (Over.mk (v ≫ a))).obj
          ((M₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj m) ⟶
        ((sliceExtension M₀).map v.op.toLoc).toFunctor.obj ((I (Over.mk a)).obj m))
    (In_nat : ∀ (W V : Scheme.{0}) (v : V ⟶ W) (a : W ⟶ S) (m m' : M₀.obj ⟨op (Over.mk a)⟩)
      (f : m ⟶ m'),
      (I (Over.mk (v ≫ a))).map
            ((M₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.map f) ≫
          In W V v a m' =
        In W V v a m ≫ ((sliceExtension M₀).map v.op.toLoc).toFunctor.map ((I (Over.mk a)).map f))
    (U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (q : ∀ d : Over S, U₀.obj ⟨op d⟩ → M₀.obj ⟨op d⟩)
    (qm : ∀ (d : Over S) (x y : U₀.obj ⟨op d⟩), (x ⟶ y) → (q d x ⟶ q d y))
    (hthin : ∀ (d : Over S) (x y : U₀.obj ⟨op d⟩) (χ χ' : x ⟶ y),
      qm d x y χ = qm d x y χ' → χ = χ')
    (J : ∀ d : Over S, U₀.obj ⟨op d⟩ ⥤ U.obj ⟨op d.left⟩)
    (hJ : ∀ d, (J d).Full)
    (hess : ∀ (W : Scheme.{0}) (u : U.obj ⟨op W⟩), ∃ (a : W ⟶ S)
      (x : U₀.obj ⟨op (Over.mk a)⟩), Nonempty ((J (Over.mk a)).obj x ≅ u))
    (θ : ∀ (d : Over S) (x : U₀.obj ⟨op d⟩),
      (π.app ⟨op d.left⟩).toFunctor.obj ((J d).obj x) ≅ (I d).obj (q d x))
    (hθ : ∀ (d : Over S) (x y : U₀.obj ⟨op d⟩) (χ : x ⟶ y),
      (π.app ⟨op d.left⟩).toFunctor.map ((J d).map χ) ≫ (θ d y).hom =
        (θ d x).hom ≫ (I d).map (qm d x y χ))
    (μ : ∀ (W V : Scheme.{0}) (v : V ⟶ W) (a : W ⟶ S) (x : U₀.obj ⟨op (Over.mk a)⟩),
      q (Over.mk (v ≫ a))
          ((U₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj x) ≅
        (M₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj
          (q (Over.mk a) x))
    (hres : ∀ (W V : Scheme.{0}) (v : V ⟶ W) (a : W ⟶ S) (x : U₀.obj ⟨op (Over.mk a)⟩),
      ∃ κ : (J (Over.mk (v ≫ a))).obj
          ((U₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj x) ≅
          (U.map v.op.toLoc).toFunctor.obj ((J (Over.mk a)).obj x),
        (π.app ⟨op V⟩).toFunctor.map κ.hom ≫
            (π.naturality v.op.toLoc).hom.toNatTrans.app ((J (Over.mk a)).obj x) ≫
            ((sliceExtension M₀).map v.op.toLoc).toFunctor.map (θ (Over.mk a) x).hom =
          (θ (Over.mk (v ≫ a))
              ((U₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj
                x)).hom ≫
            (I (Over.mk (v ≫ a))).map (μ W V v a x).hom ≫ In W V v a (q (Over.mk a) x))
    (T : Scheme.{0})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (sliceExtension M₀))
    (c : T ⟶ S) (ξ : M₀.obj ⟨op (Over.mk c)⟩)
    (ρ : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a),
      (I (Over.mk a)).obj
          ((M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) ≅
        (t.app ⟨op W⟩).toFunctor.obj
          ((⟨⟨g⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩)))
    (hρ : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a) (V : Scheme.{0})
      (v : V ⟶ W) (ha' : (v ≫ g) ≫ c = v ≫ a),
      In W V v a
          ((M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) ≫
        ((sliceExtension M₀).map v.op.toLoc).toFunctor.map (ρ W a g ha).hom ≫
        (t.naturality v.op.toLoc).inv.toNatTrans.app
          ((⟨⟨g⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩)) =
      (I (Over.mk (v ≫ a))).map
          ((M₀.mapComp (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc
            (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).inv.toNatTrans.app ξ) ≫
        (ρ V (v ≫ a) (v ≫ g) ha').hom)
    (C : Scheme.{0}) (p : C ⟶ T)
    (lam : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a)
      (x : U₀.obj ⟨op (Over.mk a)⟩),
      (q (Over.mk a) x ≅
        (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) → (W ⟶ C))
    (lam_base : ∀ W a g ha x ψ, lam W a g ha x ψ ≫ p = g)
    (lam_res : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a)
      (x : U₀.obj ⟨op (Over.mk a)⟩)
      (ψ : q (Over.mk a) x ≅
        (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ)
      (V : Scheme.{0}) (v : V ⟶ W) (ha' : (v ≫ g) ≫ c = v ≫ a),
      lam V (v ≫ a) (v ≫ g) ha'
        ((U₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj x)
        (μ W V v a x ≪≫
          (M₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.mapIso ψ ≪≫
          ((Cat.Hom.toNatIso (M₀.mapComp (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc
            (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc)).app ξ).symm) =
        v ≫ lam W a g ha x ψ)
    (lam_inj : ∀ (W a g ha) (x x' : U₀.obj ⟨op (Over.mk a)⟩)
      (ψ : q (Over.mk a) x ≅
        (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ)
      (ψ' : q (Over.mk a) x' ≅
        (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ),
      lam W a g ha x ψ = lam W a g ha x' ψ' → ∃ χ : x ⟶ x', qm _ _ _ χ ≫ ψ'.hom = ψ.hom)
    (lam_hom : ∀ (W a g ha) (x x' : U₀.obj ⟨op (Over.mk a)⟩)
      (ψ : q (Over.mk a) x ≅
        (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ)
      (ψ' : q (Over.mk a) x' ≅
        (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ)
      (χ : x ⟶ x'), qm _ _ _ χ ≫ ψ'.hom = ψ.hom → lam W a g ha x ψ = lam W a g ha x' ψ')
    (lam_surj : ∀ (W : Scheme.{0}) (l : W ⟶ C), ∃ x ψ,
      lam W ((l ≫ p) ≫ c) (l ≫ p) rfl x ψ = l) :
    ∃ Rel : ∀ (W : Scheme.{0}),
        CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor → (W ⟶ C) → Prop,
      (∀ (W : Scheme.{0})
        (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor),
        ∃ l, Rel W z l) ∧
      (∀ (W : Scheme.{0})
        (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
        (l l' : W ⟶ C), Rel W z l → Rel W z l' → l = l') ∧
      (∀ (W : Scheme.{0})
        (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
        (l : W ⟶ C), (z ⟶ z') → Rel W z l → Rel W z' l) ∧
      (∀ (W : Scheme.{0})
        (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
        (l : W ⟶ C), Rel W z l → Rel W z' l → Nonempty (z ≅ z')) ∧
      (∀ (W V : Scheme.{0}) (v : V ⟶ W)
        (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
        (l : W ⟶ C), Rel W z l →
          Rel V ((TauCeti.Stack.twoFiberProduct.map.{1, 0} π t v.op).obj z) (v ≫ l)) ∧
      (∀ (W : Scheme.{0}) (l : W ⟶ C), ∃ z, Rel W z l) ∧
      (∀ (W : Scheme.{0})
        (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
        (l : W ⟶ C), Rel W z l → l ≫ p = z.snd.down.as) ∧
      (∀ (W : Scheme.{0})
        (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
        (f g : z ⟶ z'), f = g) ∧
      (∀ (W : Scheme.{0})
        (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
        (l : W ⟶ C), Rel W z l →
          ∃ (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a) (x : U₀.obj ⟨op (Over.mk a)⟩)
            (ψ : q (Over.mk a) x ≅
              (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ),
            g = z.snd.down.as ∧ Nonempty ((J (Over.mk a)).obj x ≅ z.fst) ∧
              lam W a g ha x ψ = l) := by
  have hfull : ∀ d : Over S, (I d).Full := fun d => by
    rw [hI d]; exact inclFibre_full _ _
  have hfaith : ∀ d : Over S, (I d).Faithful := fun d => by
    rw [hI d]; exact inclFibre_faithful _ _
  -- morphisms between points of `h_T` over one scheme are unique and force equality
  have hpt : ∀ (W : Scheme.{0}) (g g' : W ⟶ T),
      ((Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj T) (op W)).symm g ⟶
        (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj T) (op W)).symm g') → g = g' := by
    intro W g g' m
    have := Pseudofunctor.ofPresheaf.eq_of_hom.{1} (P := yoneda.obj T) m
    exact ((Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj T) (op W)).apply_symm_apply
      g).symm.trans (this.trans
        ((Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj T) (op W)).apply_symm_apply g'))
  have hsub : ∀ (W : Scheme.{0}) (y y' : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩),
      Subsingleton (y ⟶ y') := fun W y y' =>
    ⟨fun f g => Subsingleton.elim
      (α := (show ULift.{1} (Discrete ((yoneda.obj T).obj (op W))) from y).down ⟶
        (show ULift.{1} (Discrete ((yoneda.obj T).obj (op W))) from y').down) f g⟩
  let Rel : ∀ (W : Scheme.{0}),
      CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor → (W ⟶ C) → Prop :=
    fun W z l => ∃ (a : W ⟶ S) (ha : z.snd.down.as ≫ c = a) (x : U₀.obj ⟨op (Over.mk a)⟩)
      (φ : (J (Over.mk a)).obj x ≅ z.fst)
      (ψ : q (Over.mk a) x ≅
        (M₀.map (Over.homMk z.snd.down.as ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ),
      (π.app ⟨op W⟩).toFunctor.map φ.hom ≫ z.iso.hom =
          (θ (Over.mk a) x).hom ≫ (I (Over.mk a)).map ψ.hom ≫
            (ρ W a z.snd.down.as ha).hom ∧
        lam W a z.snd.down.as ha x ψ = l
  have hex : ∀ (W : Scheme.{0})
      (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor),
      ∃ l, Rel W z l := by
    intro W z
    obtain ⟨u, ⟨⟨g⟩⟩, α⟩ := z
    obtain ⟨a, x, ⟨e⟩⟩ := hess W u
    let m : (I (Over.mk a)).obj (q (Over.mk a) x) ≅
        (I (Over.mk (g ≫ c))).obj
          ((M₀.map (Over.homMk g rfl : Over.mk (g ≫ c) ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) :=
      (θ (Over.mk a) x).symm ≪≫ (π.app ⟨op W⟩).toFunctor.mapIso e ≪≫ α ≪≫
        (ρ W (g ≫ c) g rfl).symm
    have hag : a = g ≫ c := by
      have e₁ : (I (Over.mk a)).obj (q (Over.mk a) x) =
          (inclFibre (F := M₀) W a).obj (q (Over.mk a) x) :=
        congrArg (fun F : _ ⥤ _ => F.obj (q (Over.mk a) x)) (hI (Over.mk a))
      have e₂ := congrArg (fun F : _ ⥤ _ => F.obj
        ((M₀.map (Over.homMk g rfl : Over.mk (g ≫ c) ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ))
        (hI (Over.mk (g ≫ c)))
      exact eq_of_inclFibre_iso ((eqToIso e₁).symm ≪≫ m ≪≫ eqToIso e₂)
    subst hag
    obtain ⟨ψ, hψ⟩ : ∃ ψ : q (Over.mk (g ≫ c)) x ≅
        (M₀.map (Over.homMk g rfl : Over.mk (g ≫ c) ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ,
        (I (Over.mk (g ≫ c))).map ψ.hom = m.hom := by
      have := hfull (Over.mk (g ≫ c))
      have := hfaith (Over.mk (g ≫ c))
      exact ⟨(I (Over.mk (g ≫ c))).preimageIso m, (I (Over.mk (g ≫ c))).map_preimage _⟩
    refine ⟨lam W (g ≫ c) g rfl x ψ, g ≫ c, rfl, x, e, ψ, ?_, rfl⟩
    change _ = (θ (Over.mk (g ≫ c)) x).hom ≫ _ ≫ (ρ W (g ≫ c) g rfl).hom
    rw [hψ]
    simp [m]
  have huniq : ∀ (W : Scheme.{0})
      (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l l' : W ⟶ C), Rel W z l → Rel W z l' → l = l' := by
    rintro W z l l' ⟨a, ha, x, φ, ψ, hsq, rfl⟩ ⟨a', ha', x', φ', ψ', hsq', rfl⟩
    subst ha ha'
    exact sectionMatching_unique (π.app ⟨op W⟩).toFunctor
      (I (Over.mk (z.snd.down.as ≫ c))) (J (Over.mk (z.snd.down.as ≫ c)))
      (q (Over.mk (z.snd.down.as ≫ c))) (qm (Over.mk (z.snd.down.as ≫ c)))
      (θ (Over.mk (z.snd.down.as ≫ c))) (hθ (Over.mk (z.snd.down.as ≫ c))) (hfaith _) (hJ _)
      (ρ W _ z.snd.down.as rfl) (lam W _ z.snd.down.as rfl) (lam_hom W _ _ rfl)
      z.iso.hom x x' φ φ' ψ ψ' hsq hsq'
  have hcongr : ∀ (W : Scheme.{0})
      (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), (z ⟶ z') → Rel W z l → Rel W z' l := by
    rintro W ⟨u, ⟨⟨g⟩⟩, α⟩ ⟨u', ⟨⟨g'⟩⟩, α'⟩ l m ⟨a, ha, x, φ, ψ, hsq, hl⟩
    obtain rfl : g = g' := hpt W g g' m.snd
    have := hU ⟨op W⟩
    refine ⟨a, ha, x, φ ≪≫ asIso m.fst, ψ, ?_, hl⟩
    have hw := m.w
    have hm : m.snd = 𝟙 _ := (hsub W _ _).elim _ _
    rw [hm] at hw
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at hw
    change (π.app ⟨op W⟩).toFunctor.map (φ.hom ≫ m.fst) ≫ α'.hom = _
    erw [CategoryTheory.Functor.map_comp, Category.assoc, hw]
    exact hsq
  have hover : ∀ (W : Scheme.{0})
      (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), Rel W z l → l ≫ p = z.snd.down.as := by
    rintro W z l ⟨a, ha, x, φ, ψ, hsq, rfl⟩
    exact lam_base _ _ _ _ _ _
  have hinj : ∀ (W : Scheme.{0})
      (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), Rel W z l → Rel W z' l → Nonempty (z ≅ z') := by
    intro W z z' l hz hz'
    have hg : z.snd.down.as = z'.snd.down.as := (hover W z l hz).symm.trans (hover W z' l hz')
    obtain ⟨u, ⟨⟨g⟩⟩, α⟩ := z
    obtain ⟨u', ⟨⟨g'⟩⟩, α'⟩ := z'
    change g = g' at hg
    subst hg
    obtain ⟨a, ha, x, φ, ψ, hsq, hl⟩ := hz
    obtain ⟨a', ha', x', φ', ψ', hsq', hl'⟩ := hz'
    change g ≫ c = a at ha
    change g ≫ c = a' at ha'
    subst ha ha'
    obtain ⟨i, hi⟩ := sectionMatching_isomorphic (π.app ⟨op W⟩).toFunctor
      (I (Over.mk (g ≫ c))) (J (Over.mk (g ≫ c)))
      (q (Over.mk (g ≫ c))) (qm (Over.mk (g ≫ c)))
      (θ (Over.mk (g ≫ c))) (hθ (Over.mk (g ≫ c))) (hU ⟨op W⟩)
      (ρ W _ g rfl) (lam W _ g rfl) (lam_inj W _ _ rfl)
      α.hom α'.hom x x' φ φ' ψ ψ' hsq hsq' (hl.trans hl'.symm)
    refine ⟨CategoricalPullback.mkIso i (Iso.refl _) ?_⟩
    change (π.app ⟨op W⟩).toFunctor.map i.hom ≫ α'.hom =
      α.hom ≫ (t.app ⟨op W⟩).toFunctor.map (𝟙 _)
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hi
  have hrestrict : ∀ (W V : Scheme.{0}) (v : V ⟶ W)
      (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), Rel W z l →
        Rel V ((TauCeti.Stack.twoFiberProduct.map.{1, 0} π t v.op).obj z) (v ≫ l) := by
    rintro W V v ⟨u, ⟨⟨g⟩⟩, α⟩ l ⟨a, ha, x, φ, ψ, hsq, rfl⟩
    change g ≫ c = a at ha
    have ha' : (v ≫ g) ≫ c = v ≫ a := by rw [Category.assoc, ha]
    obtain ⟨κ, hκ⟩ := hres W V v a x
    refine ⟨v ≫ a, ha', _, κ ≪≫ (U.map v.op.toLoc).toFunctor.mapIso φ,
      μ W V v a x ≪≫
        (M₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.mapIso ψ ≪≫
        ((Cat.Hom.toNatIso (M₀.mapComp (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc
          (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc)).app ξ).symm,
      ?_, lam_res W a g ha x ψ V v ha'⟩
    have n1 := (π.naturality v.op.toLoc).hom.toNatTrans.naturality φ.hom
    have n2 := In_nat W V v a _ _ ψ.hom
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map] at n1
    change (π.app ⟨op V⟩).toFunctor.map (κ.hom ≫ (U.map v.op.toLoc).toFunctor.map φ.hom) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{1, 0} π t v.op ⟨u, ⟨⟨g⟩⟩, α⟩).hom =
      (θ (Over.mk (v ≫ a)) _).hom ≫
        (I (Over.mk (v ≫ a))).map
          ((μ W V v a x).hom ≫
            (M₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.map ψ.hom ≫
            (M₀.mapComp (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc
              (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).inv.toNatTrans.app ξ) ≫
        (ρ V (v ≫ a) (v ≫ g) ha').hom
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp]
    have key := sectionMatching_restrict ((sliceExtension M₀).map v.op.toLoc).toFunctor
      _ _ _ _ _ hsq _ _ _ _ n1 _ _ _ hκ _ _ n2.symm _ _ _ (hρ W a g ha V v ha')
    exact key
  have hsurj : ∀ (W : Scheme.{0}) (l : W ⟶ C), ∃ z, Rel W z l := by
    intro W l
    obtain ⟨x, ψ, hl⟩ := lam_surj W l
    refine ⟨⟨(J _).obj x, (⟨⟨l ≫ p⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩),
      θ _ x ≪≫ (I _).mapIso ψ ≪≫ ρ W _ (l ≫ p) rfl⟩,
      _, rfl, x, Iso.refl _, ψ, ?_, hl⟩
    change (π.app ⟨op W⟩).toFunctor.map (𝟙 _) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hthinD : ∀ (W : Scheme.{0})
      (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (f g : z ⟶ z'), f = g := by
    intro W z z' m m'
    obtain ⟨l, a, ha, x, φ, ψ, hsq, hl⟩ := hex W z
    obtain ⟨l', a', ha', x', φ', ψ', hsq', hl'⟩ := hex W z'
    have hg : z.snd.down.as = z'.snd.down.as := hpt W _ _ m.snd
    have hsnd : m.snd = m'.snd := (hsub W _ _).elim _ _
    have haa : a = a' := by rw [← ha, ← ha', hg]
    subst haa
    have hπ : (π.app ⟨op W⟩).toFunctor.map m.fst = (π.app ⟨op W⟩).toFunctor.map m'.fst := by
      have h1 := m.w
      have h2 := m'.w
      rw [hsnd] at h1
      exact (cancel_mono z'.iso.hom).1 (h1.trans h2.symm)
    refine CategoricalPullback.hom_ext ?_ hsnd
    exact sectionMatching_thin (π.app ⟨op W⟩).toFunctor
      (I (Over.mk a)) (J (Over.mk a)) (q (Over.mk a)) (qm (Over.mk a))
      (θ (Over.mk a)) (hθ (Over.mk a)) (hfaith _) (hJ _) (hthin (Over.mk a))
      φ φ' m.fst m'.fst hπ
  exact ⟨Rel, hex, huniq, hcongr, hinj, hrestrict, hsurj, hover, hthinD,
    fun W z l ⟨a, ha, x, φ, ψ, _, hl⟩ => ⟨a, _, ha, x, ψ, rfl, ⟨φ⟩, hl⟩⟩

end HodgeAtoms.Stack
