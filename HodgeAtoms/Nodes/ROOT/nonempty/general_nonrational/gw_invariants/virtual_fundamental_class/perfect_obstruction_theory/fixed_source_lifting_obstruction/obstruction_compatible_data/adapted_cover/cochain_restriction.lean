module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.adapted_cover.adapted_cover_overlaps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_presheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.WithTerminal.Basic
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v₁ v₂

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

/-- Given a cover `U₂` of `X₂`, adapted squares `W k` over `(τ k, t k)`, and a family of
overlap squares `Wb b` for pairs `b : Fin 2 → ι₁` which represent the products in the chart
sites, there are natural cochain restriction maps in degrees `0` and `1` from the Čech
cochains of any abelian sheaf `G` on `X₂` over `U₂` to the Čech cochains of `c⁻¹G` over the
cover `p₁(W k)`. On a pair `b` the degree-one component is obtained by restricting along
`t_b` to the overlap square `Wb b` and applying the chart unit. The restriction commutes with
the differential `d 0 1` and is natural in `G`. -/
theorem exists_adapted_cochainRestriction
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {ι₁ : Type v₁} {ι₂ : Type v₂}
    [HasFiniteProducts (WithTerminal (Charts X₁))]
    [HasFiniteProducts (WithTerminal (Charts X₂))]
    [HasProducts.{v₁} AddCommGrpCat.{u + 1}]
    [HasProducts.{v₂} AddCommGrpCat.{u + 1}]
    (U₂ : ι₂ → Charts X₂)
    (W : ι₁ → (inverseImageSquareCategory X₁ X₂ c).1)
    (τ : ι₁ → ι₂)
    (t : ∀ k, (inverseImageSquareCategory X₁ X₂ c).2.2.obj (W k) ⟶ U₂ (τ k))
    (Wb : (Fin 2 → ι₁) → (inverseImageSquareCategory X₁ X₂ c).1)
    (hb₁ : ∀ b, WithTerminal.of ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (Wb b)) =
      ∏ᶜ fun j : Fin 2 =>
        WithTerminal.incl.obj ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (W (b j))))
    (Qb : (Fin 2 → ι₁) → Charts X₂)
    (hb₂ : ∀ b, WithTerminal.of (Qb b) =
      ∏ᶜ fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j))))
    (m₀ : ∀ b, Wb b ⟶ W (b 0))
    (m₁ : ∀ b, Wb b ⟶ W (b 1))
    (tb : ∀ b, (inverseImageSquareCategory X₁ X₂ c).2.2.obj (Wb b) ⟶ Qb b)
    (hm₀ : ∀ b, WithTerminal.incl.map ((inverseImageSquareCategory X₁ X₂ c).2.1.map (m₀ b)) =
      eqToHom (hb₁ b) ≫
        Pi.π (fun j : Fin 2 =>
          WithTerminal.incl.obj ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (W (b j)))) 0)
    (hm₁ : ∀ b, WithTerminal.incl.map ((inverseImageSquareCategory X₁ X₂ c).2.1.map (m₁ b)) =
      eqToHom (hb₁ b) ≫
        Pi.π (fun j : Fin 2 =>
          WithTerminal.incl.obj ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (W (b j)))) 1)
    (ht₀ : ∀ b, WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b) ≫
        Pi.π (fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j)))) 0 =
      WithTerminal.incl.map
        ((inverseImageSquareCategory X₁ X₂ c).2.2.map (m₀ b) ≫ t (b 0)))
    (ht₁ : ∀ b, WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b) ≫
        Pi.π (fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j)))) 1 =
      WithTerminal.incl.map
        ((inverseImageSquareCategory X₁ X₂ c).2.2.map (m₁ b) ≫ t (b 1))) :
    let B := inverseImageSquareCategory X₁ X₂ c
    let p₁ := B.2.1
    let p₂ := B.2.2
    let D := etaleChartAbelianPullbackData X₁ X₂ c
    let cInv := D.inverseImage
    let U₂' := WithTerminal.incl.obj ∘ U₂
    let W₁ : ι₁ → Charts X₁ := fun k => p₁.obj (W k)
    let W₁' := WithTerminal.incl.obj ∘ W₁
    let G₂ := fun (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) =>
      HodgeAtoms.siteCechPresheaf.obj G
    let G₁ := fun (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) =>
      HodgeAtoms.siteCechPresheaf.obj (cInv.obj G)
    let K₂ := fun (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) =>
      (cechComplexFunctor U₂').obj (G₂ G)
    let K₁ := fun (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) =>
      (cechComplexFunctor W₁').obj (G₁ G)
    ∃ (res₀ : ∀ G : Sheaf (Et X₂) AddCommGrpCat.{u + 1},
        (K₂ G).X 0 ⟶ (K₁ G).X 0)
      (res₁ : ∀ G : Sheaf (Et X₂) AddCommGrpCat.{u + 1},
        (K₂ G).X 1 ⟶ (K₁ G).X 1),
      (∀ (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1})
          (a : (K₂ G).X 0) (h : Fin 1 → ι₁),
        Pi.π (fun h : Fin 1 → ι₁ =>
          (G₁ G).obj (op (∏ᶜ fun j : Fin 1 => W₁' (h j)))) h (res₀ G a) =
        let k := h default
        (G₁ G).map ((productUniqueIso
          (fun j : Fin 1 => W₁' (h j))).hom.op)
          ((D.chartUnit G).app (op (W k))
            ((G₂ G).map
              ((WithTerminal.incl.map (t k) ≫
                (productUniqueIso
                  (fun j : Fin 1 => WithTerminal.incl.obj (U₂ (τ (h j))))).inv).op)
              (Pi.π (fun a : Fin 1 → ι₂ =>
                (G₂ G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
                (fun j : Fin 1 => τ (h j)) a)))) ∧
      (∀ (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1})
          (a : (K₂ G).X 1) (b : Fin 2 → ι₁),
        Pi.π (fun b : Fin 2 → ι₁ =>
          (G₁ G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b (res₁ G a) =
        let f₂b : WithTerminal.incl.obj (p₂.obj (Wb b)) ⟶
            ∏ᶜ fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j))) :=
          WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b)
        (G₁ G).map (eqToHom (hb₁ b).symm).op
          ((D.chartUnit G).app (op (Wb b))
            ((G₂ G).map f₂b.op
              (Pi.π (fun a : Fin 2 → ι₂ =>
                (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
                (τ ∘ b) a)))) ∧
      (∀ (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) (a : (K₂ G).X 0),
        res₁ G ((K₂ G).d 0 1 a) = (K₁ G).d 0 1 (res₀ G a)) ∧
      (∀ {G G' : Sheaf (Et X₂) AddCommGrpCat.{u + 1}} (α : G ⟶ G')
          (z : (K₂ G).X 1),
        res₁ G' (((cechComplexFunctor U₂').map
            (HodgeAtoms.siteCechPresheaf.map α)).f 1 z) =
          ((cechComplexFunctor W₁').map
            (HodgeAtoms.siteCechPresheaf.map (cInv.map α))).f 1 (res₁ G z)) := by
  classical
  let B := inverseImageSquareCategory X₁ X₂ c
  let p₁ := B.2.1
  let p₂ := B.2.2
  let D := etaleChartAbelianPullbackData X₁ X₂ c
  let cInv := D.inverseImage
  let U₂' := WithTerminal.incl.obj ∘ U₂
  let W₁ : ι₁ → Charts X₁ := fun k => p₁.obj (W k)
  let W₁' := WithTerminal.incl.obj ∘ W₁
  let G₂ := fun (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) =>
    HodgeAtoms.siteCechPresheaf.obj G
  let G₁ := fun (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) =>
    HodgeAtoms.siteCechPresheaf.obj (cInv.obj G)
  let K₂ := fun (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) =>
    (cechComplexFunctor U₂').obj (G₂ G)
  let K₁ := fun (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) =>
    (cechComplexFunctor W₁').obj (G₁ G)
  let res₀ : ∀ G : Sheaf (Et X₂) AddCommGrpCat.{u + 1},
      (K₂ G).X 0 ⟶ (K₁ G).X 0 := fun G =>
    Pi.lift fun h : Fin 1 → ι₁ =>
      let k := h default
      Pi.π (fun a : Fin 1 → ι₂ =>
        (G₂ G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
        (fun j : Fin 1 => τ (h j))
      ≫ (G₂ G).map
          ((WithTerminal.incl.map (t k) ≫
            (productUniqueIso
              (fun j : Fin 1 => WithTerminal.incl.obj (U₂ (τ (h j))))).inv).op)
      ≫ (D.chartUnit G).app (op (W k))
      ≫ (G₁ G).map ((productUniqueIso (fun j : Fin 1 => W₁' (h j))).hom.op)
  let res₁ : ∀ G : Sheaf (Et X₂) AddCommGrpCat.{u + 1},
      (K₂ G).X 1 ⟶ (K₁ G).X 1 := fun G =>
    Pi.lift fun b : Fin 2 → ι₁ =>
      let f₂b : WithTerminal.incl.obj (p₂.obj (Wb b)) ⟶
          ∏ᶜ fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j))) :=
        WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b)
      Pi.π (fun a : Fin 2 → ι₂ =>
        (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
        (τ ∘ b)
      ≫ (G₂ G).map f₂b.op
      ≫ (D.chartUnit G).app (op (Wb b))
      ≫ (G₁ G).map (eqToHom (hb₁ b).symm).op
  have hres0formula : ∀ (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1})
      (a : (K₂ G).X 0) (h : Fin 1 → ι₁),
      Pi.π (fun h : Fin 1 → ι₁ =>
        (G₁ G).obj (op (∏ᶜ fun j : Fin 1 => W₁' (h j)))) h (res₀ G a) =
      let k := h default
      (G₁ G).map ((productUniqueIso
        (fun j : Fin 1 => W₁' (h j))).hom.op)
        ((D.chartUnit G).app (op (W k))
          ((G₂ G).map
            ((WithTerminal.incl.map (t k) ≫
              (productUniqueIso
                (fun j : Fin 1 => WithTerminal.incl.obj (U₂ (τ (h j))))).inv).op)
            (Pi.π (fun a : Fin 1 → ι₂ =>
              (G₂ G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
              (fun j : Fin 1 => τ (h j)) a))) := by
    intro G a h
    dsimp only [res₀]
    change (Pi.lift (fun h : Fin 1 → ι₁ =>
      let k := h default
      Pi.π (fun a : Fin 1 → ι₂ =>
        (G₂ G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
        (fun j : Fin 1 => τ (h j))
      ≫ (G₂ G).map
          ((WithTerminal.incl.map (t k) ≫
            (productUniqueIso
              (fun j : Fin 1 => WithTerminal.incl.obj (U₂ (τ (h j))))).inv).op)
      ≫ (D.chartUnit G).app (op (W k))
      ≫ (G₁ G).map ((productUniqueIso (fun j : Fin 1 => W₁' (h j))).hom.op)) ≫
        Pi.π (fun h : Fin 1 → ι₁ =>
          (G₁ G).obj (op (∏ᶜ fun j : Fin 1 => W₁' (h j)))) h) a = _
    erw [Pi.lift_comp_π]
    rfl
  have hres1formula : ∀ (G : Sheaf (Et X₂) AddCommGrpCat.{u + 1})
      (a : (K₂ G).X 1) (b : Fin 2 → ι₁),
      Pi.π (fun b : Fin 2 → ι₁ =>
        (G₁ G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b (res₁ G a) =
      let f₂b : WithTerminal.incl.obj (p₂.obj (Wb b)) ⟶
          ∏ᶜ fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j))) :=
        WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b)
      (G₁ G).map (eqToHom (hb₁ b).symm).op
        ((D.chartUnit G).app (op (Wb b))
          ((G₂ G).map f₂b.op
            (Pi.π (fun a : Fin 2 → ι₂ =>
              (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
              (τ ∘ b) a))) := by
    intro G a b
    dsimp only [res₁]
    change (Pi.lift (fun b : Fin 2 → ι₁ =>
      let f₂b : WithTerminal.incl.obj (p₂.obj (Wb b)) ⟶
          ∏ᶜ fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j))) :=
        WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b)
      Pi.π (fun a : Fin 2 → ι₂ =>
        (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
        (τ ∘ b)
      ≫ (G₂ G).map f₂b.op
      ≫ (D.chartUnit G).app (op (Wb b))
      ≫ (G₁ G).map (eqToHom (hb₁ b).symm).op) ≫
        Pi.π (fun b : Fin 2 → ι₁ =>
          (G₁ G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b) a = _
    erw [Pi.lift_comp_π]
    rfl
  refine ⟨res₀, res₁, ?_, ?_, ?_, ?_⟩
  · intro G a h
    exact hres0formula G a h
  · intro G a b
    exact hres1formula G a b
  · intro G a
    let K₂G := K₂ G
    let K₁G := K₁ G
    let G₂G := G₂ G
    let G₁G := G₁ G
    have pi_elem_ext {β : Type v₁} (F : β → AddCommGrpCat.{u + 1})
        {x y : ↑(∏ᶜ F)} (h : ∀ b, Pi.π F b x = Pi.π F b y) : x = y := by
      apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
      refine Pi.hom_ext _ _ fun b => ?_
      apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
      rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
        AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
        AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h]
    apply pi_elem_ext (fun b : Fin 2 → ι₁ =>
      (G₁G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j))))
    intro b
    have hz : ∀ (n : ℤ) {A B : AddCommGrpCat.{u + 1}} (f : A ⟶ B) (x : A),
        (n • f) x = n • f x := by
      intro n A B f x
      suffices h : (n • f).hom x = n • f.hom x by exact h
      rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]
    -- left component via the coordinate formula of res₁
    have hL : Pi.π (fun b : Fin 2 → ι₁ =>
        (G₁G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b
        (res₁ G (K₂G.d 0 1 a)) =
        (G₁G).map (eqToHom (hb₁ b).symm).op
          ((D.chartUnit G).app (op (Wb b))
            ((G₂G).map
              ((WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b)).op)
              (Pi.π (fun a : Fin 2 → ι₂ =>
                (G₂G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
                (τ ∘ b) (K₂G.d 0 1 a)))) := by
      dsimp only [res₁]
      change (Pi.lift (fun b : Fin 2 → ι₁ =>
        let f₂b : WithTerminal.incl.obj (p₂.obj (Wb b)) ⟶
            ∏ᶜ fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j))) :=
          WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b)
        Pi.π (fun a : Fin 2 → ι₂ =>
          (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
          (τ ∘ b)
        ≫ (G₂ G).map f₂b.op
        ≫ (D.chartUnit G).app (op (Wb b))
        ≫ (G₁ G).map (eqToHom (hb₁ b).symm).op) ≫
          Pi.π (fun b : Fin 2 → ι₁ =>
            (G₁G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b)
          (K₂G.d 0 1 a) = _
      erw [Pi.lift_comp_π]
      rfl
    -- expand the source differential at τ ∘ b
    let srcb : Fin 2 → ι₂ := τ ∘ b
    have hsrc := ConcreteCategory.congr_hom
      (TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π U₂' G₂G 0 srcb) a
    rw [Fin.sum_univ_two] at hsrc
    have hsrc' : Pi.π (fun a : Fin 2 → ι₂ =>
        (G₂G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j)))) srcb
          (K₂G.d 0 1 a) =
        G₂G.map (Pi.lift fun x : Fin 1 =>
            Pi.π (fun j : Fin 2 => U₂' (srcb j)) (Fin.succAbove 0 x)).op
            (Pi.π (fun a : Fin 1 → ι₂ =>
              (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
              (srcb ∘ Fin.succAbove 0) a) -
          G₂G.map (Pi.lift fun x : Fin 1 =>
            Pi.π (fun j : Fin 2 => U₂' (srcb j)) (Fin.succAbove 1 x)).op
            (Pi.π (fun a : Fin 1 → ι₂ =>
              (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
              (srcb ∘ Fin.succAbove 1) a) := by
      have hL : Pi.π (fun a : Fin 2 → ι₂ =>
          (G₂G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j)))) srcb
            (K₂G.d 0 1 a) =
          (ConcreteCategory.hom
            (K₂G.d 0 1 ≫ Pi.π (fun a : Fin 2 → ι₂ =>
              (G₂G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j)))) srcb)) a :=
        (ConcreteCategory.comp_apply _ _ _).symm
      have hR : (ConcreteCategory.hom
          (((-1 : ℤ) ^ ((0 : Fin 2) : ℕ) •
              (Pi.π (fun a : Fin 1 → ι₂ =>
                  (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
                  (srcb ∘ Fin.succAbove 0) ≫
                G₂G.map (Pi.lift fun x : Fin 1 =>
                  Pi.π (fun j : Fin 2 => U₂' (srcb j)) (Fin.succAbove 0 x)).op)) +
            ((-1 : ℤ) ^ ((1 : Fin 2) : ℕ) •
              (Pi.π (fun a : Fin 1 → ι₂ =>
                  (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
                  (srcb ∘ Fin.succAbove 1) ≫
                G₂G.map (Pi.lift fun x : Fin 1 =>
                  Pi.π (fun j : Fin 2 => U₂' (srcb j)) (Fin.succAbove 1 x)).op)))) a =
          G₂G.map (Pi.lift fun x : Fin 1 =>
              Pi.π (fun j : Fin 2 => U₂' (srcb j)) (Fin.succAbove 0 x)).op
              (Pi.π (fun a : Fin 1 → ι₂ =>
                (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
                (srcb ∘ Fin.succAbove 0) a) -
            G₂G.map (Pi.lift fun x : Fin 1 =>
              Pi.π (fun j : Fin 2 => U₂' (srcb j)) (Fin.succAbove 1 x)).op
              (Pi.π (fun a : Fin 1 → ι₂ =>
                (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
                (srcb ∘ Fin.succAbove 1) a) := by
        erw [AddCommGrpCat.hom_add_apply, hz, hz]
        erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
          sub_eq_add_neg]
      exact hL.trans (hsrc.trans hR)
    -- expand the target differential at b
    have htgt := ConcreteCategory.congr_hom
      (TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π W₁' G₁G 0 b) (res₀ G a)
    rw [Fin.sum_univ_two] at htgt
    have htgt' : Pi.π (fun b : Fin 2 → ι₁ =>
        (G₁G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b
          (K₁G.d 0 1 (res₀ G a)) =
        G₁G.map (Pi.lift fun x : Fin 1 =>
            Pi.π (fun j : Fin 2 => W₁' (b j)) (Fin.succAbove 0 x)).op
            (Pi.π (fun a : Fin 1 → ι₁ =>
              (G₁G).obj (op (∏ᶜ fun j : Fin 1 => W₁' (a j))))
              (b ∘ Fin.succAbove 0) (res₀ G a)) -
          G₁G.map (Pi.lift fun x : Fin 1 =>
            Pi.π (fun j : Fin 2 => W₁' (b j)) (Fin.succAbove 1 x)).op
            (Pi.π (fun a : Fin 1 → ι₁ =>
              (G₁G).obj (op (∏ᶜ fun j : Fin 1 => W₁' (a j))))
              (b ∘ Fin.succAbove 1) (res₀ G a)) := by
      have hL : Pi.π (fun b : Fin 2 → ι₁ =>
          (G₁G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b
            (K₁G.d 0 1 (res₀ G a)) =
          (ConcreteCategory.hom
            (K₁G.d 0 1 ≫ Pi.π (fun b : Fin 2 → ι₁ =>
              (G₁G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b)) (res₀ G a) :=
        (ConcreteCategory.comp_apply _ _ _).symm
      have hR : (ConcreteCategory.hom
          (((-1 : ℤ) ^ ((0 : Fin 2) : ℕ) •
              (Pi.π (fun a : Fin 1 → ι₁ =>
                  (G₁G).obj (op (∏ᶜ fun j : Fin 1 => W₁' (a j))))
                  (b ∘ Fin.succAbove 0) ≫
                G₁G.map (Pi.lift fun x : Fin 1 =>
                  Pi.π (fun j : Fin 2 => W₁' (b j)) (Fin.succAbove 0 x)).op)) +
            ((-1 : ℤ) ^ ((1 : Fin 2) : ℕ) •
              (Pi.π (fun a : Fin 1 → ι₁ =>
                  (G₁G).obj (op (∏ᶜ fun j : Fin 1 => W₁' (a j))))
                  (b ∘ Fin.succAbove 1) ≫
                G₁G.map (Pi.lift fun x : Fin 1 =>
                  Pi.π (fun j : Fin 2 => W₁' (b j)) (Fin.succAbove 1 x)).op))))
          (res₀ G a) =
          G₁G.map (Pi.lift fun x : Fin 1 =>
              Pi.π (fun j : Fin 2 => W₁' (b j)) (Fin.succAbove 0 x)).op
              (Pi.π (fun a : Fin 1 → ι₁ =>
                (G₁G).obj (op (∏ᶜ fun j : Fin 1 => W₁' (a j))))
                (b ∘ Fin.succAbove 0) (res₀ G a)) -
            G₁G.map (Pi.lift fun x : Fin 1 =>
              Pi.π (fun j : Fin 2 => W₁' (b j)) (Fin.succAbove 1 x)).op
              (Pi.π (fun a : Fin 1 → ι₁ =>
                (G₁G).obj (op (∏ᶜ fun j : Fin 1 => W₁' (a j))))
                (b ∘ Fin.succAbove 1) (res₀ G a)) := by
        erw [AddCommGrpCat.hom_add_apply, hz, hz]
        erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
          sub_eq_add_neg]
      exact hL.trans (htgt.trans hR)
    let f1b : (∏ᶜ fun j : Fin 2 => W₁' (b j)) ⟶
        WithTerminal.of (p₁.obj (Wb b)) := eqToHom (hb₁ b).symm
    let f2b : WithTerminal.incl.obj (p₂.obj (Wb b)) ⟶
        ∏ᶜ fun j : Fin 2 => WithTerminal.incl.obj (U₂ (τ (b j))) :=
      WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b)
    let xsrc : (m : Fin 2) → (G₂G).obj
        (op (∏ᶜ fun x : Fin 1 => U₂' ((srcb ∘ m.succAbove) x))) :=
      fun m => Pi.π (fun a : Fin 1 → ι₂ =>
        (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
        (srcb ∘ m.succAbove) a
    let lsrc : (m : Fin 2) →
        (∏ᶜ fun j : Fin 2 => U₂' (srcb j)) ⟶
          ∏ᶜ fun x : Fin 1 => U₂' ((srcb ∘ m.succAbove) x) :=
      fun m => Pi.lift fun x : Fin 1 =>
        Pi.π (fun j : Fin 2 => U₂' (srcb j)) (m.succAbove x)
    let xW : (m : Fin 2) → (G₁G).obj
        (op (∏ᶜ fun x : Fin 1 => W₁' ((b ∘ m.succAbove) x))) :=
      fun m => Pi.π (fun a : Fin 1 → ι₁ =>
        (G₁G).obj (op (∏ᶜ fun j : Fin 1 => W₁' (a j))))
        (b ∘ m.succAbove) (res₀ G a)
    let lW : (m : Fin 2) →
        (∏ᶜ fun j : Fin 2 => W₁' (b j)) ⟶
          ∏ᶜ fun x : Fin 1 => W₁' ((b ∘ m.succAbove) x) :=
      fun m => Pi.lift fun x : Fin 1 =>
        Pi.π (fun j : Fin 2 => W₁' (b j)) (m.succAbove x)
    have hsrc'' : Pi.π (fun a : Fin 2 → ι₂ =>
        (G₂G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j)))) srcb
          (K₂G.d 0 1 a) =
        G₂G.map (lsrc 0).op (xsrc 0) - G₂G.map (lsrc 1).op (xsrc 1) :=
      hsrc'
    have htgt'' : Pi.π (fun b : Fin 2 → ι₁ =>
        (G₁G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b
          (K₁G.d 0 1 (res₀ G a)) =
        G₁G.map (lW 0).op (xW 0) - G₁G.map (lW 1).op (xW 1) :=
      htgt'
    have hres0_h (m : Fin 2) :
        xW m = (G₁G).map
          ((productUniqueIso
            (fun x : Fin 1 => W₁' ((b ∘ m.succAbove) x))).hom.op)
          ((D.chartUnit G).app (op (W (b (m.succAbove default))))
            ((G₂G).map
              ((WithTerminal.incl.map (t (b (m.succAbove default))) ≫
                (productUniqueIso (fun j : Fin 1 =>
                  WithTerminal.incl.obj (U₂ (τ ((b ∘ m.succAbove) j))))).inv).op)
              (Pi.π (fun a : Fin 1 → ι₂ =>
                (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
                (fun j : Fin 1 => τ ((b ∘ m.succAbove) j)) a))) := by
      simpa only [xW, G₁G, G₂G, Function.comp_apply] using
        hres0formula G a (b ∘ m.succAbove)
    have hπ_full (m : Fin 2) :
        ∃ (m' : Wb b ⟶ W (b (m.succAbove default))),
          (Pi.π (fun j : Fin 2 => W₁' (b j)) (m.succAbove default) =
            f1b ≫ WithTerminal.incl.map (p₁.map m')) ∧
          (f2b ≫ Pi.π (fun j : Fin 2 => U₂' (srcb j)) (m.succAbove default) =
            WithTerminal.incl.map (p₂.map m' ≫ t (b (m.succAbove default)))) := by
      fin_cases m
      · refine ⟨m₁ b, ?_, ?_⟩
        · have h1 := hm₁ b
          have h2 := congrArg (fun f => eqToHom (hb₁ b).symm ≫ f) h1
          have h2' : Pi.π (fun j : Fin 2 =>
                WithTerminal.incl.obj ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (W (b j)))) 1 =
              eqToHom (hb₁ b).symm ≫
                WithTerminal.incl.map ((inverseImageSquareCategory X₁ X₂ c).2.1.map (m₁ b)) := by
            simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp, Category.comp_id] using h2.symm
          dsimp only [f1b, W₁', W₁, p₁, B, Function.comp] at h2' ⊢
          exact h2'
        · have h1 := ht₁ b
          dsimp only [f2b, srcb, U₂', p₂, B, Function.comp] at h1 ⊢
          rw [Category.assoc]
          exact h1
      · refine ⟨m₀ b, ?_, ?_⟩
        · have h1 := hm₀ b
          have h2 := congrArg (fun f => eqToHom (hb₁ b).symm ≫ f) h1
          have h2' : Pi.π (fun j : Fin 2 =>
                WithTerminal.incl.obj ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (W (b j)))) 0 =
              eqToHom (hb₁ b).symm ≫
                WithTerminal.incl.map ((inverseImageSquareCategory X₁ X₂ c).2.1.map (m₀ b)) := by
            simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp, Category.comp_id] using h2.symm
          dsimp only [f1b, W₁', W₁, p₁, B, Function.comp] at h2' ⊢
          exact h2'
        · have h1 := ht₀ b
          dsimp only [f2b, srcb, U₂', p₂, B, Function.comp] at h1 ⊢
          rw [Category.assoc]
          exact h1
    choose mproj hmprojW hmprojT using hπ_full
    have hbase (m : Fin 2) :
        f2b ≫ lsrc m =
          WithTerminal.incl.map
              (p₂.map (mproj m) ≫
                t (b (m.succAbove default))) ≫
            (productUniqueIso (fun x : Fin 1 =>
              U₂' ((srcb ∘ m.succAbove) x))).inv := by
      refine Pi.hom_ext _ _ fun x : Fin 1 => ?_
      rw [show x = default from Subsingleton.elim x default]
      rw [Category.assoc, Pi.lift_comp_π]
      rw [hmprojT m]
      have hprodIdGen :
          (productUniqueIso (fun x : Fin 1 =>
            U₂' ((srcb ∘ m.succAbove) x))).inv ≫
              Pi.π (fun x : Fin 1 => U₂' ((srcb ∘ m.succAbove) x)) default =
            𝟙 (U₂' ((srcb ∘ m.succAbove) default)) := by
        rw [← productUniqueIso_hom]
        exact Iso.inv_hom_id _
      rw [Category.assoc, hprodIdGen]
      exact (Category.comp_id _).symm
    have hterm (m : Fin 2) :
        (G₁G).map f1b.op
          ((D.chartUnit G).app (op (Wb b))
            ((G₂G).map f2b.op ((G₂G).map (lsrc m).op (xsrc m)))) =
        (G₁G).map (lW m).op (xW m) := by
      have hmap : (G₂G).map f2b.op ((G₂G).map (lsrc m).op (xsrc m)) =
          (G₂G).map (f2b ≫ lsrc m).op (xsrc m) := by
        rw [← ConcreteCategory.comp_apply]
        rw [← Functor.map_comp, ← op_comp]
      rw [hmap, hbase m, hres0_h m]
      have comp_apply_gen : ∀ {A B C : AddCommGrpCat.{u + 1}}
          (f : A ⟶ B) (g : B ⟶ C) {y : A},
          (ConcreteCategory.hom g) ((ConcreteCategory.hom f) y) =
            (ConcreteCategory.hom (f ≫ g)) y := by
        intro A B C f g y
        exact (ConcreteCategory.comp_apply f g y).symm
      erw [comp_apply_gen (f := (G₁G).map ((productUniqueIso (fun x : Fin 1 =>
          W₁' ((b ∘ m.succAbove) x))).hom.op)) (g := (G₁G).map (lW m).op)]
      erw [← Functor.map_comp, ← op_comp]
      have hproj : lW m ≫
          (productUniqueIso
            (fun x : Fin 1 => W₁' ((b ∘ m.succAbove) x))).hom =
          Pi.π (fun j : Fin 2 => W₁' (b j)) (m.succAbove default) := by
        rw [productUniqueIso_hom, Pi.lift_comp_π]
      erw [hproj, hmprojW m]
      erw [show WithTerminal.incl.map
          (p₂.map (mproj m) ≫ t (b (m.succAbove default))) =
            WithTerminal.incl.map (p₂.map (mproj m)) ≫
              WithTerminal.incl.map (t (b (m.succAbove default))) from
        Functor.map_comp _ _ _]
      -- naturality of the chart unit along `mproj m`
      have hxsrc : xsrc m =
          Pi.π (fun a : Fin 1 → ι₂ =>
            (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
            (fun j : Fin 1 => τ ((b ∘ m.succAbove) j)) a := by
        dsimp only [xsrc, srcb, Function.comp]
        rfl
      erw [hxsrc]
      erw [show (G₁G).map (f1b ≫ WithTerminal.incl.map (p₁.map (mproj m))).op =
          (G₁G).map (WithTerminal.incl.map (p₁.map (mproj m))).op ≫
            (G₁G).map f1b.op from by
        rw [op_comp, Functor.map_comp]]
      erw [ConcreteCategory.comp_apply]
      let z : G.obj.obj (op (p₂.obj (W (b (m.succAbove default))))) :=
        (G₂G).map (WithTerminal.incl.map (t (b (m.succAbove default))) ≫
          (productUniqueIso (fun j : Fin 1 =>
            WithTerminal.incl.obj (U₂ (τ ((b ∘ m.succAbove) j))))).inv).op
          (Pi.π (fun a : Fin 1 → ι₂ =>
            (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
            (fun j : Fin 1 => τ ((b ∘ m.succAbove) j)) a)
      have hnat := (D.chartUnit G).naturality ((mproj m).op)
      have hnatElem := congrArg (fun f => (ConcreteCategory.hom f) z) hnat
      have hnatElem' : (ConcreteCategory.hom
            ((cInv.obj G).obj.map (p₁.map (mproj m)).op))
            ((ConcreteCategory.hom ((D.chartUnit G).app
              (op (W (b (m.succAbove default)))))) z) =
          (ConcreteCategory.hom ((D.chartUnit G).app (op (Wb b))))
            ((ConcreteCategory.hom (G.obj.map (p₂.map (mproj m)).op)) z) := by
        dsimp only [p₁, p₂, B, D, cInv, srcb] at hnatElem ⊢
        simp only [NatTrans.comp_app, Functor.comp_map, Functor.comp_obj,
          Functor.op_obj, Functor.op_map, Quiver.Hom.unop_op, ConcreteCategory.comp_apply]
        exact hnatElem.symm
      have hGmap : (G₂G).map (WithTerminal.incl.map (p₂.map (mproj m))).op =
          (G.obj).map (p₂.map (mproj m)).op := by
        dsimp only [G₂G, G₂, HodgeAtoms.siteCechPresheaf]
        rfl
      -- rewrite both sides using naturality and functoriality
      have hcomp2 : (G₂G).map
          (WithTerminal.incl.map (p₂.map (mproj m)) ≫
            WithTerminal.incl.map (t (b (m.succAbove default))) ≫
            (productUniqueIso (fun j : Fin 1 =>
              WithTerminal.incl.obj (U₂ (τ ((b ∘ m.succAbove) j))))).inv).op
          (Pi.π (fun a : Fin 1 → ι₂ =>
            (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
            (fun j : Fin 1 => τ ((b ∘ m.succAbove) j)) a) =
          (G.obj).map (p₂.map (mproj m)).op z := by
        rw [show (WithTerminal.incl.map (p₂.map (mproj m)) ≫
            WithTerminal.incl.map (t (b (m.succAbove default))) ≫
            (productUniqueIso (fun j : Fin 1 =>
              WithTerminal.incl.obj (U₂ (τ ((b ∘ m.succAbove) j))))).inv).op =
            (WithTerminal.incl.map (t (b (m.succAbove default))) ≫
              (productUniqueIso (fun j : Fin 1 =>
                WithTerminal.incl.obj (U₂ (τ ((b ∘ m.succAbove) j))))).inv).op ≫
              (WithTerminal.incl.map (p₂.map (mproj m))).op from by
          rw [op_comp, op_comp, Category.assoc]]
        rw [Functor.map_comp, hGmap]
        rfl
      have hGmap1 : (G₁G).map (WithTerminal.incl.map (p₁.map (mproj m))).op =
          ((cInv.obj G).obj).map (p₁.map (mproj m)).op := by
        dsimp only [G₁G, G₁, HodgeAtoms.siteCechPresheaf]
        rfl
      have hcomp2' : (G₂G).map
          ((WithTerminal.incl.map (p₂.map (mproj m)) ≫
            WithTerminal.incl.map (t (b (m.succAbove default)))) ≫
            (productUniqueIso (fun j : Fin 1 =>
              WithTerminal.incl.obj (U₂ (τ ((b ∘ m.succAbove) j))))).inv).op
          (Pi.π (fun a : Fin 1 → ι₂ =>
            (G₂G).obj (op (∏ᶜ fun j : Fin 1 => U₂' (a j))))
            (fun j : Fin 1 => τ ((b ∘ m.succAbove) j)) a) =
          (G.obj).map (p₂.map (mproj m)).op z := by
        simpa only [Category.assoc] using hcomp2
      dsimp only [z] at hnatElem' hcomp2' ⊢
      erw [hGmap1, hnatElem', hcomp2']
    -- conclude the differential identity
    have hL2 : Pi.π (fun b : Fin 2 → ι₁ =>
        (G₁G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b
          (res₁ G (K₂G.d 0 1 a)) =
        (G₁G).map f1b.op
          ((D.chartUnit G).app (op (Wb b))
            ((G₂G).map f2b.op
              (Pi.π (fun a : Fin 2 → ι₂ =>
                (G₂G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
                (τ ∘ b) (K₂G.d 0 1 a)))) := by
      simpa only [f1b, f2b, srcb] using hL
    have hsub : (G₂G).map f2b.op
        (Pi.π (fun a : Fin 2 → ι₂ =>
          (G₂G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
          (τ ∘ b) (K₂G.d 0 1 a)) =
        (G₂G).map f2b.op ((G₂G).map (lsrc 0).op (xsrc 0)) -
          (G₂G).map f2b.op ((G₂G).map (lsrc 1).op (xsrc 1)) := by
      rw [hsrc'']
      exact map_sub (ConcreteCategory.hom ((G₂G).map f2b.op)) _ _
    rw [hL2, htgt'']
    change (G₁G).map f1b.op
      ((D.chartUnit G).app (op (Wb b))
        ((G₂G).map f2b.op
          (Pi.π (fun a : Fin 2 → ι₂ =>
            (G₂G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
            srcb (K₂G.d 0 1 a)))) =
      G₁G.map (lW 0).op (xW 0) - G₁G.map (lW 1).op (xW 1)
    rw [hsrc'']
    have hsub_gen : ∀ {A B : AddCommGrpCat.{u + 1}} (f : A ⟶ B) (x y : A),
        (ConcreteCategory.hom f) (x - y) =
          (ConcreteCategory.hom f) x - (ConcreteCategory.hom f) y := by
      intro A B f x y
      exact map_sub (ConcreteCategory.hom f) x y
    erw [hsub_gen]
    erw [hsub_gen]
    erw [hsub_gen]
    erw [hterm 0, hterm 1]
  · intro G G' α z
    have pi_elem_ext {β : Type v₁} (F : β → AddCommGrpCat.{u + 1})
        {x y : ↑(∏ᶜ F)} (h : ∀ b, Pi.π F b x = Pi.π F b y) : x = y := by
      apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
      refine Pi.hom_ext _ _ fun b => ?_
      apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
      rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
        AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
        AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h]
    apply pi_elem_ext (fun b : Fin 2 → ι₁ =>
      (G₁ G').obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j))))
    intro b
    let θ := HodgeAtoms.siteCechPresheaf.map (cInv.map α)
    let αₚ := HodgeAtoms.siteCechPresheaf.map α
    let productU2 : WithTerminal (Charts X₂) :=
      ∏ᶜ fun j : Fin 2 => U₂' (τ (b j))
    let productW1 : WithTerminal (Charts X₁) :=
      ∏ᶜ fun j : Fin 2 => W₁' (b j)
    let f1b : productW1 ⟶ WithTerminal.of (p₁.obj (Wb b)) :=
      eqToHom (hb₁ b).symm
    let f2b : WithTerminal.incl.obj (p₂.obj (Wb b)) ⟶ productU2 :=
      WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b)
    let y2 : (G₂ G).obj (op (WithTerminal.incl.obj (p₂.obj (Wb b)))) :=
      (G₂ G).map f2b.op
        (Pi.π (fun a : Fin 2 → ι₂ =>
          (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
          (τ ∘ b) z)
    have hsiteα (U : Charts X₂) :
        αₚ.app (op (WithTerminal.incl.obj U)) = α.hom.app (op U) := rfl
    have hsiteθ (U : Charts X₁) :
        θ.app (op (WithTerminal.incl.obj U)) =
          (cInv.map α).hom.app (op U) := rfl
    -- the left component by the coordinate formula for `res₁`
    have hL : Pi.π (fun b : Fin 2 → ι₁ =>
        (G₁ G').obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b
          (res₁ G' (((cechComplexFunctor U₂').map αₚ).f 1 z)) =
        (G₁ G').map f1b.op
          ((D.chartUnit G').app (op (Wb b))
            ((G₂ G').map f2b.op
              (Pi.π (fun a : Fin 2 → ι₂ =>
                (G₂ G').obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
                (τ ∘ b) (((cechComplexFunctor U₂').map αₚ).f 1 z)))) := by
      simpa only [f1b, f2b, αₚ] using
        hres1formula G' (((cechComplexFunctor U₂').map αₚ).f 1 z) b
    -- the source component of the mapped cochain
    have hαπ : Pi.π (fun a : Fin 2 → ι₂ =>
        (G₂ G').obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
        (τ ∘ b) (((cechComplexFunctor U₂').map αₚ).f 1 z) =
        αₚ.app (op productU2)
          (Pi.π (fun a : Fin 2 → ι₂ =>
            (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
            (τ ∘ b) z) := by
      have h := ConcreteCategory.congr_hom
        (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U₂' (G₂ G) αₚ 1
          (τ ∘ b)) z
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
      dsimp only [ConcreteCategory.hom, αₚ, productU2, G₂, Function.comp] at h ⊢
      exact h
    -- naturality of `siteCechPresheaf.map α` on the target cover square
    have hαelem : (G₂ G').map f2b.op
        (αₚ.app (op productU2)
          (Pi.π (fun a : Fin 2 → ι₂ =>
            (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
            (τ ∘ b) z)) =
        α.hom.app (op (p₂.obj (Wb b))) y2 := by
      have hnat := αₚ.naturality f2b.op
      have helem := congrArg (fun f =>
        (ConcreteCategory.hom f)
          (Pi.π (fun a : Fin 2 → ι₂ =>
            (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
            (τ ∘ b) z)) hnat
      have hA : (G₂ G').map f2b.op
          (αₚ.app (op productU2)
            (Pi.π (fun a : Fin 2 → ι₂ =>
              (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
              (τ ∘ b) z)) =
          αₚ.app (op (WithTerminal.incl.obj (p₂.obj (Wb b)))) y2 := by
        simpa only [ConcreteCategory.comp_apply, NatTrans.comp_app, Functor.comp_map,
          Functor.op_map, Quiver.Hom.unop_op, y2, f2b] using helem.symm
      rwa [hsiteα] at hA
    -- naturality of the chart unit for `α`
    have hcuElem : (ConcreteCategory.hom ((D.chartUnit G').app (op (Wb b))))
        (α.hom.app (op (p₂.obj (Wb b))) y2) =
        (ConcreteCategory.hom
          (((etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.map α).hom.app
            (op (p₁.obj (Wb b)))))
          ((ConcreteCategory.hom ((D.chartUnit G).app (op (Wb b)))) y2) := by
      have hnat := D.chartUnit_natural G G' α
      have hcomp := congrArg (fun η => η.app (op (Wb b))) hnat
      have helem := congrArg (fun f => f y2) hcomp
      simp only [Functor.whiskeringLeft_obj_obj, Functor.whiskeringLeft_obj_map,
        Functor.whiskerLeft_app, Functor.whiskerLeft, Functor.comp_map,
        Functor.op_map, Quiver.Hom.unop_op, Functor.comp_obj] at helem
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at helem
      have h1 : ((sheafToPresheaf (Et X₂) AddCommGrpCat.{u + 1}).map α).app
          ((inverseImageSquareCategory X₁ X₂ c).snd.2.op.obj (op (Wb b))) =
          α.hom.app (op (p₂.obj (Wb b))) := by
        dsimp only [p₂, B, Functor.op_obj]
        rfl
      have h2 : ((sheafToPresheaf (Et X₁) AddCommGrpCat.{u + 1}).map
            (D.inverseImage.map α)).app
          ((inverseImageSquareCategory X₁ X₂ c).snd.1.op.obj (op (Wb b))) =
          (cInv.map α).hom.app (op (p₁.obj (Wb b))) := by
        dsimp only [p₁, B, cInv, D, Functor.op_obj]
        rfl
      rw [h1, h2] at helem
      exact helem
    -- the right component by the coordinate formula for `res₁ G`
    have hR : Pi.π (fun b : Fin 2 → ι₁ =>
        (G₁ G').obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b
          (((cechComplexFunctor W₁').map θ).f 1 (res₁ G z)) =
        (G₁ G').map f1b.op
          ((cInv.map α).hom.app (op (p₁.obj (Wb b)))
            ((D.chartUnit G).app (op (Wb b)) y2)) := by
      have hmap := ConcreteCategory.congr_hom
        (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π W₁' (G₁ G) θ 1 b)
        (res₁ G z)
      have hmap' : Pi.π (fun b : Fin 2 → ι₁ =>
          (G₁ G').obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b
            (((cechComplexFunctor W₁').map θ).f 1 (res₁ G z)) =
          θ.app (op productW1)
            (Pi.π (fun b : Fin 2 → ι₁ =>
              (G₁ G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b (res₁ G z)) := by
        erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hmap
        dsimp only [ConcreteCategory.hom, θ, productW1, G₁] at hmap ⊢
        exact hmap
      rw [hmap']
      have hres := hres1formula G z b
      have hres' : Pi.π (fun b : Fin 2 → ι₁ =>
          (G₁ G).obj (op (∏ᶜ fun j : Fin 2 => W₁' (b j)))) b (res₁ G z) =
          (G₁ G).map f1b.op
            ((D.chartUnit G).app (op (Wb b))
              ((G₂ G).map f2b.op
                (Pi.π (fun a : Fin 2 → ι₂ =>
                  (G₂ G).obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
                  (τ ∘ b) z))) := by
        simpa only [f1b, f2b] using hres
      rw [hres']
      have hnat := θ.naturality f1b.op
      have helem := congrArg (fun f =>
        (ConcreteCategory.hom f)
          ((D.chartUnit G).app (op (Wb b)) y2)) hnat
      -- move `θ` past the map `f1b.op`
      have helem' : θ.app (op productW1)
          ((G₁ G).map f1b.op
            ((D.chartUnit G).app (op (Wb b)) y2)) =
          (G₁ G').map f1b.op
            ((cInv.map α).hom.app (op (p₁.obj (Wb b)))
              ((D.chartUnit G).app (op (Wb b)) y2)) := by
        have h0 := helem
        erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h0
        dsimp only [ConcreteCategory.hom, θ, f1b, G₁] at h0 ⊢
        exact h0
      exact helem'
    rw [hL, hR]
    -- combine the naturality equations pointwise
    have hinner : (D.chartUnit G').app (op (Wb b))
        ((G₂ G').map f2b.op
          (Pi.π (fun a : Fin 2 → ι₂ =>
            (G₂ G').obj (op (∏ᶜ fun j : Fin 2 => U₂' (a j))))
            (τ ∘ b) (((cechComplexFunctor U₂').map αₚ).f 1 z))) =
        (cInv.map α).hom.app (op (p₁.obj (Wb b)))
          ((D.chartUnit G).app (op (Wb b)) y2) := by
      rw [hαπ]
      rw [hαelem]
      exact hcuElem
    rw [hinner]

end HodgeAtoms.Stack

