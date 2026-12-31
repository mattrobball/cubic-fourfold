module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.isom_translate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.isom_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.isom_cover
import Mathlib.AlgebraicGeometry.EffectiveEpi
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# A commutative group acts on the scheme of isomorphisms of two objects of `[P/G]`

When `P` is terminal, the isomorphisms between two objects of `[P/G]` can be translated by points
of the commutative group `G`, and a scheme representing them is an fppf `G`-torsor.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}} {G P : Over S} [GrpObj G] [IsCommMonObj G] [ModObj G P]

/-- A morphism of `[P/G]`, translated by a point of the commutative group `G` over the base, is
again a morphism, when the structure map of `P` is an isomorphism. -/
@[blueprint "quotient_stack_hom_exists_translate"]
theorem quotientStackHom_exists_translate [IsIso P.hom] {T : Over S}
    {x y : QuotientStackObj G P T} (u : x ⟶ y) (g : T ⟶ G) :
    letI := y.act
    ∃ v : x ⟶ y, v.u = (x.π ≫ g) • u.u := by
  letI := x.act
  letI := y.act
  have hxy : IsModHom G u.u := u.equivariant
  have huiso : IsIso u.u := u.isIso
  have hxπ : ∀ {W : Over S} (a : W ⟶ G) (e : W ⟶ x.E), (a • e) ≫ x.π = e ≫ x.π := by
    intro W a e
    rw [Hom.smul_def, Category.assoc, x.isTorsor.actOver, lift_snd_assoc]
  have hyπ : ∀ {W : Over S} (a : W ⟶ G) (e : W ⟶ y.E), (a • e) ≫ y.π = e ≫ y.π := by
    intro W a e
    rw [Hom.smul_def, Category.assoc, y.isTorsor.actOver, lift_snd_assoc]
  have hinvequiv : ∀ {W : Over S} (a : W ⟶ G) (e : W ⟶ y.E),
      (a • e) ≫ inv u.u = a • (e ≫ inv u.u) := by
    intro W a e
    rw [← cancel_mono u.u]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [IsModHom.map_smul u.u, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hterm : ∀ {W : Over S} (a b : W ⟶ P), a = b := by
    intro W a b
    apply Over.OverMorphism.ext
    rw [← cancel_mono P.hom, Over.w a, Over.w b]
  set v : x.E ⟶ y.E := (x.π ≫ g) • u.u with hv
  set w : y.E ⟶ x.E := (y.π ≫ g)⁻¹ • inv u.u with hw
  have hvπ : v ≫ y.π = x.π := by rw [hv, hyπ, u.overT]
  have hwπ : w ≫ x.π = y.π := by
    rw [hw, hxπ, IsIso.inv_comp_eq, u.overT]
  have hvw : v ≫ w = 𝟙 x.E := by
    have h1 : v ≫ (y.π ≫ g) = x.π ≫ g := by rw [← Category.assoc, hvπ]
    have h2 : v ≫ inv u.u = (x.π ≫ g) • 𝟙 x.E := by
      rw [hv, hinvequiv, IsIso.hom_inv_id]
    rw [hw, ModObj.comp_smul, GrpObj.comp_inv, h1, h2, inv_smul_smul]
  have hwv : w ≫ v = 𝟙 y.E := by
    have h1 : w ≫ (x.π ≫ g) = y.π ≫ g := by rw [← Category.assoc, hwπ]
    have h2 : w ≫ u.u = (y.π ≫ g)⁻¹ • 𝟙 y.E := by
      rw [hw, IsModHom.map_smul u.u, IsIso.inv_hom_id]
    rw [hv, ModObj.comp_smul, h1, h2, smul_inv_smul]
  refine ⟨⟨v, hvπ, ⟨⟨w, hvw, hwv⟩⟩, ⟨?_⟩, hterm _ _⟩, rfl⟩
  have key : ∀ {W : Over S} (a : W ⟶ G) (e : W ⟶ x.E), (a • e) ≫ v = a • (e ≫ v) := by
    intro W a e
    rw [hv, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc, hxπ, IsModHom.map_smul u.u,
      Category.assoc, smul_comm]
  have h := key (fst G x.E) (snd G x.E)
  have h₁ : (fst G x.E) • (snd G x.E) = γ[G, x.E] := by
    rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
  have h₂ : (fst G x.E) • (snd G x.E ≫ v) = (G ◁ v) ≫ γ[G, y.E] := by
    rw [Hom.smul_def]
    congr 1
  rwa [h₁, h₂] at h

/-- Two morphisms between the same two objects of `[P/G]` differ by the translation by exactly one
point of `G` over the base. -/
@[blueprint "quotient_stack_hom_existsUnique_translate"]
theorem quotientStackHom_existsUnique_translate {T : Over S} {x y : QuotientStackObj G P T}
    (u u' : x ⟶ y) :
    letI := y.act
    ∃! g : T ⟶ G, (x.π ≫ g) • u.u = u'.u := by
  letI := x.act
  letI := y.act
  have := x.isTorsor
  have := y.isTorsor
  have hxy : IsModHom G u.u := u.equivariant
  have hxy' : IsModHom G u'.u := u'.equivariant
  have hover : u.u ≫ y.π = u'.u ≫ y.π := by rw [u.overT, u'.overT]
  obtain ⟨m, hm, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) y.π u.u u'.u hover
  have hyπ : ∀ {W : Over S} (b : W ⟶ G) (e : W ⟶ y.E), (b • e) ≫ y.π = e ≫ y.π := by
    intro W b e
    rw [Hom.smul_def, Category.assoc, y.isTorsor.actOver, lift_snd_assoc]
  have hcomm : ∀ {W : Over S} (b c : W ⟶ G) (e : W ⟶ y.E), b • c • e = c • b • e := by
    intro W b c e
    rw [smul_smul, smul_smul, mul_comm]
  have hinv : ∀ (W : Over S) (l₁ l₂ : W ⟶ x.E), l₁ ≫ x.π = l₂ ≫ x.π → l₁ ≫ m = l₂ ≫ m := by
    intro W l₁ l₂ hl
    obtain ⟨a, ha, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) x.π l₁ l₂ hl
    have h1 : (l₁ ≫ m) • (l₁ ≫ u.u) = l₁ ≫ u'.u := by rw [← ModObj.comp_smul, hm]
    have h2 : (l₂ ≫ m) • (l₂ ≫ u.u) = l₂ ≫ u'.u := by rw [← ModObj.comp_smul, hm]
    have hu : l₂ ≫ u.u = a • (l₁ ≫ u.u) := by rw [← ha]; exact IsModHom.map_smul u.u a l₁
    have hu' : l₂ ≫ u'.u = a • (l₁ ≫ u'.u) := by rw [← ha]; exact IsModHom.map_smul u'.u a l₁
    rw [hu, hu'] at h2
    have h1' : (l₁ ≫ m) • (a • (l₁ ≫ u.u)) = a • (l₁ ≫ u'.u) := by rw [hcomm, h1]
    have hbase : (a • (l₁ ≫ u.u)) ≫ y.π = (a • (l₁ ≫ u'.u)) ≫ y.π := by
      rw [hyπ, hyπ, Category.assoc, Category.assoc, hover]
    obtain ⟨c, -, huniq⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) y.π (a • (l₁ ≫ u.u))
      (a • (l₁ ≫ u'.u)) hbase
    exact (huniq (l₁ ≫ m) h1').trans (huniq (l₂ ≫ m) h2).symm
  obtain ⟨g, hg⟩ := fppfTorsor_exists_factor (G := G) x.π m hinv
  refine ⟨g, ?_, fun g' hg' => ?_⟩
  · change (x.π ≫ g) • u.u = u'.u
    rw [hg]; exact hm
  obtain ⟨c, -, huniq⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) y.π u.u u'.u hover
  have h : x.π ≫ g' = x.π ≫ g := by
    rw [huniq (x.π ≫ g') hg', huniq (x.π ≫ g) (by rw [hg]; exact hm)]
  have := IsFppfGTorsor.isFlat (G := G) (π := x.π)
  have := IsFppfGTorsor.isSurjective (G := G) (π := x.π)
  have := IsFppfGTorsor.locallyOfFinitePresentation (G := G) (π := x.π)
  apply Over.OverMorphism.ext
  rw [← cancel_epi x.π.left]
  exact congrArg CommaMorphism.left h

omit [IsCommMonObj G] in
/-- Restriction of morphisms of `[P/G]` commutes with translation by points of `G`. -/
private theorem quotientSlice_pullHom_translate {T Z Z' : Over S} (x y : QuotientStackObj G P T)
    (k : Z' ⟶ Z) (h : Z ⟶ T) (h' : Z' ⟶ T) (hk : k ≫ h = h')
    (i v : pullbackObj h x ⟶ pullbackObj h y) (g : Z ⟶ G)
    (hv : letI := (pullbackObj h y).act; v.u = ((pullbackObj h x).π ≫ g) • i.u) :
    letI := (pullbackObj h' y).act
    (show pullbackObj h' x ⟶ pullbackObj h' y from
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
          (f₁ := h) (f₂ := h) (M₁ := x) (M₂ := y) v k h' h' hk hk).u =
      ((pullbackObj h' x).π ≫ k ≫ g) •
        (show pullbackObj h' x ⟶ pullbackObj h' y from
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
            (f₁ := h) (f₂ := h) (M₁ := x) (M₂ := y) i k h' h' hk hk).u := by
  subst hk
  letI := y.act
  letI := (pullbackObj h y).act
  letI := (pullbackObj (k ≫ h) y).act
  have hfst : ∀ {T' : Over S} (t : T' ⟶ T) {W : Over S} (a : W ⟶ G) (e : W ⟶ (pullbackObj t y).E),
      letI := (pullbackObj t y).act
      (a • e) ≫ pullback.fst y.π t = a • (e ≫ pullback.fst y.π t) := by
    intro T' t W a e
    have hf : (pullbackObj t y).act.smul ≫ pullback.fst y.π t =
        (G ◁ pullback.fst y.π t) ≫ γ[G, y.E] := pullback.lift_fst _ _ _
    exact (Category.assoc _ _ _).trans ((congrArg (lift a e ≫ ·) hf).trans
      (lift_whiskerLeft_assoc _ _ _ _))
  apply pullback.hom_ext
  · let m : pullback x.π (k ≫ h) ⟶ pullback x.π h :=
      pullback.map x.π (k ≫ h) x.π h (𝟙 x.E) k (𝟙 T) (by simp) (by simp)
    have hm : m ≫ pullback.snd x.π h = pullback.snd x.π (k ≫ h) ≫ k := pullback.lift_snd _ _ _
    have hres : ∀ j : pullbackObj h x ⟶ pullbackObj h y,
        (show pullbackObj (k ≫ h) x ⟶ pullbackObj (k ≫ h) y from
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
            (f₁ := h) (f₂ := h) (M₁ := x) (M₂ := y) j k (k ≫ h) (k ≫ h) rfl rfl).u ≫
            pullback.fst y.π (k ≫ h) = m ≫ j.u ≫ pullback.fst y.π h :=
      fun j => quotientSlice_pullHom_u_fst x y k j
    refine (hres v).trans (Eq.trans ?_ (hfst (k ≫ h) _ _).symm)
    rw [hres i, hv]
    refine (congrArg (m ≫ ·) (hfst h _ i.u)).trans ?_
    have hm' : m ≫ (pullbackObj h x).π ≫ g = (pullbackObj (k ≫ h) x).π ≫ k ≫ g := by
      change m ≫ pullback.snd x.π h ≫ g = pullback.snd x.π (k ≫ h) ≫ k ≫ g
      rw [reassoc_of% hm]
    exact (ModObj.comp_smul _ _ _).trans (congrArg (· • _) hm')
  · have hyπ : ∀ {W : Over S} (a : W ⟶ G) (e : W ⟶ (pullbackObj (k ≫ h) y).E),
        (a • e) ≫ (pullbackObj (k ≫ h) y).π = e ≫ (pullbackObj (k ≫ h) y).π := by
      intro W a e
      rw [Hom.smul_def, Category.assoc, (pullbackObj (k ≫ h) y).isTorsor.actOver, lift_snd_assoc]
    exact ((Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
      (f₁ := h) (f₂ := h) (M₁ := x) (M₂ := y) v k (k ≫ h) (k ≫ h) rfl rfl).overT).trans
      ((hyπ _ _).trans (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
        (f₁ := h) (f₂ := h) (M₁ := x) (M₂ := y) i k (k ≫ h) (k ≫ h) rfl rfl).overT).symm

/-- Let `G` be a commutative group scheme over `S`, flat, surjective and locally of finite
presentation over `S`, acting on `P` with `P ⟶ S` an isomorphism, and let `R` over `B` represent
the sheaf of isomorphisms from `x` to `y` in `[P/G]`. Then `G` acts on `R` by translating
isomorphisms, and `R ⟶ B` is an fppf `G`-torsor. -/
@[blueprint "quotient_slice_isom_fppf_torsor"]
theorem quotientSlice_isom_isFppfGTorsor [IsIso P.hom] [Flat G.hom] [Surjective G.hom]
    [LocallyOfFinitePresentation G.hom] (B : Over S) (x y : QuotientStackObj G P B)
    (R : Over B.left)
    (r : yoneda.obj R ≅
      (Over.iteratedSliceBackward B).op ⋙ (quotientSlice G P).presheafHom x y) :
    ∃ aR : ModObj G (Over.mk (R.hom ≫ B.hom)),
      letI := aR
      let qR : Over.mk (R.hom ≫ B.hom) ⟶ B := Over.homMk R.hom rfl
      IsFppfGTorsor (G := G) qR ∧
        ∀ (D : Over B.left) (z : D ⟶ R),
          let D₀ := Over.mk (D.hom ≫ B.hom)
          let h : D₀ ⟶ B := Over.homMk D.hom rfl
          let z₀ : D₀ ⟶ Over.mk (R.hom ≫ B.hom) := Over.homMk z.left (by
            change z.left ≫ R.hom ≫ B.hom = D.hom ≫ B.hom
            rw [← Category.assoc, Over.w z])
          let xD := pullbackObj h x
          let yD := pullbackObj h y
          ∀ g : D₀ ⟶ G, ∃ z' : D ⟶ R,
            z'.left = (CartesianMonoidalCategory.lift g z₀ ≫ aR.smul).left ∧
            (r.hom.app (op D) z').u =
              CartesianMonoidalCategory.lift (xD.π ≫ g) (r.hom.app (op D) z).u ≫ yD.act.smul := by
  have hflat : Flat R.hom := quotientSlice_isom_isFlat G P B x y R r
  have hcov := quotientSlice_isom_isCover G P B x y R r
  let R' : Over S := Over.mk (R.hom ≫ B.hom)
  let qR : R' ⟶ B := Over.homMk R.hom rfl
  let base : ∀ D : Over B.left, Over.mk (D.hom ≫ B.hom) ⟶ B := fun D => Over.homMk D.hom rfl
  -- points of `R` as isomorphisms
  let isoOf : ∀ (D : Over B.left), (D ⟶ R) → (pullbackObj (base D) x ⟶ pullbackObj (base D) y) :=
    fun D z => r.hom.app (op D) z
  let ptOf : ∀ (D : Over B.left), (pullbackObj (base D) x ⟶ pullbackObj (base D) y) → (D ⟶ R) :=
    fun D i => r.inv.app (op D) i
  have hiso_pt : ∀ D i, isoOf D (ptOf D i) = i :=
    fun D i => ConcreteCategory.congr_hom (r.inv_hom_id_app (op D)) i
  have hpt_iso : ∀ D z, ptOf D (isoOf D z) = z :=
    fun D z => ConcreteCategory.congr_hom (r.hom_inv_id_app (op D)) z
  let k₀ : ∀ {D D' : Over B.left} (_ : D' ⟶ D),
      Over.mk (D'.hom ≫ B.hom) ⟶ Over.mk (D.hom ≫ B.hom) :=
    fun {D D'} f => Over.homMk f.left (by
      change f.left ≫ D.hom ≫ B.hom = D'.hom ≫ B.hom
      rw [← Category.assoc, Over.w f])
  have hbase : ∀ {D D' : Over B.left} (f : D' ⟶ D), k₀ f ≫ base D = base D' :=
    fun f => Over.OverMorphism.ext (Over.w f)
  have hnat : ∀ {D D' : Over B.left} (f : D' ⟶ D) (z : D ⟶ R),
      isoOf D' (f ≫ z) = Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
        (f₁ := base D) (f₂ := base D) (M₁ := x) (M₂ := y)
        (isoOf D z) (k₀ f) (base D') (base D') (hbase f) (hbase f) :=
    fun f z => ConcreteCategory.congr_hom (r.hom.naturality f.op) z
  -- translation of a point by a point of `G`
  have htr : ∀ (D : Over B.left) (z : D ⟶ R) (g : Over.mk (D.hom ≫ B.hom) ⟶ G),
      ∃ z' : D ⟶ R,
        letI := (pullbackObj (base D) y).act;
        (isoOf D z').u = ((pullbackObj (base D) x).π ≫ g) • (isoOf D z).u := by
    intro D z g
    obtain ⟨v, hv⟩ := quotientStackHom_exists_translate (isoOf D z) g
    exact ⟨ptOf D v, by rw [hiso_pt]; exact hv⟩
  choose tr htr using htr
  have htr_unique : ∀ (D : Over B.left) (z z' : D ⟶ R) (g : Over.mk (D.hom ≫ B.hom) ⟶ G),
      (letI := (pullbackObj (base D) y).act;
        (isoOf D z').u = ((pullbackObj (base D) x).π ≫ g) • (isoOf D z).u) → z' = tr D z g := by
    intro D z z' g hz'
    have h : isoOf D z' = isoOf D (tr D z g) := QuotientStackHom.ext (hz'.trans (htr D z g).symm)
    rw [← hpt_iso D z', h, hpt_iso]
  have htr_nat : ∀ {D D' : Over B.left} (f : D' ⟶ D) (z : D ⟶ R)
      (g : Over.mk (D.hom ≫ B.hom) ⟶ G), f ≫ tr D z g = tr D' (f ≫ z) (k₀ f ≫ g) := by
    intro D D' f z g
    apply htr_unique
    rw [hnat f (tr D z g), hnat f z]
    exact quotientSlice_pullHom_translate x y (k₀ f) (base D) (base D') (hbase f)
      (isoOf D z) (isoOf D (tr D z g)) g (htr D z g)
  have htr_one : ∀ (D : Over B.left) (z : D ⟶ R), tr D z 1 = z := by
    intro D z
    refine (htr_unique D z z 1 ?_).symm
    letI := (pullbackObj (base D) y).act
    rw [MonObj.comp_one, one_smul]
  have htr_mul : ∀ (D : Over B.left) (z : D ⟶ R) (g₁ g₂ : Over.mk (D.hom ≫ B.hom) ⟶ G),
      tr D z (g₁ * g₂) = tr D (tr D z g₂) g₁ := by
    intro D z g₁ g₂
    refine (htr_unique D z _ (g₁ * g₂) ?_).symm
    letI := (pullbackObj (base D) y).act
    rw [htr D (tr D z g₂) g₁, htr D z g₂, MonObj.comp_mul, mul_smul]
  -- the action on the total space
  let Dof : ∀ {W : Over S}, (W ⟶ R') → Over B.left := fun e => Over.mk (e.left ≫ R.hom)
  let zof : ∀ {W : Over S} (e : W ⟶ R'), Dof e ⟶ R := fun e => Over.homMk e.left rfl
  have hDW : ∀ {W : Over S} (e : W ⟶ R'), (Dof e).hom ≫ B.hom = W.hom := by
    intro W e
    change (e.left ≫ R.hom) ≫ B.hom = W.hom
    rw [Category.assoc]
    exact Over.w e
  let w : ∀ {W : Over S} (e : W ⟶ R'), Over.mk ((Dof e).hom ≫ B.hom) ≅ W :=
    fun e => Over.isoMk (Iso.refl _) (by
      rw [Iso.refl_hom]
      exact (Category.id_comp _).trans (hDW e).symm)
  have hwl : ∀ {W : Over S} (e : W ⟶ R'), (w e).hom.left = 𝟙 W.left := fun e => rfl
  let act : ∀ {W : Over S}, (W ⟶ G) → (W ⟶ R') → (W ⟶ R') := fun a e =>
    Over.homMk (tr (Dof e) (zof e) ((w e).hom ≫ a)).left (by
      change (tr (Dof e) (zof e) ((w e).hom ≫ a)).left ≫ R.hom ≫ B.hom = _
      rw [← Category.assoc, Over.w (tr (Dof e) (zof e) ((w e).hom ≫ a))]
      exact hDW e)
  have hactl : ∀ {W : Over S} (a : W ⟶ G) (e : W ⟶ R'),
      (act a e).left = (tr (Dof e) (zof e) ((w e).hom ≫ a)).left := fun a e => rfl
  have hqR : ∀ {W : Over S} (a : W ⟶ G) (e : W ⟶ R'), act a e ≫ qR = e ≫ qR := by
    intro W a e
    apply Over.OverMorphism.ext
    change (tr (Dof e) (zof e) ((w e).hom ≫ a)).left ≫ R.hom = e.left ≫ R.hom
    exact Over.w (tr (Dof e) (zof e) ((w e).hom ≫ a))
  have hact_nat : ∀ {W W' : Over S} (f : W' ⟶ W) (a : W ⟶ G) (e : W ⟶ R'),
      f ≫ act a e = act (f ≫ a) (f ≫ e) := by
    intro W W' f a e
    let f' : Dof (f ≫ e) ⟶ Dof e := Over.homMk f.left (by
      change f.left ≫ e.left ≫ R.hom = (f ≫ e).left ≫ R.hom
      rw [Over.comp_left, Category.assoc])
    have h := htr_nat f' (zof e) ((w e).hom ≫ a)
    have hz : f' ≫ zof e = zof (f ≫ e) := Over.OverMorphism.ext rfl
    have hk : k₀ f' ≫ (w e).hom = (w (f ≫ e)).hom ≫ f := by
      apply Over.OverMorphism.ext
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      rw [Category.comp_id, Category.id_comp]
    rw [hz, reassoc_of% hk] at h
    have h' := congrArg CommaMorphism.left h
    apply Over.OverMorphism.ext
    exact h'
  have hform : ∀ (D : Over B.left) (z : D ⟶ R) (g : Over.mk (D.hom ≫ B.hom) ⟶ G)
      (z₀ : Over.mk (D.hom ≫ B.hom) ⟶ R') (hz₀ : z₀.left = z.left),
      (act g z₀).left = (tr D z g).left := by
    intro D z g z₀ hz₀
    let f : Dof z₀ ⟶ D := Over.homMk (𝟙 D.left) (by
      change 𝟙 D.left ≫ D.hom = z₀.left ≫ R.hom
      rw [Category.id_comp, hz₀]
      exact (Over.w z).symm)
    have h := htr_nat f z g
    have hz : f ≫ z = zof z₀ := by
      apply Over.OverMorphism.ext
      change 𝟙 D.left ≫ z.left = z₀.left
      rw [Category.id_comp, hz₀]
    have hk : k₀ f ≫ g = (w z₀).hom ≫ g := by
      congr 1
    rw [hz, hk] at h
    rw [hactl, ← h]
    exact Category.id_comp _
  have hone : ∀ {W : Over S} (e : W ⟶ R'), act 1 e = e := by
    intro W e
    apply Over.OverMorphism.ext
    rw [hactl, MonObj.comp_one, htr_one]
    rfl
  have hmul : ∀ {W : Over S} (a b : W ⟶ G) (e : W ⟶ R'), act (a * b) e = act a (act b e) := by
    intro W a b e
    have h0 : ((w e).hom ≫ act b e).left = (tr (Dof e) (zof e) ((w e).hom ≫ b)).left :=
      Category.id_comp _
    have h1 := hform (Dof e) (tr (Dof e) (zof e) ((w e).hom ≫ b)) ((w e).hom ≫ a)
      ((w e).hom ≫ act b e) h0
    rw [← hact_nat (w e).hom a (act b e)] at h1
    apply Over.OverMorphism.ext
    rw [hactl (a * b) e, MonObj.comp_mul, htr_mul, ← h1]
    exact Category.id_comp _
  letI : ∀ W : Over S, MulAction (W ⟶ G) ((yoneda.obj R').obj (op W)) := fun W =>
    { smul := act (W := W)
      one_smul := hone
      mul_smul := hmul }
  have hF : ∀ ⦃W W' : Over S⦄ (f : W' ⟶ W) (a : W ⟶ G) (e : (yoneda.obj R').obj (op W)),
      (yoneda.obj R').map f.op (a • e) = (f ≫ a) • (yoneda.obj R').map f.op e :=
    fun W W' f a e => hact_nat f a e
  let aR : ModObj G R' := TauCeti.ModObj.ofRepresentableBy G hF (Functor.RepresentableBy.yoneda R')
  have hsm : ∀ {W : Over S} (a : W ⟶ G) (e : W ⟶ R'),
      CartesianMonoidalCategory.lift a e ≫ aR.smul = act a e :=
    fun a e => TauCeti.ModObj.homEquiv_smul_ofRepresentableBy hF
      (Functor.RepresentableBy.yoneda R') a e
  refine ⟨aR, ?_⟩
  letI := aR
  refine ⟨?_, ?_⟩
  · have hover : γ[G, R'] ≫ qR = snd G R' ≫ qR := by
      have h := hqR (fst G R') (snd G R')
      rw [← hsm, lift_fst_snd, Category.id_comp] at h
      exact h
    refine
      { actOver := hover
        isFlat := hflat
        isSurjective := hcov.1
        locallyOfFinitePresentation := hcov.2
        isTorsorIso := isIso_fppfTorsorMap_of_existsUnique qR hover ?_ }
    intro W e e' he
    have he' : e'.left ≫ R.hom = e.left ≫ R.hom := (congrArg CommaMorphism.left he).symm
    let z' : Dof e ⟶ R := Over.homMk e'.left he'
    obtain ⟨g₀, hg₀, huniq⟩ := quotientStackHom_existsUnique_translate
      (isoOf (Dof e) (zof e)) (isoOf (Dof e) z')
    refine ⟨(w e).inv ≫ g₀, ?_, fun g₁ hg₁ => ?_⟩
    · have htz : z' = tr (Dof e) (zof e) g₀ := htr_unique _ _ _ _ hg₀.symm
      change CartesianMonoidalCategory.lift ((w e).inv ≫ g₀) e ≫ aR.smul = e'
      rw [hsm]
      apply Over.OverMorphism.ext
      rw [hactl, Iso.hom_inv_id_assoc, ← htz]
      rfl
    · change CartesianMonoidalCategory.lift g₁ e ≫ aR.smul = e' at hg₁
      rw [hsm] at hg₁
      have htz : tr (Dof e) (zof e) ((w e).hom ≫ g₁) = z' := by
        apply Over.OverMorphism.ext
        exact (hactl g₁ e).symm.trans (congrArg CommaMorphism.left hg₁)
      have h := htr (Dof e) (zof e) ((w e).hom ≫ g₁)
      rw [htz] at h
      rw [← huniq _ h.symm, Iso.inv_hom_id_assoc]
  · intro D z D₀ h z₀ xD yD g
    refine ⟨tr D z g, ?_, ?_⟩
    · rw [hsm]
      exact (hform D z g z₀ rfl).symm
    · exact htr D z g

end HodgeAtoms.Stack
