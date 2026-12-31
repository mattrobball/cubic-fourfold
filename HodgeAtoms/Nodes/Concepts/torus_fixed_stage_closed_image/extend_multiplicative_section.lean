module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.FractionRing
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.group_extension
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.product_agreement
import StacksFrontier.RingTheory.Valuation.Criteria
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusFibre
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace HodgeAtoms

/-- For a smooth affine commutative group with geometrically connected fibres over a valuation domain, let a separated fppf sheaf over the group admit an étale presentation formally unramified and locally of finite type over the group, and a natural product on lifts over group points. A multiplicative generic section agreeing with a specified lift at a base section extends to a multiplicative section on all tests. -/
theorem extend_multiplicative_section
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (T : Grp (Over (Spec (.of R)))) [IsCommMonObj T.X]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [GeometricallyConnected T.X.hom]
    {I : SchemePresheaf.{u}} (hI : Presieve.IsSheaf Scheme.fppfTopology I)
    (q : I ⟶ yoneda.obj T.X.left) (hsep : Stack.IsSeparatedHom q)
    (π : Stack.EtalePresentation I)
    (hun : FormallyUnramified (yoneda.preimage (π.a ≫ q)))
    (hlft : LocallyOfFiniteType (yoneda.preimage (π.a ≫ q)))
    (e : Spec (.of R) ⟶ T.X.left) (he : e ≫ T.X.hom = 𝟙 _)
    (eps : yoneda.obj (Spec (.of R)) ⟶ I) (heps : eps ≫ q = yoneda.map e) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let r := pullback.fst T.X.hom j
    ∀ (s : yoneda.obj (pullback T.X.hom j) ⟶ I), s ≫ q = yoneda.map r →
      yoneda.map j ≫ eps =
        yoneda.map (pullback.lift (j ≫ e) (𝟙 (Spec (.of K))) (by simp [he])) ≫ s →
    let L (D : Over (Spec (.of R))) (a : D ⟶ T.X) :=
      {m : yoneda.obj D.left ⟶ I // m ≫ q = yoneda.map a.left}
    ∀ multiply : ∀ D a b, L D a → L D b → L D (a * b),
      (∀ {D E : Over (Spec (.of R))} (f : E ⟶ D) (a b : D ⟶ T.X)
        (x : L D a) (y : L D b) (x' : L E (f ≫ a)) (y' : L E (f ≫ b)),
        yoneda.map f.left ≫ x.val = x'.val → yoneda.map f.left ≫ y.val = y'.val →
        yoneda.map f.left ≫ (multiply D a b x y).val = (multiply E _ _ x' y').val) →
      (∀ (D : Over (Spec (.of R))) (v : D.left ⟶ Spec (.of K)), v ≫ j = D.hom →
        ∀ (a b : D ⟶ T.X) (x : L D a) (y : L D b)
          (u w z : D.left ⟶ pullback T.X.hom j),
          u ≫ r = a.left → w ≫ r = b.left → z ≫ r = (a * b).left →
          x.val = yoneda.map u ≫ s → y.val = yoneda.map w ≫ s →
          (multiply D a b x y).val = yoneda.map z ≫ s) →
      ∃ n : yoneda.obj T.X.left ⟶ I, n ≫ q = 𝟙 _ ∧ yoneda.map r ≫ n = s ∧
        ∀ (D : Over (Spec (.of R))) (a b : D ⟶ T.X) (x : L D a) (y : L D b),
          x.val = yoneda.map a.left ≫ n → y.val = yoneda.map b.left ≫ n →
          (multiply D a b x y).val = yoneda.map (a * b).left ≫ n := by
  intro j r s hs hcomp L multiply hnat hgen
  let B := Spec (.of R)
  let K' := Spec (.of K)
  let lift (D : Over B) (v : D.left ⟶ K') (hv : v ≫ j = D.hom) (a : D ⟶ T.X) :=
    pullback.lift a.left v ((Over.w a).trans hv.symm)
  have fst (D : Over B) (v : D.left ⟶ K') (hv : v ≫ j = D.hom) (a : D ⟶ T.X) :
      lift D v hv a ≫ r = a.left := pullback.lift_fst _ _ _
  have hx := extend_section_of_mul (K := K) T hI q hsep π hun hlft e he eps heps s hs hcomp
  dsimp only at hx
  have hex : ∃ n : yoneda.obj T.X.left ⟶ I, n ≫ q = 𝟙 _ ∧ yoneda.map r ≫ n = s := by
    apply hx
    rintro D a b ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    let X : L D a := ⟨x,hx⟩
    let Y : L D b := ⟨y,hy⟩
    refine ⟨(multiply D a b X Y).val, (multiply D a b X Y).property, ?_⟩
    intro U u z hz
    let E := Over.mk (u ≫ D.hom)
    let f : E ⟶ D := Over.homMk u
    let v := z ≫ pullback.snd T.X.hom j
    have hv : v ≫ j = E.hom := by
      dsimp only [v, E, Over.mk_hom]
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← hz, Category.assoc, Over.w]
    let X' : L E (f ≫ a) := ⟨yoneda.map u ≫ x, by rw [Category.assoc, hx, ← yoneda.map_comp]; rfl⟩
    let Y' : L E (f ≫ b) := ⟨yoneda.map u ≫ y, by rw [Category.assoc, hy, ← yoneda.map_comp]; rfl⟩
    refine (hnat f a b X Y X' Y' rfl rfl).trans ?_
    have h₁ := fst E v hv (f ≫ a)
    have h₂ := fst E v hv (f ≫ b)
    exact hgen E v hv _ _ X' Y' _ _ z h₁ h₂ (by rw [← MonObj.comp_mul]; exact hz.symm)
      (ex U u _ h₁.symm) (ey U u _ h₂.symm)
  obtain ⟨n, hn, hns⟩ := hex
  let p (D : Over B) (a : D ⟶ T.X) : L D a :=
    ⟨yoneda.map a.left ≫ n, by rw [Category.assoc, hn, Category.comp_id]⟩
  have nat {D E : Over B} (f : E ⟶ D) (a : D ⟶ T.X) :
      yoneda.map f.left ≫ (p D a).val = (p E (f ≫ a)).val :=
    (Category.assoc _ _ _).symm.trans (by rw [← yoneda.map_comp]; rfl)
  have : IsIntegrallyClosed R := Stacks.valuationRing_isIntegrallyClosed R
  have : Stacks.AlgebraicGeometry.IsNormal B :=
    Stacks.AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed R
  have : Flat j := Stacks.AlgebraicGeometry.flat_Spec_map_algebraMap_of_isFractionRing R K
  have hm := Stack.separated_lifts_on_pairs_eq j ⟨_, j.genericPoint_eq_of_flat⟩ T.X q hsep
    (fun D a b => (multiply D a b (p D a) (p D b)).val) (fun D a b => (p D (a * b)).val)
    (fun f a b => hnat f a b _ _ _ _ (nat f a) (nat f b))
    (fun f a b => by rw [nat, MonObj.comp_mul])
    (fun D a b => (multiply D a b (p D a) (p D b)).property.trans (p D (a * b)).property.symm)
  refine ⟨n, hn, hns, ?_⟩
  intro D a b x y ex ey
  have ex' : x = p D a := Subtype.ext ex
  have ey' : y = p D b := Subtype.ext ey
  subst x y
  apply hm _ D a b
  intro E v hv c d
  have eq (g : E ⟶ T.X) : (p E g).val = yoneda.map (lift E v hv g) ≫ s := by
    change yoneda.map g.left ≫ n = _
    rw [← hns, ← Category.assoc, ← yoneda.map_comp, fst E v hv g]
  exact (hgen E v hv c d _ _ _ _ _ (fst E v hv c) (fst E v hv d) (fst E v hv (c*d))
    (eq c) (eq d)).trans (eq (c*d)).symm

end HodgeAtoms
