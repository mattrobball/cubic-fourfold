module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.AlgebraicGeometry.Gluing

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}}

/-- Morphisms over `S` agree as soon as they agree on every point defined on a test scheme over
which a given locally constant function on `S` is constant. -/
theorem over_hom_ext_of_locallyConstant {α : Type*} (k : LocallyConstant S α) {W Y : Over S}
    (a b : W ⟶ Y)
    (h : ∀ (U : Over S) (c : α), (∀ u : U.left, k (U.hom u) = c) → ∀ x : U ⟶ W, x ≫ a = x ≫ b) :
    a = b := by
  let V : α → W.left.Opens := fun c => ⟨(fun w => k (W.hom w)) ⁻¹' {c},
    (k.isLocallyConstant.comp_continuous W.hom.continuous).isOpen_fiber c⟩
  have hV : IsOpenCover V := by
    rw [IsOpenCover, eq_top_iff]
    exact fun w _ => Opens.mem_iSup.2 ⟨k (W.hom w), rfl⟩
  refine Over.OverMorphism.ext
    (Scheme.Cover.hom_ext (W.left.openCoverOfIsOpenCover V hV) _ _ fun c => ?_)
  let U : Over S := Over.mk ((V c).ι ≫ W.hom)
  let x : U ⟶ W := Over.homMk (V c).ι
  exact congrArg CommaMorphism.left (h U c (fun u => u.2) x)

/-- Locally constant powers exist on a commutative group scheme. -/
private theorem exists_locallyConstantPow (G : Grp (Over S)) [IsCommMonObj G.X]
    (k : LocallyConstant S ℕ) :
    ∃ φ : G ⟶ G, ∀ (U : Over S) (n : ℕ), (∀ u : U.left, k (U.hom u) = n) →
      ∀ x : U ⟶ G.X, x ≫ φ.hom.hom = x ^ n := by
  let V : ℕ → G.X.left.Opens := fun n => ⟨(fun y => k (G.X.hom y)) ⁻¹' {n},
    (k.isLocallyConstant.comp_continuous G.X.hom.continuous).isOpen_fiber n⟩
  have hV : IsOpenCover V := by
    rw [IsOpenCover, eq_top_iff]
    exact fun y _ => Opens.mem_iSup.2 ⟨k (G.X.hom y), rfl⟩
  let 𝒰 := G.X.left.openCoverOfIsOpenCover V hV
  let W : ℕ → Over S := fun n => Over.mk ((V n).ι ≫ G.X.hom)
  let j : (n : ℕ) → (W n ⟶ G.X) := fun n => Over.homMk (V n).ι
  have compat : ∀ n m : ℕ, pullback.fst (V n).ι (V m).ι ≫ (j n ^ n).left =
      pullback.snd (V n).ι (V m).ι ≫ (j m ^ m).left := by
    intro n m
    by_cases h : n = m
    · subst h
      have e : pullback.fst (V n).ι (V n).ι = pullback.snd (V n).ι (V n).ι :=
        (cancel_mono (V n).ι).1 pullback.condition
      rw [e]
    · have : IsEmpty ↥(pullback (V n).ι (V m).ι) := by
        refine ⟨fun p => h ?_⟩
        have hp : (V n).ι (pullback.fst (V n).ι (V m).ι p) =
            (V m).ι (pullback.snd (V n).ι (V m).ι p) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
        have h1 : k (G.X.hom ((V n).ι (pullback.fst (V n).ι (V m).ι p))) = n :=
          (pullback.fst (V n).ι (V m).ι p).2
        have h2 : k (G.X.hom ((V m).ι (pullback.snd (V n).ι (V m).ι p))) = m :=
          (pullback.snd (V n).ι (V m).ι p).2
        rw [hp] at h1
        exact h1.symm.trans h2
      exact isInitialOfIsEmpty.hom_ext _ _
  let g : G.X.left ⟶ G.X.left := 𝒰.glueMorphisms (fun n : ℕ => (j n ^ n).left) compat
  have hι : ∀ n, (V n).ι ≫ g = (j n ^ n).left := fun n => 𝒰.ι_glueMorphisms _ compat n
  have hg : g ≫ G.X.hom = G.X.hom := by
    refine Scheme.Cover.hom_ext 𝒰 _ _ fun (n : ℕ) => ?_
    change (V n).ι ≫ g ≫ G.X.hom = (V n).ι ≫ G.X.hom
    rw [← Category.assoc, hι]
    exact Over.w (j n ^ n)
  let φ0 : G.X ⟶ G.X := Over.homMk g hg
  have hj : ∀ n, j n ≫ φ0 = j n ^ n := fun n => Over.OverMorphism.ext (hι n)
  have hpt : ∀ (U : Over S) (n : ℕ), (∀ u : U.left, k (U.hom u) = n) →
      ∀ x : U ⟶ G.X, x ≫ φ0 = x ^ n := by
    intro U n hn x
    have hrange : Set.range x.left ⊆ Set.range (V n).ι := by
      rintro _ ⟨u, rfl⟩
      rw [Scheme.Opens.range_ι]
      change k (G.X.hom (x.left u)) = n
      rw [← Scheme.Hom.comp_apply, Over.w x]
      exact hn u
    let y : U ⟶ W n := Over.homMk (IsOpenImmersion.lift (V n).ι x.left hrange) (by
      change _ ≫ (V n).ι ≫ G.X.hom = U.hom
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
    have hy : y ≫ j n = x := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    rw [← hy, Category.assoc, hj, MonObj.comp_pow]
  have : IsMonHom φ0 := by
    constructor
    · refine over_hom_ext_of_locallyConstant k _ _ fun U n hn x => ?_
      have h1 : x ≫ η = (1 : U ⟶ G.X) := by
        rw [Hom.one_def, toUnit_unique x (toUnit U)]
      rw [← Category.assoc, hpt U n hn, h1, one_pow]
    · refine over_hom_ext_of_locallyConstant k _ _ fun U n hn x => ?_
      have hx : x ≫ μ = (x ≫ fst G.X G.X) * (x ≫ snd G.X G.X) := by
        rw [MonObj.mul_eq_mul, MonObj.comp_mul]
      have hx' : x ≫ (φ0 ⊗ₘ φ0) ≫ μ =
          (x ≫ fst G.X G.X ≫ φ0) * (x ≫ snd G.X G.X ≫ φ0) := by
        rw [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]
      rw [← Category.assoc, hpt U n hn, hx, hx', ← Category.assoc x, ← Category.assoc x,
        hpt U n hn, hpt U n hn, mul_pow]
  exact ⟨Grp.homMk φ0, hpt⟩

/-- The endomorphism of a commutative group scheme over `S` raising every point to the power
given by a locally constant function on `S`. -/
@[blueprint "locally_constant_power"]
def locallyConstantPow (G : Grp (Over S)) [IsCommMonObj G.X] (k : LocallyConstant S ℕ) :
    G ⟶ G :=
  (exists_locallyConstantPow G k).choose

/-- Where the exponent is constantly `n`, the locally constant power is the `n`-th power. -/
theorem comp_locallyConstantPow (G : Grp (Over S)) [IsCommMonObj G.X]
    (k : LocallyConstant S ℕ) (U : Over S) (n : ℕ) (hn : ∀ u : U.left, k (U.hom u) = n)
    (x : U ⟶ G.X) : x ≫ (locallyConstantPow G k).hom.hom = x ^ n :=
  (exists_locallyConstantPow G k).choose_spec U n hn x

/-- Locally constant powers commute with every homomorphism of commutative group schemes. -/
theorem locallyConstantPow_naturality {G H : Grp (Over S)} [IsCommMonObj G.X]
    [IsCommMonObj H.X] (f : G ⟶ H) (k : LocallyConstant S ℕ) :
    f ≫ locallyConstantPow H k = locallyConstantPow G k ≫ f := by
  refine Grp.hom_ext _ _ (over_hom_ext_of_locallyConstant k _ _ fun U n hn x => ?_)
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc x, ← Category.assoc x,
    comp_locallyConstantPow H k U n hn, comp_locallyConstantPow G k U n hn, MonObj.pow_comp]

/-- Locally constant powers compose by multiplying the exponents. -/
theorem locallyConstantPow_mul (G : Grp (Over S)) [IsCommMonObj G.X]
    (k l : LocallyConstant S ℕ) :
    locallyConstantPow G (k * l) = locallyConstantPow G k ≫ locallyConstantPow G l := by
  let kl : LocallyConstant S (ℕ × ℕ) :=
    ⟨fun s => (k s, l s), k.isLocallyConstant.prodMk l.isLocallyConstant⟩
  refine Grp.hom_ext _ _ (over_hom_ext_of_locallyConstant kl _ _ fun U c hc x => ?_)
  have hk : ∀ u : U.left, k (U.hom u) = c.1 := fun u => congrArg Prod.fst (hc u)
  have hl : ∀ u : U.left, l (U.hom u) = c.2 := fun u => congrArg Prod.snd (hc u)
  have hkl : ∀ u : U.left, (k * l) (U.hom u) = c.1 * c.2 := fun u => by
    rw [LocallyConstant.mul_apply, hk, hl]
  rw [Grp.comp_hom_hom, ← Category.assoc x, comp_locallyConstantPow G (k * l) U _ hkl,
    comp_locallyConstantPow G k U _ hk, comp_locallyConstantPow G l U _ hl, pow_mul]

end HodgeAtoms
