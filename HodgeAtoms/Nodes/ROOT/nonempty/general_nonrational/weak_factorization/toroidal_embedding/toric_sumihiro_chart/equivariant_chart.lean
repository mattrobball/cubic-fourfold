module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
public import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.affine_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.chart_at_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.product_density
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.restricted_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.semigroup_of_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.torus_spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Geometry.Toric.Algebraic.TorusAction.Action

/-!
# The affine toric chart at a point is invariant under the torus
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

local notation "𝐒" => Spec (CommRingCat.of ℂ)

local notation "𝐃[" G "]" => Scheme.asOver (Spec (CommRingCat.of (MonoidAlgebra ℂ G))) 𝐒

namespace HodgeAtoms

/-- The ring of a semigroup of characters of a torus is a domain. -/
private theorem isDomain_submonoidAlgebra {N : Type} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (S : AddSubmonoid (N →+ ℤ)) :
    IsDomain (MonoidAlgebra ℂ (Multiplicative S)) := by
  have hfree : Module.Free ℤ (N →+ ℤ) :=
    Module.Free.of_equiv (addMonoidHomLequivInt (A := N) (B := ℤ) ℤ).symm
  have hfin : Module.Finite ℤ (N →+ ℤ) :=
    Module.Finite.equiv (addMonoidHomLequivInt (A := N) (B := ℤ) ℤ).symm
  have h1 := isDomain_monoidAlgebra_of_free (N →+ ℤ)
  exact (submonoidAlgebraMap_injective S).isDomain (submonoidAlgebraMap S)

/-- The torus is integral. -/
private theorem isIntegral_torus {N : Type} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] :
    IsIntegral (Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (N →+ ℤ))))) := by
  have hfree : Module.Free ℤ (N →+ ℤ) :=
    Module.Free.of_equiv (addMonoidHomLequivInt (A := N) (B := ℤ) ℤ).symm
  have hfin : Module.Finite ℤ (N →+ ℤ) :=
    Module.Finite.equiv (addMonoidHomLequivInt (A := N) (B := ℤ) ℤ).symm
  have h1 := isDomain_monoidAlgebra_of_free (N →+ ℤ)
  infer_instance

/-- A morphism from an affine toric scheme to a scheme over `ℂ` is a morphism over `ℂ` if this holds
on the torus. -/
private theorem comp_hom_eq {N V : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i)
    {X : Over 𝐒} (j : 𝐃[Multiplicative (N →+ ℤ)] ⟶ X) {σ : PointedCone ℝ V}
    (h : TauCeti.Toric.affineToricScheme hi σ ⟶ X.left)
    (hκ : Spec.map (CommRingCat.ofHom
      (submonoidAlgebraMap (TauCeti.Toric.dualSemigroup hi σ)).toRingHom) ≫ h = j.left) :
    h ≫ X.hom = Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi σ))) := by
  have hdom := isDomain_submonoidAlgebra (TauCeti.Toric.dualSemigroup hi σ)
  have h1 := isDominant_specMap_of_injective
    (submonoidAlgebraMap (TauCeti.Toric.dualSemigroup hi σ)).toRingHom
    (submonoidAlgebraMap_injective _)
  refine ext_of_isDominant (Spec.map (CommRingCat.ofHom
    (submonoidAlgebraMap (TauCeti.Toric.dualSemigroup hi σ)).toRingHom)) ?_
  rw [← Category.assoc, hκ, ← Spec.map_comp]
  refine (Over.w j).trans ?_
  exact congrArg Spec.map (CommRingCat.hom_ext
    (submonoidAlgebraMap (TauCeti.Toric.dualSemigroup hi σ)).comp_algebraMap.symm)

/-- The face morphism of the dense torus is equivariant for its multiplication. -/
private theorem face_equivariant {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : (⊥ : PointedCone ℝ V).IsFaceOf σ) :
    ((TauCeti.Toric.denseTorusScheme hi).asOver 𝐒 ◁
        (TauCeti.Toric.faceAffineToricSchemeMap hi hσ).asOver 𝐒) ≫
        (γ[(TauCeti.Toric.denseTorusScheme hi).asOver 𝐒,
          (TauCeti.Toric.affineToricScheme hi σ).asOver 𝐒] : _ ⊗ _ ⟶ _) =
      μ[(TauCeti.Toric.denseTorusScheme hi).asOver 𝐒] ≫
        (TauCeti.Toric.faceAffineToricSchemeMap hi hσ).asOver 𝐒 := by
  have h1 := (TauCeti.Toric.isModHom_faceAffineToricSchemeMap hi hσ).smul_hom
  rw [TauCeti.Toric.affineToricSchemeModObj_bot] at h1
  exact h1.symm

/-- A factorization of a morphism through three composable morphisms. -/
private theorem comp_comp_comp_eq {T P D Y X : Scheme.{0}} (b : T ⟶ P) (a : P ⟶ D) (f : D ⟶ Y)
    (h : Y ⟶ X) {k : P ⟶ Y} {j : P ⟶ X} {emb : T ⟶ X} (h1 : a ≫ f = k) (h2 : k ≫ h = j)
    (h3 : b ≫ j = emb) : b ≫ a ≫ f ≫ h = emb := by
  rw [← h3, ← h2, ← h1, Category.assoc]

/-- Composition with an identity morphism in the middle of a composite. -/
private theorem comp_comp_id_comp {T P D Y X : Scheme.{0}} (b : T ⟶ P) (a : P ⟶ D) (f : D ⟶ Y)
    (h : Y ⟶ X) : ((b ≫ a) ≫ f ≫ 𝟙 Y) ≫ h = b ≫ a ≫ f ≫ h := by
  rw [Category.comp_id, Category.assoc, Category.assoc]

/-- Let a torus `T` with character lattice `N →+ ℤ` act on a normal integral separated scheme `X` of
finite type over `ℂ` which contains `T` equivariantly as an open subscheme. Then every point `q` of
`X` has a `T`-invariant open neighbourhood which is the affine toric scheme of a strongly convex
rational polyhedral cone, compatibly with the torus, and the characters of the cone which vanish at
`q` are exactly those which are not invertible. -/
theorem exists_equivariant_toric_chart {N V : Type} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (hi : TauCeti.Toric.IsIntegralLattice i) (X : Over 𝐒) [IsIntegral X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X.left] {T : Over 𝐒} [MonObj T] [ModObj T X]
    (e : T ≅ 𝐃[Multiplicative (N →+ ℤ)]) [IsMonHom e.hom] (emb : T ⟶ X)
    [IsOpenImmersion emb.left]
    (hemb : (T ◁ emb) ≫ (γ[T, X] : T ⊗ X ⟶ X) = μ[T] ≫ emb) (q : X.left)
    (hface : ∀ σ : PointedCone ℝ V, TauCeti.Toric.IsToricCone i σ →
      (⊥ : PointedCone ℝ V).IsFaceOf σ) :
    ∃ (σ : PointedCone ℝ V) (hσ : TauCeti.Toric.IsToricCone i σ)
      (h : TauCeti.Toric.affineToricScheme hi σ ⟶ X.left)
      (p : TauCeti.Toric.affineToricScheme hi σ),
      IsOpenImmersion h ∧ h p = q ∧
      (∀ x, h x ∈ Set.range emb.left ↔
        x ∈ Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi (hface σ hσ))) ∧
      (∀ m : TauCeti.Toric.dualSemigroup hi σ,
        MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) ∈ p.asIdeal ↔
          -m.1 ∉ TauCeti.Toric.dualSemigroup hi σ) ∧
      h ≫ X.hom = Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi σ))) ∧
      ∃ _ : ModObj T (Over.mk (h ≫ X.hom)),
        IsModHom T (Over.homMk h rfl : Over.mk (h ≫ X.hom) ⟶ X) := by
  let act' : ModObj 𝐃[Multiplicative (N →+ ℤ)] X := Mod.scalarRestriction e.inv X
  have hj : (𝐃[Multiplicative (N →+ ℤ)] ◁ (e.inv ≫ emb)) ≫
      (γ[𝐃[Multiplicative (N →+ ℤ)], X] : 𝐃[Multiplicative (N →+ ℤ)] ⊗ X ⟶ X) =
      μ[𝐃[Multiplicative (N →+ ℤ)]] ≫ e.inv ≫ emb := by
    show (𝐃[Multiplicative (N →+ ℤ)] ◁ (e.inv ≫ emb)) ≫ (e.inv ▷ X) ≫
      (γ[T, X] : T ⊗ X ⟶ X) = _
    rw [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc, hemb, ← Category.assoc,
      ← tensorHom_def', IsMonHom.mul_hom_assoc]
  have hisoinv : IsIso e.inv.left := ((Over.forget 𝐒).mapIso e).isIso_inv
  have hisohom : IsIso e.hom.left := ((Over.forget 𝐒).mapIso e).isIso_hom
  have hjopen : IsOpenImmersion (e.inv ≫ emb).left := by
    rw [Over.comp_left]
    infer_instance
  obtain ⟨σ, h, p, hσ, hh, hκ, hp, hpm⟩ := exists_affineToricScheme_chart hi X (e.inv ≫ emb) hj q
  have hstr := comp_hom_eq hi (e.inv ≫ emb) h hκ
  obtain ⟨e', he', he'l⟩ := exists_denseTorusScheme_iso hi
  have hiso' : IsIso e'.hom.left := ((Over.forget 𝐒).mapIso e').isIso_hom
  -- the torus in the chart
  have hemb' : e.hom.left ≫ e'.hom.left ≫
      TauCeti.Toric.faceAffineToricSchemeMap hi (hface σ hσ) ≫ h = emb.left :=
    comp_comp_comp_eq _ _ _ h
      ((congrArg (· ≫ TauCeti.Toric.faceAffineToricSchemeMap hi (hface σ hσ)) he'l).trans
        (specMap_submonoidAlgebraMap_comp_face hi _)) hκ
      (congrArg (fun k => k.left) (e.hom_inv_id_assoc emb))
  refine ⟨σ, hσ, h, p, hh, hp, fun x => ?_, hpm, hstr, ?_⟩
  · have hsurj : Function.Surjective (e.hom.left ≫ e'.hom.left) := (e.hom.left ≫ e'.hom.left).surjective
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨(e.hom.left ≫ e'.hom.left) t, h.isOpenEmbedding.injective ?_⟩
      rw [← ht, ← hemb']
      rfl
    · rintro ⟨w, rfl⟩
      obtain ⟨t, rfl⟩ := hsurj w
      refine ⟨t, ?_⟩
      rw [← hemb']
      rfl
  · let c : Over.mk (h ≫ X.hom) ≅ (TauCeti.Toric.affineToricScheme hi σ).asOver 𝐒 :=
      Over.isoMk (Iso.refl _) ((Category.id_comp _).trans hstr.symm)
    let m : Over.mk (h ≫ X.hom) ⟶ X := Over.homMk h rfl
    let f := (TauCeti.Toric.faceAffineToricSchemeMap hi (hface σ hσ)).asOver 𝐒
    have hE : IsMonHom (e.hom ≫ e'.hom) := inferInstance
    have hk : ((e.hom ≫ e'.hom) ≫ f ≫ c.inv) ≫ m = emb := by
      apply Over.OverMorphism.ext
      exact (comp_comp_id_comp _ _ _ h).trans hemb'
    have hmono : Mono m := by
      have h1 : Mono m.left := inferInstanceAs (Mono h)
      exact Over.mono_of_mono_left m
    refine exists_modObj_of_mono m (((e.hom ≫ e'.hom) ▷ _) ≫ (_ ◁ c.hom) ≫
      (γ[(TauCeti.Toric.denseTorusScheme hi).asOver 𝐒,
          (TauCeti.Toric.affineToricScheme hi σ).asOver 𝐒] : _ ⊗ _ ⟶ _) ≫ c.inv) ?_
    have hTint : IsIntegral T.left := by
      have h1 : IsIntegral (𝐃[Multiplicative (N →+ ℤ)] : Over 𝐒).left := isIntegral_torus (N := N)
      have h3 : IrreducibleSpace (𝐃[Multiplicative (N →+ ℤ)] : Over 𝐒).left :=
        irreducibleSpace_of_isIntegral _
      have h2 : Nonempty T.left := ⟨e.inv.left (genericPoint _)⟩
      exact isIntegral_of_isOpenImmersion e.hom.left
    have hYint : IsIntegral (Over.mk (h ≫ X.hom)).left := by
      have h1 := isDomain_submonoidAlgebra (TauCeti.Toric.dualSemigroup hi σ)
      exact inferInstanceAs (IsIntegral (Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative
        (TauCeti.Toric.dualSemigroup hi σ))))))
    have hTne : Nonempty T.left := inferInstance
    have hsep : X.left.IsSeparated := by
      constructor
      rw [← Limits.terminal.comp_from X.hom]
      infer_instance
    have hkopen : IsOpenImmersion ((e.hom ≫ e'.hom) ≫ f ≫ c.inv).left := by
      have h1 : ((e.hom ≫ e'.hom) ≫ f ≫ c.inv).left ≫ h = emb.left :=
        congrArg (fun k => k.left) hk
      have h2 : IsOpenImmersion (((e.hom ≫ e'.hom) ≫ f ≫ c.inv).left ≫ h) := by
        rw [h1]
        infer_instance
      exact IsOpenImmersion.of_comp _ h
    exact over_hom_ext_of_whiskerLeft ((e.hom ≫ e'.hom) ≫ f ≫ c.inv)
      (whiskerLeft_comp_transported_action (e.hom ≫ e'.hom) f (face_equivariant hi _) c m emb
        hemb hk)

end HodgeAtoms
