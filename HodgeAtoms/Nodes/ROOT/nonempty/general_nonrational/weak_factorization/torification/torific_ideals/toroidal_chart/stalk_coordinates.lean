module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.stalk_translation

/-!
# The action of a stabilizer on the local ring in weighted étale coordinates
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

/-- Let the rank-one torus act on a variety `B`, and let `i : V ⟶ B` be equivariant for the
multiplicative group. Then `i` commutes with the translations by a unit `t`. -/
theorem translation_comp_of_gmToSplit [IsAlgClosed K] {B : Scheme}
    (b : B ⟶ Spec (CommRingCat.of K)) [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b]
    [QuasiCompact b]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
    (V : Over (Spec (CommRingCat.of K)))
    [ModObj (Grp.X (multiplicativeGroupScheme K)) V] (i : V ⟶ Over.mk b)
    (hi : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
      IsModHom 𝔾 i) (s : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ 𝔾) (t : Kˣ)
    (hs : ∀ (C : Type) [CommRing C] [Algebra K C],
      multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C)
        (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) (Spec (CommRingCat.of K))) ≫ s) =
        Units.map (algebraMap K C).toMonoidHom t) :
    (TauCeti.translation V s).hom ≫ i = i ≫ (translation b t).hom := by
  let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
  have : IsModHom 𝔾 i := hi
  rw [← translation_gmToSplit K b s t ((hs K).trans (Units.ext rfl)),
    TauCeti.comp_translation_hom]
  have h2 : (TauCeti.translation V s).hom = (toUnit V ≫ s) • 𝟙 V := by
    rw [← TauCeti.comp_translation_hom, Category.id_comp]
  rw [h2, Hom.smul_def, Hom.smul_def, Category.assoc, IsModHom.smul_hom]
  erw [lift_whiskerLeft_assoc]
  rw [Category.id_comp]

/-- Let the rank-one torus act on a variety `B`, let `V` be an affine scheme with an equivariant open
immersion into `B`, and let `z l` be functions on `V` of weights `w l` which are the coordinates of
an étale morphism to affine space. At a rational point of `V` the local ring of `B` is formally étale
over the polynomial ring, every element is a constant modulo the maximal ideal, and a unit `t` that
fixes the point acts on the local ring by scaling the `l`-th coordinate by `t ^ w l`. -/
theorem exists_stalk_coordinates [IsAlgClosed K] {B : Scheme}
    (b : B ⟶ Spec (CommRingCat.of K)) [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b]
    [QuasiCompact b]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
    (V : Over (Spec (CommRingCat.of K))) [IsAffine V.left]
    [actV : ModObj (Grp.X (multiplicativeGroupScheme K)) V] (i : V ⟶ Over.mk b)
    [IsOpenImmersion i.left]
    (hi : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
      IsModHom 𝔾 i)
    {n : ℕ} (z : Fin n → Γ(V.left, ⊤)) (w : Fin n → ℤ) (hz : ∀ k, IsWeightFunction K V (w k) (z k))
    (h : V.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) K))) [Etale h]
    (hh : h ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))) = V.hom)
    (hhz : ∀ k, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X k)) = z k)
    (q : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ V) (p : closedPoints B)
    (hp : closedPointEquiv b (q ≫ i) = p) :
    ∃ (_ : Algebra K (B.presheaf.stalk p.val))
      (_ : Algebra (MvPolynomial (Fin n) K) (B.presheaf.stalk p.val))
      (_ : IsScalarTower K (MvPolynomial (Fin n) K) (B.presheaf.stalk p.val))
      (_ : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (B.presheaf.stalk p.val)),
      (∀ a : K, algebraMap K (B.presheaf.stalk p.val) a =
        b.stalkMap p.val (StructureSheaf.toStalk (CommRingCat.of K) (b p.val) a)) ∧
      (∀ y : B.presheaf.stalk p.val,
        ∃ a : K, y - algebraMap K _ a ∈ IsLocalRing.maximalIdeal (B.presheaf.stalk p.val)) ∧
      ∀ (t : Kˣ) (hψ : (translation b t).hom.left p.val = p.val),
        let φ : B.presheaf.stalk p.val ⟶ B.presheaf.stalk p.val :=
          eqToHom (congrArg B.presheaf.stalk hψ.symm) ≫ (translation b t).hom.left.stalkMap p.val
        (∀ a : K, φ (algebraMap K _ a) = algebraMap K _ a) ∧
        (∀ l, φ (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X l)) =
          algebraMap K _ ((t ^ w l : Kˣ) : K) *
            algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X l)) ∧
        ∀ y ∈ IsLocalRing.maximalIdeal (B.presheaf.stalk p.val),
          φ y ∈ IsLocalRing.maximalIdeal (B.presheaf.stalk p.val) := by
  subst hp
  let pt : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  let x : V.left := q.left.base pt
  -- the open immersion as a morphism to `B`
  let i₀ : V.left ⟶ B := i.left
  have : IsOpenImmersion i₀ := ‹IsOpenImmersion i.left›
  -- the local ring at the point, as an algebra over the ground field
  let ρ : K →+* B.presheaf.stalk (i₀ x) :=
    (StructureSheaf.toStalk (CommRingCat.of K) (b (i₀ x)) ≫ b.stalkMap (i₀ x)).hom
  let algK : Algebra K (B.presheaf.stalk (i₀ x)) := ρ.toAlgebra
  have hib : i₀ ≫ b = V.hom := Over.w i
  have hρ : ∀ c : K, i₀.stalkMap x (ρ c) =
      V.left.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
        (V.hom.appTop ((Scheme.ΓSpecIso _).inv c)) := fun c => by
    rw [← hib]
    exact stalkMap_constant_germ i₀ b x c
  have hinj : Function.Injective (i₀.stalkMap x) :=
    (ConcreteCategory.bijective_of_isIso (i₀.stalkMap x)).injective
  -- the étale coordinates in the local ring
  let θ : MvPolynomial (Fin n) K →+* B.presheaf.stalk (i₀ x) :=
    (inv (i₀.stalkMap x)).hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) K))).inv ≫ h.appTop ≫
        V.left.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)).hom
  have hθ : ∀ f, i₀.stalkMap x (θ f) = V.left.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
      (h.appTop ((Scheme.ΓSpecIso _).inv f)) := fun f =>
    ConcreteCategory.congr_hom (IsIso.inv_hom_id (i₀.stalkMap x)) _
  let algP : Algebra (MvPolynomial (Fin n) K) (B.presheaf.stalk (i₀ x)) := θ.toAlgebra
  have hθC : ∀ c : K, θ (MvPolynomial.C c) = ρ c := fun c => by
    apply hinj
    rw [hθ, hρ, ← hh, Scheme.Hom.comp_appTop]
    congr 1
    exact congrArg h.appTop (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))) c)
  have tower : IsScalarTower K (MvPolynomial (Fin n) K) (B.presheaf.stalk (i₀ x)) :=
    IsScalarTower.of_algebraMap_eq fun c => (hθC c).symm
  have etale : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (B.presheaf.stalk (i₀ x)) := by
    have h1 := formallyEtale_germ_of_etale (A := CommRingCat.of (MvPolynomial (Fin n) K)) h x
    have h2 : (inv (i₀.stalkMap x)).hom.FormallyEtale := by
      let := (inv (i₀.stalkMap x)).hom.toAlgebra
      exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId
        (V.left.presheaf.stalk x) (B.presheaf.stalk (i₀ x)))
        (ConcreteCategory.bijective_of_isIso (inv (i₀.stalkMap x))))
    exact h1.comp h2
  have hres : ∀ y : B.presheaf.stalk (i₀ x),
      ∃ c : K, y - algebraMap K _ c ∈ IsLocalRing.maximalIdeal (B.presheaf.stalk (i₀ x)) := by
    have hs : (q.left ≫ i₀) ≫ b = 𝟙 _ := by
      rw [Category.assoc, hib]
      exact Over.w q
    exact exists_sub_constant_mem_maximalIdeal b (q.left ≫ i₀) hs pt
  have hζ : ∀ l, i₀.stalkMap x (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X l)) =
      V.left.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (z l) := fun l => by
    rw [← hhz l]
    exact hθ _
  refine ⟨algK, algP, tower, etale, fun _ => rfl, hres, ?_⟩
  intro t hψ
  obtain ⟨s, hs, -⟩ := exists_groupPoint_of_unit K t
  let φ : B.presheaf.stalk (i₀ x) ⟶ B.presheaf.stalk (i₀ x) :=
    eqToHom (congrArg B.presheaf.stalk hψ.symm) ≫
      (translation b t).hom.left.stalkMap (i₀ x)
  have hα : (TauCeti.translation V s).hom.left ≫ i₀ =
      i₀ ≫ (translation b t).hom.left :=
    congrArg (fun f => f.left) (translation_comp_of_gmToSplit b V i hi s t hs)
  have hφ : ∀ (ζ : B.presheaf.stalk (i₀ x)) (a : Γ(V.left, ⊤)),
      i₀.stalkMap x ζ = V.left.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) a →
      i₀.stalkMap x (φ ζ) = V.left.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
        ((TauCeti.translation V s).hom.left.appTop a) :=
    fun ζ a ha => stalkMap_germ_of_equivariant i₀ (TauCeti.translation V s).hom.left
      (translation b t).hom.left hα x hψ a ζ ha
  have hconst : ∀ c : K, (TauCeti.translation V s).hom.left.appTop
      (V.hom.appTop ((Scheme.ΓSpecIso _).inv c)) = V.hom.appTop ((Scheme.ΓSpecIso _).inv c) := by
    intro c
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Over.w]
  have hφK : ∀ c : K, φ (ρ c) = ρ c := fun c => by
    apply hinj
    rw [hφ _ _ (hρ c), hconst, hρ]
  have hφζ : ∀ l, φ (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X l)) =
      algebraMap K _ ((t ^ w l : Kˣ) : K) *
        algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X l) := fun l => by
    apply hinj
    rw [hφ _ _ (hζ l), translation_unitPoint_appTop K V s t hs (hz l), map_mul, map_mul]
    erw [hρ, hζ]
  have hlocal : IsLocalHom φ.hom := by
    have hEqToHom : ∀ {R S : CommRingCat} (e : R = S), IsLocalHom (eqToHom e).hom := by
      rintro R _ rfl
      change IsLocalHom (RingHom.id _)
      infer_instance
    have h1 := hEqToHom (congrArg B.presheaf.stalk hψ.symm)
    have h2 : IsLocalHom ((translation b t).hom.left.stalkMap (i₀ x)).hom :=
      inferInstance
    exact ⟨fun a ha => h1.map_nonunit a (h2.map_nonunit _ ha)⟩
  have hm : ∀ y ∈ IsLocalRing.maximalIdeal (B.presheaf.stalk (i₀ x)),
      φ.hom y ∈ IsLocalRing.maximalIdeal (B.presheaf.stalk (i₀ x)) :=
    fun y hy hu => hy (hlocal.map_nonunit y hu)
  exact ⟨hφK, hφζ, hm⟩

end HodgeAtoms
