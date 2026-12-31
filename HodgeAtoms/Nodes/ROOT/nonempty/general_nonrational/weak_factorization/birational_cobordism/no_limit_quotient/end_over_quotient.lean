module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.overlap_isomorphism

/-!
# Geometric quotients of the set without a limit lie over the good quotient

Let the rank-one torus act on a normal variety with an affine good quotient `Q`. Every geometric
quotient of the open set of points without a limit at a given end has a morphism to `Q` through
which the quotient morphism factors.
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
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

/-- If `θ` identifies the images of two morphisms `p` and `p'` from `U` after composition with a
split epimorphism `k`, then a factorization of `t` through `p'` gives one through `p`. -/
private theorem comp_eq_of_transfer {C : Type*} [Category C] {U W P P' Y' Y T : C} {p : U ⟶ P}
    {p' : U ⟶ Y} {d : U ⟶ W} {k : W ⟶ U} (hd : d ≫ k = 𝟙 U) {a : P ⟶ P'} {b : Y' ⟶ Y} {θ : P' ⟶ Y'}
    {r₂ : W ⟶ Y'} (h₁ : (k ≫ p ≫ a) ≫ θ = r₂) (h₂ : r₂ ≫ b = k ≫ p') {r : Y ⟶ T} {t : U ⟶ T}
    (h₃ : p' ≫ r = t) : p ≫ a ≫ θ ≫ b ≫ r = t := by
  have h₄ : k ≫ p ≫ a ≫ θ ≫ b = k ≫ p' := by
    rw [← h₂, ← h₁]
    simp only [Category.assoc]
  have h₅ : p ≫ a ≫ θ ≫ b = p' := by
    have h₆ := congrArg (d ≫ ·) h₄
    simpa only [← Category.assoc d k, hd, Category.id_comp] using h₆
  rw [← h₃, ← h₅]
  simp only [Category.assoc]

variable [IsAlgClosed K]

/-- Let `V` be a normal variety over an algebraically closed field of characteristic zero with an
action of the rank-one split torus and an affine good quotient `q : V ⟶ Q` for the multiplicative
group, and let `U` be the nonempty open set of points without a limit at the end `e`. If
`p : U ⟶ P` is a geometric quotient, then the restriction of `q` to `U` factors through `p` by a
separated morphism `P ⟶ Q`. -/
theorem exists_comp_eq_of_geometricQuotient_of_no_limit [CharZero K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (Q : Over (Spec (CommRingCat.of K))) [IsSeparated Q.hom] (q : Over.mk v ⟶ Q)
    (hq : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
      act.smul ≫ q = snd 𝔾 (Over.mk v) ≫ q)
    (hgood : affineGoodQuotient 𝔾 (Over.mk v) Q
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) q hq) (e : Bool) {U : V.Opens}
    (hU : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 e U)
    (hne : (U : Set V).Nonempty)
    (stable : let := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ U → (u • y).val ∈ U)
    {P : Scheme} (y : P ⟶ Spec (CommRingCat.of K)) (p : Over.mk (U.ι ≫ v) ⟶ Over.mk y)
    (geometric : (quotients v normal).2.2.1 U stable y p) :
    ∃ r : Over.mk y ⟶ Q, IsSeparated r.left ∧
      p ≫ r = (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v) ≫ q := by
  obtain ⟨Y, y', p', r, geometric', -, -, hr, -, -⟩ :=
    exists_geometricQuotient_of_no_limit v normal Q q hq hgood e hU hne stable
  obtain ⟨-, hsep, -, -, -, hp, -⟩ := (quotients_geometric_iff v normal U stable y p).mp geometric
  obtain ⟨-, -, -, -, -, hp', -⟩ :=
    (quotients_geometric_iff v normal U stable y' p').mp geometric'
  have hO : ((⊤ : P.Opens) : Set P) = p.left '' {x : U.toScheme | x.val ∈ U} :=
    Set.Subset.antisymm (fun z _ => (hp.surjective z).elim fun x hx =>
      (Set.mem_image _ _ _).mpr (Exists.intro x (And.intro x.2 hx))) fun _ _ => trivial
  have hO' : ((⊤ : Y.Opens) : Set Y) = p'.left '' {x : U.toScheme | x.val ∈ U} :=
    Set.Subset.antisymm (fun z _ => (hp'.surjective z).elim fun x hx =>
      (Set.mem_image _ _ _).mpr (Exists.intro x (And.intro x.2 hx))) fun _ _ => trivial
  let k : (U ⊓ U).toScheme ⟶ U.toScheme := V.homOfLE inf_le_left
  have htop : ∀ {A : Scheme} {B : Scheme} (g : B ⟶ A), (g ≫ A.topIso.inv) ≫ (⊤ : A.Opens).ι = g :=
    fun {A B} g => (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) A.topIso.inv_hom_id).trans (Category.comp_id g))
  obtain ⟨θ, hθ⟩ := exists_overlap_iso v normal U U stable stable y y' p p' geometric geometric'
    ⊤ hO ⊤ hO' (k ≫ p.left ≫ P.topIso.inv) (by rw [← Category.assoc, htop])
    (k ≫ p'.left ≫ Y.topIso.inv) (by rw [← Category.assoc, htop])
  have hd : V.homOfLE (le_inf le_rfl le_rfl : U ≤ U ⊓ U) ≫ k = 𝟙 _ := by
    rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl]
  have hcomp : p.left ≫ P.topIso.inv ≫ θ.hom.left ≫ (⊤ : Y.Opens).ι ≫ r.left = U.ι ≫ q.left :=
    comp_eq_of_transfer hd hθ (by rw [← Category.assoc, htop]) (congrArg Over.Hom.left hr)
  have hover : (P.topIso.inv ≫ θ.hom.left ≫ (⊤ : Y.Opens).ι ≫ r.left) ≫ Q.hom = y := by
    have h₁ : θ.hom.left ≫ (⊤ : Y.Opens).ι ≫ y' = (⊤ : P.Opens).ι ≫ y := Over.w θ.hom
    have h₂ : r.left ≫ Q.hom = y' := Over.w r
    rw [Category.assoc, Category.assoc, Category.assoc, h₂, h₁, ← Category.assoc]
    exact (congrArg (· ≫ y) P.topIso.inv_hom_id).trans (Category.id_comp y)
  refine ⟨Over.homMk _ hover, ?_, Over.OverMorphism.ext hcomp⟩
  have h₃ : IsSeparated ((P.topIso.inv ≫ θ.hom.left ≫ (⊤ : Y.Opens).ι ≫ r.left) ≫ Q.hom) := by
    rw [hover]
    exact hsep
  exact @IsSeparated.of_comp _ _ _ _ Q.hom h₃

end HodgeAtoms
