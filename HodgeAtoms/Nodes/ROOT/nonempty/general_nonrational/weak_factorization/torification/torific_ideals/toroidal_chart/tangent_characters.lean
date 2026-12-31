module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Algebra.MvPolynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.tangent_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.stalk_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

/-!
# Characters of a stabilizer on the tangent space from weighted étale coordinates

If the characters of the stabilizers on the tangent spaces of a smooth variety with an action of the
multiplicative group all occur among given integers `c j`, then the weights of étale coordinates at
a point agree on the stabilizer of the point with some of the `c j`.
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

/-- Let `V` be an affine invariant open subscheme of a smooth variety `B` with an action of the
rank-one torus, with functions `z k` of weights `w k` that are the coordinates of an étale morphism
to affine space. If the integers `c j` cover the characters of all stabilizers on the tangent
spaces of `B`, then for every rational point `q` of `V` and every index `i` there is `j` such that
`w i` and `c j` agree on the stabilizer of `q`. -/
theorem exists_zpow_eq_of_coversTangentCharacters [IsAlgClosed K] [CharZero K] {B : Scheme}
    (b : B ⟶ Spec (CommRingCat.of K)) [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b]
    [QuasiCompact b] [Smooth b]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)] {N : ℕ} (c : Fin N → ℤ)
    (hc : (torificIdeals K).2.2.1 B b N c) (V : Over (Spec (CommRingCat.of K))) [IsAffine V.left]
    [actV : ModObj (Grp.X (multiplicativeGroupScheme K)) V] (i : V ⟶ Over.mk b)
    [IsOpenImmersion i.left]
    (hi : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
      IsModHom 𝔾 i)
    {n : ℕ} (z : Fin n → Γ(V.left, ⊤)) (w : Fin n → ℤ) (hz : ∀ k, IsWeightFunction K V (w k) (z k))
    (h : V.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) K))) [Etale h]
    (hh : h ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))) = V.hom)
    (hhz : ∀ k, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X k)) = z k)
    (q : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ V) (k : Fin n) :
    ∃ j, ∀ t : Kˣ, (∀ s : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ 𝔾,
      multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K)
        (toUnit (Scheme.asOver (Spec (CommRingCat.of K)) (Spec (CommRingCat.of K))) ≫ s) = t →
      q ≫ (TauCeti.translation V s).hom = q) → t ^ w k = t ^ c j := by
  let pt : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  let P : closedPoints B := closedPointEquiv b (q ≫ i)
  obtain ⟨_, _, _, _, hconst, hres, hφ⟩ := exists_stalk_coordinates b V i hi z w hz h hh hhz q P rfl
  obtain ⟨D, hD⟩ := exists_coordinate_derivation (K := K) (O := B.presheaf.stalk P.val) k
  obtain ⟨v, hv⟩ := exists_cotangent_functional D
  have hv0 : v ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := hres (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X k))
    have h1 := hv ⟨_, hc⟩
    rw [h0, LinearMap.zero_apply, map_sub, D.map_algebraMap, sub_zero, hD, ite_eq_left rfl] at h1
    exact zero_ne_one h1
  let := ClosedPointAction.action b
  have hψ : ∀ t : MulAction.stabilizer Kˣ P,
      (translation b t.val).hom.left P.val = P.val := fun t =>
    (translation_apply b t.val P).symm.trans (congrArg Subtype.val t.property)
  let χ : MulAction.stabilizer Kˣ P →* Kˣ :=
    (zpowGroupHom (w k)).comp (Subgroup.subtype _)
  obtain ⟨j, hj⟩ : ∃ j, ∀ t : MulAction.stabilizer Kˣ P, χ t = t.val ^ c j := by
    refine hc P χ ⟨v, hv0, fun t => ?_⟩
    dsimp only
    intro ω
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ ω
    refine (congrArg v (Ideal.mapCotangent_toCotangent _ _ _ _ y)).trans ?_
    erw [hv, hv]
    obtain ⟨hφK, hφζ, hm⟩ := hφ t.val (hψ t)
    let φ' : B.presheaf.stalk P.val →ₐ[K] B.presheaf.stalk P.val :=
      { (eqToHom (congrArg B.presheaf.stalk (hψ t).symm) ≫
          (translation b t.val).hom.left.stalkMap P.val).hom with commutes' := hφK }
    refine (derivation_map_of_weights hres φ' hm (fun l => ((t.val ^ w l : Kˣ) : K)) hφζ k D hD
      y.1).trans ?_
    rw [Algebra.smul_def]
    exact congrArg (fun a => IsLocalRing.residue _ a * D y.1) (hconst _)
  refine ⟨j, fun t ht => ?_⟩
  obtain ⟨s, hs, -⟩ := exists_groupPoint_of_unit K t
  have hq : q ≫ (TauCeti.translation V s).hom = q := ht s ((hs K).trans (Units.ext rfl))
  have hmem : t ∈ MulAction.stabilizer Kˣ P := by
    rw [MulAction.mem_stabilizer_iff]
    apply Subtype.ext
    rw [translation_apply]
    have h1 : (q ≫ i) ≫ (translation b t).hom = q ≫ i := by
      rw [Category.assoc, ← translation_comp_of_gmToSplit b V i hi s t hs, ← Category.assoc, hq]
    exact congrArg (fun f => f.left.base pt) h1
  exact hj ⟨t, hmem⟩

end HodgeAtoms
