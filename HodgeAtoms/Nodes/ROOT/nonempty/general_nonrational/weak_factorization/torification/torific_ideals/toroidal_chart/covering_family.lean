module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.monomial_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.stalk_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.tangent_weights
import Mathlib.Data.Fintype.EquivFin

/-!
# Finitely many integers cover the characters of all stabilizers on the tangent spaces
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) ψ₁

/-- Let the rank-one torus act on a smooth variety `B` over `ℂ` with an affine good quotient. Then
there are finitely many integers that cover the characters of the stabilizers of all closed points
on the tangent spaces of `B`: the weights of finitely many étale coordinate charts. -/
theorem exists_coversTangentCharacters {B : Scheme}
    (b : B ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b]
    [QuasiCompact b] [Smooth b]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk b)]
    [actB : ModObj (Grp.X (multiplicativeGroupScheme ℂ)) (Over.mk b)]
    (hactB : actB = Mod.scalarRestriction (gmHom).hom.hom (Over.mk b))
    (Q : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Q.left] [LocallyOfFiniteType Q.hom]
    (p : Over.mk b ⟶ Q) (hp : actB.smul ≫ p = snd 𝔾 (Over.mk b) ≫ p)
    (hgood : affineGoodQuotient 𝔾 (Over.mk b) Q actB p hp) :
    ∃ (N : ℕ) (c : Fin N → ℤ), (torificIdeals ℂ).2.2.1 B b N c := by
  have h1 : IsIntegral (Over.mk b).left := ‹IsIntegral B›
  have h2 : IsSeparated (Over.mk b).hom := ‹IsSeparated b›
  have h3 : LocallyOfFiniteType (Over.mk b).hom := ‹LocallyOfFiniteType b›
  have h4 : Smooth (Over.mk b).hom := ‹Smooth b›
  -- weighted étale coordinates near every closed point
  have H : ∀ x : closedPoints B, ∃ (O : B.Opens) (n : ℕ) (w : Fin n → ℤ), x.val ∈ O ∧
      ∀ y : closedPoints B, y.val ∈ O → ∃ (V : Over 𝐒) (_ : IsAffine V.left) (_ : ModObj 𝔾 V)
        (i : V ⟶ Over.mk b) (_ : IsOpenImmersion i.left)
        (_ : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b); IsModHom 𝔾 i)
        (z : Fin n → Γ(V.left, ⊤)) (_ : ∀ k, IsWeightFunction ℂ V (w k) (z k))
        (h : V.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))) (_ : Etale h)
        (_ : h ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = V.hom)
        (_ : ∀ k, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X k)) = z k)
        (q : 𝟙_ (Over 𝐒) ⟶ V), closedPointEquiv b (q ≫ i) = y := by
    intro x
    obtain ⟨V, QV, c₁, -, -, -, -, -, actV, i, j, π, -, q, n, z, w, -, -, -, -, -, -, -, -, -, -, -,
      h, -, -, -, -, hi, hio, -, hsq, -, hqp, hz, -, hhe, hhS, hhz, -⟩ :=
      exists_monomial_chart (Over.mk b) Q p hp hgood x.val (mem_closedPoints_iff.mp x.2)
    have hxi : x.val ∈ Set.range i.left := by
      obtain ⟨s⟩ := (inferInstanceAs (Nonempty (PrimeSpectrum ℂ)) :
        Nonempty (𝟙_ (Over 𝐒)).left)
      obtain ⟨c, hc, -⟩ := Scheme.exists_preimage_of_isPullback hsq x.val ((q ≫ π).left s)
        (hqp s).symm
      exact ⟨c, hc⟩
    let i₀ : V.left ⟶ B := i.left
    have hio₀ : IsOpenImmersion i₀ := hio
    refine ⟨i₀.opensRange, n, w, hxi, fun y hy => ?_⟩
    let y₀ : 𝟙_ (Over 𝐒) ⟶ Over.mk b := (closedPointEquiv b).symm y
    have hy₀ : closedPointEquiv b y₀ = y := (closedPointEquiv b).apply_symm_apply y
    have hyr : Set.range y₀.left ⊆ Set.range i₀ := by
      rintro _ ⟨s, rfl⟩
      have h5 : y₀.left s = y.val := by
        rw [Subsingleton.elim (α := PrimeSpectrum ℂ) s (IsLocalRing.closedPoint ℂ)]
        exact (closedPointEquiv_val b y₀).symm.trans (congrArg Subtype.val hy₀)
      rw [h5]
      exact hy
    let q' : 𝟙_ (Over 𝐒) ⟶ V := Over.homMk (IsOpenImmersion.lift i₀ y₀.left hyr) (by
      have h5 : i₀ ≫ b = V.hom := Over.w i
      rw [← h5, ← Category.assoc, IsOpenImmersion.lift_fac]
      exact Over.w y₀)
    have hq' : q' ≫ i = y₀ := Over.OverMorphism.ext (IsOpenImmersion.lift_fac i₀ y₀.left hyr)
    subst hactB
    exact ⟨V, c₁, actV, i, hio, hi, z, hz, h, hhe, hhS, hhz, q', (congrArg _ hq').trans hy₀⟩
  choose O n w hO hchart using H
  -- finitely many of them cover
  have hcover : (Set.univ : Set B) ⊆ ⋃ x : closedPoints B, (O x : Set B) := by
    by_contra hne
    obtain ⟨y, -, hy⟩ := Set.not_subset.mp hne
    have hcl : IsClosed (⋃ x : closedPoints B, (O x : Set B))ᶜ :=
      (isOpen_iUnion fun x => (O x).isOpen).isClosed_compl
    have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace b
    obtain ⟨z, hz, hzc⟩ := hcl.exists_closed_singleton ⟨y, hy⟩
    exact hz (Set.mem_iUnion.mpr ⟨⟨z, mem_closedPoints_iff.mpr hzc⟩, hO _⟩)
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace b
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : closedPoints B => (O x : Set B))
    (fun x => (O x).isOpen) hcover
  let e := Fintype.equivFin (Σ x : F, Fin (n x.val))
  refine ⟨_, fun k => w (e.symm k).1.val (e.symm k).2, ?_⟩
  intro y χ ⟨v, hv0, hv⟩
  obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y.val))
  obtain ⟨V, _, _, i, _, hi, z, hz, h, _, hhS, hhz, q, hq⟩ := hchart x y hyx
  obtain ⟨_, _, _, _, hconst, hres, hφ⟩ :=
    exists_stalk_coordinates b V i hi z (w x) hz h hhS hhz q y hq
  obtain ⟨l, a, hm, hne⟩ := exists_coordinate_ne_zero (K := ℂ) (n := n x) hres hv0
  refine ⟨e ⟨⟨x, hxF⟩, l⟩, fun t => ?_⟩
  have hψ : (translation b t.val).hom.left y.val = y.val :=
    (translation_apply b t.val y).symm.trans (congrArg Subtype.val t.property)
  obtain ⟨hφK, hφw, hφm⟩ := hφ t.val hψ
  let φ' : B.presheaf.stalk y.val →ₐ[ℂ] B.presheaf.stalk y.val :=
    { (eqToHom (congrArg B.presheaf.stalk hψ.symm) ≫
        (translation b t.val).hom.left.stalkMap y.val).hom with commutes' := hφK }
  beta_reduce
  rw [e.symm_apply_apply]
  refine Units.ext (eigenvalue_eq_of_scaled φ' hφm (hφw l) hm v hne ?_)
  let ζ : IsLocalRing.maximalIdeal (B.presheaf.stalk y.val) := ⟨_, hm⟩
  refine Eq.trans ?_ ((hv t ((IsLocalRing.maximalIdeal _).toCotangent ζ)).trans ?_)
  · refine Eq.symm ?_
    exact congrArg v (Ideal.mapCotangent_toCotangent _ _ _ _ ζ)
  · exact congrArg (fun r => IsLocalRing.residue _ r * _) (hconst _).symm

end HodgeAtoms
