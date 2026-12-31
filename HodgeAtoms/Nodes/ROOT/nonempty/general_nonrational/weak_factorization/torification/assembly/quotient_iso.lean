module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.of_sectionwise
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.sectionwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.of_geometric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api

/-!
# Geometric quotients of the set without a limit and isomorphisms of the target
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Let the rank-one torus act on a normal variety with an affine invariant morphism to a separated
scheme. A geometric quotient of the open set of points without a limit at one end, followed by an
isomorphism, is again a geometric quotient. -/
theorem geometricQuotient_comp_iso [CharZero K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (Q : Over (Spec (CommRingCat.of K))) [IsSeparated Q.hom] (q : Over.mk v ⟶ Q)
    [IsAffineHom q.left] (hinv : γ[𝐆, Over.mk v] ≫ q = snd 𝐆 (Over.mk v) ≫ q) (e : Bool)
    {U : V.Opens}
    (hU : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 e U)
    (stable : let := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ U → (u • y).val ∈ U)
    {Y Y' : Scheme} (y : Y ⟶ Spec (CommRingCat.of K)) (p : Over.mk (U.ι ≫ v) ⟶ Over.mk y)
    (geometric : (quotients v normal).2.2.1 U stable y p) (y' : Y' ⟶ Spec (CommRingCat.of K))
    [IsIntegral Y'] [IsSeparated y'] [LocallyOfFiniteType y'] [QuasiCompact y']
    (k : Over.mk y ≅ Over.mk y') : (quotients v normal).2.2.1 U stable y' (p ≫ k.hom) := by
  obtain ⟨⟨actU, hp, hgood, -⟩, -⟩ := affineGoodQuotient_of_geometricQuotient_of_no_limit v normal Q
    q hinv e hU stable y p geometric
  have haff : IsAffineHom p.left := hgood.1
  have hsurj : Surjective p.left := hgood.2.1
  obtain ⟨-, -, -, -, inv, hq, horb, hiso⟩ :=
    (quotients_geometric_iff v normal U stable y p).mp geometric
  let act := openAction v U stable
  let κ : Y ⟶ Y' := k.hom.left
  let κ' : Y' ⟶ Y := k.inv.left
  have hκ : IsIso κ := inferInstanceAs (IsIso k.hom.left)
  have hκ' : IsIso κ' := inferInstanceAs (IsIso k.inv.left)
  have h1 : ∀ x : Y, κ' (κ x) = x := fun x =>
    congrArg (fun f : Over.mk y ⟶ Over.mk y => f.left x) k.hom_inv_id
  have h2 : ∀ x : Y', κ (κ' x) = x := fun x =>
    congrArg (fun f : Over.mk y' ⟶ Over.mk y' => f.left x) k.inv_hom_id
  have hsec := invariantFunctions_sectionwise 𝐆 (Over.mk (U.ι ≫ v)) (Over.mk y) p
    (congrArg Over.Hom.left inv) hiso
  have inv' : γ[𝐆, Over.mk (U.ι ≫ v)] ≫ p ≫ k.hom = snd 𝐆 (Over.mk (U.ι ≫ v)) ≫ p ≫ k.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ k.hom) inv).trans (Category.assoc _ _ _))
  have haff' : IsAffineHom (p ≫ k.hom).left := inferInstanceAs (IsAffineHom (p.left ≫ κ))
  have hsurj' : Surjective (p ≫ k.hom).left := inferInstanceAs (Surjective (p.left ≫ κ))
  have happ : ∀ (O : Y'.Opens) (t : Γ(Y', O)),
      (p ≫ k.hom).left.app O t = p.left.app (κ ⁻¹ᵁ O) (κ.app O t) := fun O t =>
    congrArg (fun f => f t) (Scheme.Hom.comp_app p.left κ O)
  have hbij : ∀ O : Y'.Opens, Function.Bijective (κ.app O) := fun O =>
    ConcreteCategory.bijective_of_isIso (κ.app O)
  have hgood' := affineGoodQuotient_of_sectionwise 𝐆 (Over.mk (U.ι ≫ v)) (Over.mk y') (p ≫ k.hom)
    (congrArg Over.Hom.left inv') haff' hsurj' fun O => by
      refine ⟨fun a a' h => (hbij O).1 ((hsec (κ ⁻¹ᵁ O)).1 ?_), fun s hs => ?_⟩
      · exact (happ O a).symm.trans (h.trans (happ O a'))
      · obtain ⟨t, ht⟩ := (hsec (κ ⁻¹ᵁ O)).2 s hs
        obtain ⟨t', rfl⟩ := (hbij O).2 t
        exact ⟨t', (happ O t').trans ht⟩
  refine (quotients_geometric_iff v normal U stable y' (p ≫ k.hom)).mpr
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inv', ?_, fun z => ?_, hgood'.2.2⟩
  · exact κ.homeomorph.isQuotientMap.comp hq
  · have hz : IsClosed ({κ' z.val} : Set Y) := by
      rw [← Set.image_singleton]
      exact κ'.homeomorph.isClosedMap _ z.2
    obtain ⟨x, hx, ho⟩ := horb ⟨κ' z.val, hz⟩
    refine ⟨x, (congrArg κ hx).trans (h2 _), Eq.trans ?_ ho⟩
    ext w
    refine ⟨fun h => ?_, fun h => (congrArg κ h).trans (h2 _)⟩
    exact (h1 _).symm.trans (congrArg κ' (show κ (p.left w.val) = z.val from h))

end HodgeAtoms
