module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinite_contact_fixed_stabilizer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Limits MarkedCurveSections
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

theorem contact_curve_scalar {S : Scheme.{0}} (G : Grp (Over S)) (Y : Over S)
    [ModObj G.X Y] (D : Y.left.IdealSheafData)
    (hd : Over.homMk D.subschemeι rfl ∈
      (fixedPointFunctor G.X Y).obj (op (Over.mk (D.subschemeι ≫ Y.hom))))
    {K : Type} [Field K] [IsAlgClosed K] (k : pt K ⟶ S)
    {n : ℕ} (ξ : MarkedMapObject Y.hom k n) (hs : PrestableMap.IsStableMap ξ.of.obj)
    (i : Fin n) (hi : ∀ j : ℕ,
      (D.comap (ξ.of.obj.map ≫ pullback.fst Y.hom k)).stalkIdeal
        (ξ.of.obj.curve.marking i (IsLocalRing.closedPoint K)) ≤
      (IsLocalRing.maximalIdeal _) ^ j)
    (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (N : StackFiniteLocallyFreeModule (⟨markedCurveStack.{0} n,hG,hS⟩ : StackInGroupoids))
    (hN : IsPrestableMarkedCotangentRepresentation i hG hS N)
    (x : Family n (pt K)) :
    let P := ξ.of.obj.curve
    let y : (markedCurveStack.{0} n).CoGrothendieck := ⟨pt K,x⟩
    ∀ (e : (familyOf x).space.left.obj ≅ yoneda.obj P.total),
      e.hom ≫ yoneda.map P.toBase = (familyOf x).space.hom.hom →
      (∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x).marking j).hom) →
      ∀ (t : y ⟶ y), t.base = 𝟙 _ →
      ∀ φ : P.total ⟶ P.total,
        e.hom ≫ yoneda.map φ = (familyHom t.fiber).left.hom ≫
          pullback.fst (familyOf x).space.hom.hom (AlgSpace.ofScheme.map t.base).hom ≫ e.hom →
      ∀ g : (yonedaGrp.obj G).obj (op (Over.mk k)),
        φ ≫ ξ.of.obj.map = ξ.of.obj.map ≫ ((TargetPresheafAction.ofModObj G Y).act (Over.mk k) g).hom →
        ∃ (r : K) (l : ℕ), l ≠ 0 ∧ r ^ l = 1 ∧
          ∀ w, N.carrier.val.map t.op w = ((Scheme.ΓSpecIso (.of K)).inv.hom r) • w := by
  intro P y e he me t ht φ hφ g hg
  obtain ⟨c,hc,hc'⟩ := contact_chart_iso P (F := familyOf x) e he me
  obtain ⟨l,hl,h⟩ := stableMap_infiniteContact_fixed_stabilizer_cotangent_pow_eq_one
    G Y D hd k n ξ hs i hi hG hS N hN x c
  have eq : c.hom.1.left.hom ≫ ((familyHom t.fiber).left.hom ≫
        pullback.fst (familyOf x).space.hom.hom (AlgSpace.ofScheme.map t.base).hom) ≫
        c.inv.1.left.hom ≫ yoneda.map ξ.of.obj.map =
      yoneda.map (ξ.of.obj.map ≫ ((TargetPresheafAction.ofModObj G Y).act (Over.mk k) g).hom) := by
    rw [hc, hc', ← Category.assoc _ e.hom, Category.assoc (familyHom t.fiber).left.hom,
      ← hφ, Category.assoc e.hom]
    exact (e.inv_hom_id_assoc _).trans ((yoneda.map_comp _ _).symm.trans (congrArg yoneda.map hg))
  obtain ⟨r,hr,hw⟩ := h g t ht eq
  exact ⟨r,l,hl,hr,hw⟩

end HodgeAtoms.Stack
