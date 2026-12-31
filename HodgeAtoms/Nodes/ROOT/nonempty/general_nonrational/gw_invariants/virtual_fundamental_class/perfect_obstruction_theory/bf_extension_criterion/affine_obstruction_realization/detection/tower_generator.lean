module

import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonArrow
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.resolution_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_generator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.square_paste.api
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangle

public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

universe u

local notation "P(" f ")" => cotangentSimplicialModuleOfSheafMap f
set_option quotPrecheck false in
local notation "X(" f "," n ")" =>
  ((AlgebraicTopology.alternatingFaceMapComplex _).obj (P(f))).extendXIso ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f n)

set_option backward.isDefEq.respectTransparency false in
/-- Effect of the change of total ring on the polynomial differentials. -/
theorem affineObstruction_tower_generator
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B D : Sheaf J CommRingCat.{u}} (f : A ⟶ B) (b : B ⟶ D) :
    let r := f ≫ b
    ∃ (c : cotangentCochainComplexOfSheafMap f ≅ cotangentComplex.{u,u,u} J f)
      (v : cotangentCochainComplexOfSheafMap r ≅ cotangentComplex.{u,u,u} J r),
      ∀ (n : ℕ) (V : C)
        (x : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋n⦌)).left.right.obj (op V)),
        (((X(f,n)).inv ≫ c.hom.f (-(n : ℤ)) ≫
          (squareCotangentComplexMap (towerBaseChangeSquare.{u,u,u} J f b)).f (-(n : ℤ))).val.app
            (op V) (cotangentSheafGenerator f n V x) :
              (cotangentComplex.{u,u,u} J r).X (-(n : ℤ)) |>.val.obj (op V)) =
        ((X(r,n)).inv ≫ v.hom.f (-(n : ℤ))).val.app (op V)
          (cotangentSheafGenerator r n V
            ((PresheafPolynomial.stageEquiv r.hom (op V) (n+1)).symm
              (TauCeti.PolynomialResolution.map ((𝟙 A : A ⟶ A).hom.app (op V)).hom
                (b.hom.app (op V)).hom (n+1)
                (PresheafPolynomial.stageEquiv f.hom (op V) (n+1) x)))) := by
  intro r
  obtain ⟨h, q, c, hq, hc⟩ := cotangentComplexComparison_generators f
  obtain ⟨h', q', v, hq', hv⟩ := cotangentComplexComparison_generators r
  refine ⟨c, v, ?_⟩
  intro n V x
  let sq := towerBaseChangeSquare.{u,u,u} J f b
  let a := 𝟙 A
  have ha : f ≫ b = a ≫ r := (Category.id_comp r).symm
  let S := cotangentComplex_degreeIso.{u,u,u} J f n
  let T := cotangentComplex_degreeIso.{u,u,u} J r n
  let k := -(n : ℤ)
  let c₀ := (X(f,n)).inv ≫ c.hom.f k ≫ S.hom
  let b₀ := S.inv ≫ (squareCotangentComplexMap sq).f k ≫ (squareRestrict.{u,u,u} J b).map T.hom
  let z := PresheafPolynomial.stageEquiv f.hom (op V) (n+1) x
  let w := TauCeti.PolynomialResolution.map
    (B := sectionsAlgebra J f (op V)) (C := sectionsAlgebra J r (op V))
    (a.hom.app (op V)).hom (b.hom.app (op V)).hom (n+1) z
  let y := (PresheafPolynomial.stageEquiv r.hom (op V) (n+1)).symm w
  have hy : (q' n).app (op V) y =
      (sq.resolution (op ⦋n⦌)).hom.app (op V) ((q n).app (op V) x) := by
    rw [hq', hq]
    dsimp only [y]
    rw [RingEquiv.apply_symm_apply]
    exact (affineObstruction_resolution_square f r a b ha (op V) n
      (h (op V) (n+1)) (h' (op V) (n+1)) z).symm
  have hb := squareCotangentComplexMap_derivation sq n (op V) ((q n).app (op V) x)
  rw [derivationEquiv_val_app] at hb
  have he : Function.Injective (T.hom.val.app (op V)) := by
    apply Function.LeftInverse.injective (g := T.inv.val.app (op V))
    intro u
    exact congrArg (fun m => m.val.app (op V) u) T.hom_inv_id
  apply he
  refine Eq.trans ?_ (hv n V y).symm
  rw [hy]
  refine Eq.trans ?_ hb
  refine Eq.trans ?_ (congrArg (fun z => b₀.val.app (op V) z) (hc n V x))
  have eq : c₀ ≫ b₀ = (X(f,n)).inv ≫ c.hom.f k ≫
      (squareCotangentComplexMap sq).f k ≫ (squareRestrict.{u,u,u} J b).map T.hom := by
    simp only [c₀, b₀, Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg (fun m => m.val.app (op V) (cotangentSheafGenerator f n V x)) eq.symm

end HodgeAtoms.Stack
