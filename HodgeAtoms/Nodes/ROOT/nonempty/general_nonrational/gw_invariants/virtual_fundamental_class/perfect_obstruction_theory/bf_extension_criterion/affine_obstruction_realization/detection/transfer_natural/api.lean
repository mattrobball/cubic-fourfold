module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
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
  ((AlgebraicTopology.alternatingFaceMapComplex _).obj (P(f))).extendXIso
    ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f n)

set_option backward.isDefEq.respectTransparency false in
/-- The generator formula suffices to compare every transfer out of a
fixed project cotangent complex with the Stacks square map. -/
theorem affineObstruction_transfer_fixed
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (f : A ⟶ B) :
    let c := (cotangentComplexComparison_with_faces f).choose_spec.choose_spec.choose;
      ∀ {D : Sheaf J CommRingCat.{u}} (r : D ⟶ B) (a : A ⟶ D)
        (ha : f ≫ 𝟙 B = a ≫ r)
        (d : cotangentCochainComplexOfSheafMap f ⟶ cotangentCochainComplexOfSheafMap r),
        (∀ (n : ℕ) (V : C)
          (x : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋n⦌)).left.right.obj (op V)),
          ((X(f,n)).inv ≫ d.f (-(n : ℤ)) ≫ (X(r,n)).hom).val.app (op V)
            (cotangentSheafGenerator f n V x) =
          cotangentSheafGenerator r n V
            ((PresheafPolynomial.stageEquiv r.hom (op V) (n+1)).symm
              (TauCeti.PolynomialResolution.map (a.hom.app (op V)).hom
                ((𝟙 B : B ⟶ B).hom.app (op V)).hom (n+1)
                (PresheafPolynomial.stageEquiv f.hom (op V) (n+1) x)))) →
        let v := (cotangentComplexComparison_with_faces r).choose_spec.choose_spec.choose;
          d ≫ v.hom = c.hom ≫
            squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J a (𝟙 B) ha) := by
  intro c D r a ha d hd v
  let h := (cotangentComplexComparison_with_faces f).choose
  let q := (cotangentComplexComparison_with_faces f).choose_spec.choose
  obtain ⟨hq, _, _, hc⟩ := (cotangentComplexComparison_with_faces f).choose_spec.choose_spec.choose_spec
  let h' := (cotangentComplexComparison_with_faces r).choose
  let q' := (cotangentComplexComparison_with_faces r).choose_spec.choose
  obtain ⟨hq', _, _, hv⟩ := (cotangentComplexComparison_with_faces r).choose_spec.choose_spec.choose_spec
  let sq := resolutionSquareMap.{u,u,u} J a (𝟙 B) ha
  let b : cotangentComplex.{u,u,u} J f ⟶ cotangentComplex.{u,u,u} J r :=
    squareCotangentComplexMap sq
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases hi : 0 < i
  · exact (cotangentComplex_isZero_pos.{u,u,u} J r i hi).eq_of_tgt _ _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  let k := -(n : ℤ)
  let s := X(f,n)
  let t := X(r,n)
  let S := cotangentComplex_degreeIso.{u,u,u} J f n
  let T := cotangentComplex_degreeIso.{u,u,u} J r n
  let d₀ := s.inv ≫ d.f k ≫ t.hom
  let c₀ := s.inv ≫ c.hom.f k ≫ S.hom
  let v₀ := t.inv ≫ v.hom.f k ≫ T.hom
  let b₀ := S.inv ≫ b.f k ≫ T.hom
  have he : d₀ ≫ v₀ = c₀ ≫ b₀ := by
    apply cotangentTerm_ext f n
    intro V x
    let z := PresheafPolynomial.stageEquiv f.hom (op V) (n+1) x
    let w := TauCeti.PolynomialResolution.map
      (B := sectionsAlgebra J f (op V)) (C := sectionsAlgebra J r (op V))
      (a.hom.app (op V)).hom ((𝟙 B : B ⟶ B).hom.app (op V)).hom (n+1) z
    let y := (PresheafPolynomial.stageEquiv r.hom (op V) (n+1)).symm w
    have hy : (q' n).app (op V) y =
        (sq.resolution (op ⦋n⦌)).hom.app (op V) ((q n).app (op V) x) := by
      rw [hq', hq]
      dsimp only [y]
      rw [RingEquiv.apply_symm_apply]
      exact (affineObstruction_resolution_square f r a (𝟙 B) ha (op V) n
        (h (op V) (n+1)) (h' (op V) (n+1)) z).symm
    have hb := squareCotangentComplexMap_derivation sq n (op V) ((q n).app (op V) x)
    rw [derivationEquiv_val_app] at hb
    refine (congrArg (fun z => v₀.val.app (op V) z) (hd n V x)).trans ?_
    refine (hv n V y).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => b₀.val.app (op V) z) (hc n V x)).symm
    rw [hy]
    exact hb.symm
  apply (cancel_epi s.inv).mp
  apply (cancel_mono T.hom).mp
  change (s.inv ≫ d.f k ≫ v.hom.f k) ≫ T.hom = (s.inv ≫ c.hom.f k ≫ b.f k) ≫ T.hom
  simp only [d₀, v₀, c₀, b₀, Category.assoc, Iso.hom_inv_id_assoc] at he ⊢
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- The generator formula suffices to compare every transfer out of a
fixed project cotangent complex with the Stacks square map. -/
theorem affineObstruction_transfer_natural
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (f : A ⟶ B) :
    ∃ c : cotangentCochainComplexOfSheafMap f ≅ cotangentComplex.{u,u,u} J f,
      ∀ {D : Sheaf J CommRingCat.{u}} (r : D ⟶ B) (a : A ⟶ D)
        (ha : f ≫ 𝟙 B = a ≫ r)
        (d : cotangentCochainComplexOfSheafMap f ⟶ cotangentCochainComplexOfSheafMap r),
        (∀ (n : ℕ) (V : C)
          (x : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋n⦌)).left.right.obj (op V)),
          ((X(f,n)).inv ≫ d.f (-(n : ℤ)) ≫ (X(r,n)).hom).val.app (op V)
            (cotangentSheafGenerator f n V x) =
          cotangentSheafGenerator r n V
            ((PresheafPolynomial.stageEquiv r.hom (op V) (n+1)).symm
              (TauCeti.PolynomialResolution.map (a.hom.app (op V)).hom
                ((𝟙 B : B ⟶ B).hom.app (op V)).hom (n+1)
                (PresheafPolynomial.stageEquiv f.hom (op V) (n+1) x)))) →
        ∃ v : cotangentCochainComplexOfSheafMap r ≅ cotangentComplex.{u,u,u} J r,
          d ≫ v.hom = c.hom ≫
            squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J a (𝟙 B) ha) := by
  refine ⟨(cotangentComplexComparison_with_faces f).choose_spec.choose_spec.choose, ?_⟩
  intro D r a ha d hd
  exact ⟨_, affineObstruction_transfer_fixed f r a ha d hd⟩

end HodgeAtoms.Stack
