module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankExtension
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RankDecomposition
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CokernelFinitePresentation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.extension_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames
import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections.KernelSections
import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace HodgeAtoms.Stack

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}


theorem finrank_of_unit_cofan {D : Type*} [Category* D] {K : GrothendieckTopology D}
    {T : Sheaf K RingCat.{w}} (X : Dᵒᵖ) (comm : ∀ a b : T.obj.obj X, a * b = b * a)
    [Nontrivial (T.obj.obj X)] (N : SheafOfModules.{w} T)
    {r : ℕ} (f : Fin r → (SheafOfModules.unit T ⟶ N))
    (hf : IsColimit (Cofan.mk _ f)) :
    Module.finrank (T.obj.obj X) (N.val.obj X) = r := by
  let : CommRing (T.obj.obj X) := { (inferInstance : Ring (T.obj.obj X)) with mul_comm := comm }
  let F := SheafOfModules.evaluation.{w} T X
  let hb := isBilimitOfPreserves F (biconeIsBilimitOfColimitCoconeOfIsColimit hf)
  let e : F.obj N ≅ ModuleCat.of (T.obj.obj X) (Fin r → T.obj.obj X) :=
    biproduct.uniqueUpToIso _ hb ≪≫ ModuleCat.biproductIsoPi _
  exact e.toLinearEquiv.finrank_eq.trans ((Module.finrank_pi (T.obj.obj X) (ι := Fin r)).trans (Fintype.card_fin r))

theorem cofanRank_cancel {D : Type*} [Category* D] {K : GrothendieckTopology D}
    {T : Sheaf K RingCat.{w}} (comm : ∀ X : Dᵒᵖ, ∀ a b : T.obj.obj X, a * b = b * a)
    (M N : SheafOfModules.{w} T) {n a c : ℕ}
    (ι : Fin n → (SheafOfModules.unit T ⟶ M)) (hi : IsColimit (Cofan.mk _ ι))
    (κ : Fin (n+c) → (SheafOfModules.unit T ⟶ N)) (hk : IsColimit (Cofan.mk _ κ))
    (μ : Fin (a+c) → (SheafOfModules.unit T ⟶ N)) (hm : IsColimit (Cofan.mk _ μ)) :
    ∃ v : Fin a → (SheafOfModules.unit T ⟶ M), Nonempty (IsColimit (Cofan.mk _ v)) := by
  by_cases h : ∀ X : Dᵒᵖ, Subsingleton (T.obj.obj X)
  · have hz : IsZero M := TauCeti.SheafOfModules.isZero_of_forall_subsingleton h _
    have hu : IsZero (SheafOfModules.unit T) :=
      TauCeti.SheafOfModules.isZero_of_forall_subsingleton h _
    exact ⟨fun _ => 0, ⟨Cofan.IsColimit.mk _ (fun _ => 0)
      (fun _ _ => hu.eq_of_src _ _) (fun _ _ _ => hz.eq_of_src _ _)⟩⟩
  obtain ⟨X, hx⟩ := not_forall.mp h
  have : Nontrivial (T.obj.obj X) := not_subsingleton_iff_nontrivial.mp hx
  have size := fun {r : ℕ} (f : Fin r → (SheafOfModules.unit T ⟶ N)) =>
    finrank_of_unit_cofan X (comm X) N f
  have he : n = a := Nat.add_right_cancel ((size κ hk).symm.trans (size μ hm))
  subst a
  exact ⟨ι, ⟨hi⟩⟩

variable {R : Sheaf J CommRingCat.{w}} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]


open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.SheafOfModules (isColimitCofanOver exists_sieve_lift_units exists_isColimitCofan_of_shortExact)

theorem rankData_of_shortExact_kernel
    (S : ShortComplex (SheafOfModules.{w} (ringCatSheaf R))) (hS : S.ShortExact)
    (h₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S.X₁)
    {a c : ℕ} (q₂ : S.X₂.LocalGeneratorsData.{w}) (hq₂ : q₂.IsLocallyFreeData)
    (r₂ : ∀ i, Nonempty ((q₂.generators i).I ≃ Fin (a+c)))
    (q₃ : S.X₃.LocalGeneratorsData.{w}) (hq₃ : q₃.IsLocallyFreeData)
    (r₃ : ∀ i, Nonempty ((q₃.generators i).I ≃ Fin c)) :
    ∃ q : S.X₁.LocalGeneratorsData.{max u v}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin a) := by
  classical
  apply exists_frames_of_cover_isColimitCofan_unit
  intro U
  have : Epi S.g := hS.epi_g
  let A := ringCatSheaf R
  obtain ⟨I₀, V₀, f₀, hf₀, h₂⟩ := exists_cover_isColimitCofan_unit_of_frames S.X₂ q₂ hq₂ r₂ U
  choose μ hμ using h₂
  suffices refineCover : ∀ i₀, ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ V₀ i₀),
      Sieve.ofArrows V f ∈ J (V₀ i₀) ∧ ∀ i, ∃ ι : Fin a →
        (SheafOfModules.unit (A.over (V i)) ⟶ S.X₁.over (V i)),
        Nonempty (IsColimit (Cofan.mk _ ι)) by
    choose I V f hf hi using refineCover
    exact ⟨Σ i, I i, fun p => V p.1 p.2, fun p => f p.1 p.2 ≫ f₀ p.1,
      Stacks.CategoryTheory.Sieve.ofArrows_sigma_comp_mem J hf₀ hf, fun p => hi p.1 p.2⟩
  intro i₀
  obtain ⟨I, V, f, hf, h3V⟩ := exists_cover_isColimitCofan_unit_of_frames S.X₃ q₃ hq₃ r₃ (V₀ i₀)
  choose κ hκ using h3V
  choose I' W g hg h1W using fun i => exists_cover_isColimitCofan_of_isFiniteLocallyFree (R := R) S.X₁ h₁ (V i)
  choose n ι hι using h1W
  let κW : ∀ i j, Fin c → (_root_.SheafOfModules.unit (A.over (W i j)) ⟶ S.X₃.over (W i j)) :=
    fun i j k ↦ (_root_.SheafOfModules.overMap A (g i j)).map (κ i k) ≫
      ((_root_.SheafOfModules.overFunctorMap A (g i j)).app S.X₃).hom
  have hκW : ∀ i j, IsColimit (Cofan.mk _ (κW i j)) :=
    fun i j ↦ isColimitCofanOver S.X₃ (g i j) (κ i) (hκ i).some
  choose T hT hl using fun i j ↦ exists_sieve_lift_units S.g (W i j) (κW i j)
  let K : ∀ i, I' i → Type (max u v) := fun i j ↦ Σ Z : C, { h : Z ⟶ W i j // T i j h }
  have hK : ∀ i j, Sieve.ofArrows (fun x : K i j ↦ x.1) (fun x ↦ x.2.val) ∈ J (W i j) :=
    fun i j ↦ J.superset_covering (fun Z h hh ↦
      Sieve.ofArrows_mk (fun x : K i j ↦ x.1) (fun x ↦ x.2.val) ⟨Z, h, hh⟩) (hT i j)
  refine ⟨Σ i, Σ j : I' i, K i j, fun x ↦ x.2.2.1, fun x ↦ (x.2.2.2.val ≫ g x.1 x.2.1) ≫ f x.1,
    Stacks.CategoryTheory.Sieve.ofArrows_sigma_comp_mem J hf
      (fun i ↦ Stacks.CategoryTheory.Sieve.ofArrows_sigma_comp_mem J (hg i) (hK i)), ?_⟩
  rintro ⟨i, j, Z, h, hh⟩
  choose l hl' using hl i j h hh
  obtain ⟨ν, ⟨hν⟩⟩ := exists_isColimitCofan_of_shortExact hS Z _
    (isColimitCofanOver S.X₁ h (ι i j) (hι i j).some) _
    (isColimitCofanOver S.X₃ h (κW i j) (hκW i j)) l hl'
  exact cofanRank_cancel (T := A.over Z)
    (fun X a b => @mul_comm (R.obj.obj (op X.unop.left)) _ a b) _ _ _
    (isColimitCofanOver S.X₁ h (ι i j) (hι i j).some) ν hν _
    (isColimitCofanOver S.X₂ ((h ≫ g i j) ≫ f i) (μ i₀) (hμ i₀).some)


theorem exists_nontrivial_of_sieve {B : Type*} [Category* B] {L : GrothendieckTopology B}
    (T : Sheaf L CommRingCat.{w}) [L.HasSheafCompose (forget CommRingCat.{w})]
    {U : B} (S : Sieve U) (hS : S ∈ L U) [Nontrivial (T.obj.obj (op U))] :
    ∃ (Z : B) (g : Z ⟶ U), S g ∧ Nontrivial (T.obj.obj (op Z)) := by
  by_contra h
  apply zero_ne_one (α := T.obj.obj (op U))
  apply T.isSeparated U S hS
  intro Z g hg
  have : Subsingleton (T.obj.obj (op Z)) := not_nontrivial_iff_subsingleton.mp
    (fun e => h ⟨Z, g, hg, e⟩)
  exact Subsingleton.elim _ _

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
theorem frameSize_of_rankData [J.HasSheafCompose (forget CommRingCat.{w})]
    (M : SheafOfModules.{w} (ringCatSheaf R)) (U : C)
    [Nontrivial (R.obj.obj (op U))] {n r : ℕ}
    (q : M.LocalGeneratorsData.{w}) (hq : q.IsLocallyFreeData)
    (hr : ∀ i, Nonempty ((q.generators i).I ≃ Fin r))
    (ι : Fin n → (SheafOfModules.unit ((ringCatSheaf R).over U) ⟶ M.over U))
    (hi : IsColimit (Cofan.mk _ ι)) : n = r := by
  obtain ⟨I, V, f, hf, hV⟩ := exists_cover_isColimitCofan_unit_of_frames M q hq hr U
  obtain ⟨Z, g, hg, hZ⟩ := exists_nontrivial_of_sieve R _ hf
  obtain ⟨i, a, -⟩ := Sieve.ofArrows.exists hg
  obtain ⟨κ, ⟨hk⟩⟩ := hV i
  let X := op (Over.mk (𝟙 Z))
  have : Nontrivial (((ringCatSheaf R).over Z).obj.obj X) := hZ
  have comm : ∀ x y : ((ringCatSheaf R).over Z).obj.obj X, x * y = y * x :=
    fun x y => @mul_comm (R.obj.obj (op Z)) _ x y
  exact (finrank_of_unit_cofan X comm (M.over Z) _ (isColimitCofanOver M g ι hi)).symm.trans
    (finrank_of_unit_cofan X comm (M.over Z) _ (isColimitCofanOver M a κ hk))

end HodgeAtoms.Stack
