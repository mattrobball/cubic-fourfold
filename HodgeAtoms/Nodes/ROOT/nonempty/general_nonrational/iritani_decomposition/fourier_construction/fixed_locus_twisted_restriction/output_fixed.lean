module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_test
import Mathlib.Analysis.Complex.Polynomial.Basic

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Invariance under the stable-map target action implies invariance
under translation by the same section pulled back to the source. -/
theorem bigJFixed_constant_action {S : Scheme.{0}} (T : Grp (Over S)) (Y U Q : Over S)
    [ModObj T.X Y] (g : U ⟶ T.X) (π : Q ⟶ U) (mY : Q ⟶ Y)
    (m : Q.left ⟶ pullback Y.hom U.hom)
    (h₁ : m ≫ pullback.fst Y.hom U.hom = mY.left)
    (h₂ : m ≫ pullback.snd Y.hom U.hom = π.left)
    (ha : m ≫ ((TargetPresheafAction.ofModObj T Y).act U g).hom = m) :
    (π ≫ g) • mY = mY := by
  let S₀ : Over S := Over.mk (𝟙 S)
  let πY : Y ⟶ S₀ := Over.homMk Y.hom (Category.comp_id _)
  have hactOver : γ[T.X, Y] ≫ πY = CartesianMonoidalCategory.snd T.X Y ≫ πY := by
    apply Over.OverMorphism.ext
    simp [πY]
    exact Limits.pullback.condition
  let tU : U ⟶ S₀ := Over.homMk U.hom (Category.comp_id _)
  let isoPB : (Limits.pullback πY tU).left ≅ Limits.pullback Y.hom U.hom :=
    PreservesPullback.iso (Over.forget S) πY tU
  have hiso_hom_fst : isoPB.hom ≫ Limits.pullback.fst Y.hom U.hom =
      (Limits.pullback.fst πY tU).left :=
    PreservesPullback.iso_hom_fst (Over.forget S) πY tU
  have hiso_inv_fst : isoPB.inv ≫ (Limits.pullback.fst πY tU).left =
      Limits.pullback.fst Y.hom U.hom :=
    PreservesPullback.iso_inv_fst (Over.forget S) πY tU
  have hiso_inv_snd : isoPB.inv ≫ (Limits.pullback.snd πY tU).left =
      Limits.pullback.snd Y.hom U.hom :=
    PreservesPullback.iso_inv_snd (Over.forget S) πY tU
  let : ModObj T.X (Limits.pullback πY tU) := HodgeAtoms.Stack.pullbackModObj πY tU hactOver
  let g' : U ⟶ T.X := g
  let actOver : Limits.pullback πY tU ⟶ Limits.pullback πY tU :=
    (Limits.pullback.snd πY tU ≫ g') • 𝟙 (Limits.pullback πY tU)
  have hactOver_fst : actOver ≫ Limits.pullback.fst πY tU =
      (Limits.pullback.snd πY tU ≫ g') • Limits.pullback.fst πY tU := by
    change (CartesianMonoidalCategory.lift (Limits.pullback.snd πY tU ≫ g')
        (𝟙 (Limits.pullback πY tU)) ≫ HodgeAtoms.Stack.pullbackSMul πY tU hactOver) ≫
          Limits.pullback.fst πY tU = _
    rw [Category.assoc, HodgeAtoms.Stack.pullbackSMul, Limits.pullback.lift_fst]
    simp [Hom.smul_def, CartesianMonoidalCategory.lift_whiskerLeft_assoc]
  have hact_eq : ((TargetPresheafAction.ofModObj T Y).act U g).hom =
      isoPB.inv ≫ actOver.left ≫ isoPB.hom := by
    unfold TargetPresheafAction.act
    rfl
  let q : Q ⟶ pullback πY tU := Over.homMk (m ≫ isoPB.inv) (by
    rw [← Over.w (pullback.snd πY tU),← Category.assoc,Category.assoc m,hiso_inv_snd,h₂,Over.w])
  have q₁ : q ≫ pullback.fst πY tU = mY := by
    apply Over.OverMorphism.ext
    change (m ≫ isoPB.inv) ≫ (pullback.fst πY tU).left = _
    rw [Category.assoc,hiso_inv_fst,h₁]
  have q₂ : q ≫ pullback.snd πY tU = π := by
    apply Over.OverMorphism.ext
    change (m ≫ isoPB.inv) ≫ (pullback.snd πY tU).left = _
    rw [Category.assoc,hiso_inv_snd,h₂]
  have eq : q ≫ actOver ≫ pullback.fst πY tU = mY := by
    apply Over.OverMorphism.ext
    have a := congrArg (· ≫ pullback.fst Y.hom U.hom) ha
    rw [hact_eq,Category.assoc,Category.assoc,Category.assoc,hiso_hom_fst,h₁] at a
    exact a
  rw [hactOver_fst,ModObj.comp_smul,q₁,← Category.assoc,q₂] at eq
  exact eq

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- On an actual stable map over the complex numbers, zero action on
the represented output cotangent line for lifts of torsion sections
forces the marked component to map to the scheme-theoretic fixed locus. -/
theorem bigJFixed_output_fixed (Y : Over S) [IsSeparated Y.hom] [ModObj (T).X Y]
    {n : ℕ} (ξ : MarkedMapObject Y.hom (𝟙 S) n) (hs : ξ.of.obj.IsStableMap)
    (i : Fin n) (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (L : StackFiniteLocallyFreeModule (⟨markedCurveStack.{0} n,hG,hS⟩ : StackInGroupoids))
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (x : MarkedCurveSections.Family n S)
    (e : MarkedCurveFamily.ofPointed ξ.of.obj.curve ≅ MarkedCurveSections.familyOf x) :
    let X : (markedCurveStack n).CoGrothendieck := ⟨S,x⟩
    let A := TargetPresheafAction.ofModObj T Y
    (∀ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g →
      ∃ (φ : ξ.of.obj.curve ≅ ξ.of.obj.curve) (t : X ⟶ X),
        φ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) g).hom ∧
        t.base = 𝟙 _ ∧ (∀ a, L.carrier.val.map t.op a = a) ∧
        yoneda.map φ.hom.hom = e.hom.1.left.hom ≫ (MarkedCurveSections.familyHom t.fiber).left.hom ≫
          pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom (AlgSpace.ofScheme.map t.base).hom ≫
          e.inv.1.left.hom) →
    ∀ (Q : Over S) [IsIntegral Q.left] [UniversallyOpen Q.hom]
      (j : Q.left ⟶ ξ.of.obj.curve.total) (_ : j ≫ ξ.of.obj.curve.toBase = Q.hom)
      (_ : ξ.of.obj.curve.marking i (IsLocalRing.closedPoint ℂ) ∈ Set.range j)
      (f : Q ⟶ Y), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
      f ∈ (fixedPointFunctor (T).X Y).obj (op Q) := by
  intro X A lifts Q _ _ j hj hit f hf
  let π : Q ⟶ Over.mk (𝟙 S) := Over.homMk Q.hom (Category.comp_id _)
  apply bigJFixed_torsion_test Q Y π f
  intro g hg
  obtain ⟨φ,t,hφ,ht,hl,he⟩ := lifts g hg
  have fix := bigJFixed_torsion_component ξ hs A g hg φ hφ i hG hS L hL x e t ht hl
    (by simp only [he,Category.assoc]; rfl) j hit
  apply bigJFixed_constant_action T Y _ _ g π f (j ≫ ξ.of.obj.map)
  · rw [Category.assoc]; exact hf
  · erw [Category.assoc,ξ.of.obj.w,hj]; rfl
  · rw [Category.assoc]; exact fix.2

end HodgeAtoms
